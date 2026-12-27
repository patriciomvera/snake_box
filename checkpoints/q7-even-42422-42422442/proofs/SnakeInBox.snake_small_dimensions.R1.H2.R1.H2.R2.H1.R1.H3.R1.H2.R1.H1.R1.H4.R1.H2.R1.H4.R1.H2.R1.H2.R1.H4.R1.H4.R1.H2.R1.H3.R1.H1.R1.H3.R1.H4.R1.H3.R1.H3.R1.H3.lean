import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s25636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 7822230218754297856024) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769480) (lf 1004407181514620964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1153052362329145452) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 878294295977984016) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400999) (lf 1144014369366392860) (lf 1400999) (lf 1400999)) (node (lf 44535388905489) (lf 1071944681372106760) (lf 44535388905489) (lf 44535388905489)) (lf 69826572574799)) (node (node (lf 1225023080250851336) (lf 918841536971112478) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819292339) (lf 918833291573428276) (lf 12819292339) (lf 12819292339)) (node (lf 1777863) (lf 7674593210272011567118) (lf 1777863) (lf 1777863)) (lf 17249001717)) (node (node (lf 1261021641035644936) (lf 131949717749795) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551833759) (lf 1004393985495842824) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 140753327358060) (lf 15101305045) (lf 15101305045)) (lf 3375377))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 810734797835190300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344237589254090412032012) (lf 1098994318964588586) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129454227497)) (node (node (lf 11476770955) (lf 107213927677976) (lf 11476770955) (lf 11476770955)) (node (lf 16040583311) (lf 1008918473160097820) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 8560054936911655288840) (lf 123709085573265) (lf 123709085573265)) (lf 62129856913489)) (node (node (lf 114909770817673) (lf 131954482970736) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499289) (lf 7600878312461798129716) (lf 1499289) (lf 1499289)) (node (lf 6510288969) (lf 8560027921910960783380) (lf 6510288969) (lf 6510288969)) (lf 8389615675)) (node (node (lf 14563942553) (lf 819734300642738192) (lf 14563942553) (lf 14563942553)) (node (lf 112713432342661) (lf 1062965519932293132) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 8707908128071660404772) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359007))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 1008898681950502940) (lf 11342766217) (lf 11342766217)) (node (lf 8707854109071898132676) (lf 1044951125180874820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7449960523)) (node (node (lf 774698310208405636) (lf 11544059932) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213598867) (lf 1144046255204073500) (lf 133603213598867) (lf 133603213598867)) (node (lf 8855446076609772716176) (lf 1153049057083326472) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175145169)) (node (node (lf 46732801155093) (lf 1008906383028650038) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 918834387863830582) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 1044925284241702948) (lf 1007699) (lf 1007699)) (lf 141304358985975)) (node (node (lf 10551960965571011592206) (lf 1144008873016803344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 950357387842568212) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 1153049059096592422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 900818886352863260) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 1152998479547695112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13429788191944845590604)) (node (node (lf 13892722831) (lf 123156241842204) (lf 13892722831) (lf 13892722831)) (node (lf 12148170917) (lf 9371783745845017919518) (lf 12148170917) (lf 12148170917)) (node (lf 9003002018649834406084) (lf 7674593209172499939340) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662549)) (node (node (lf 954862087250813060) (lf 1008916278633300040) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341791) (lf 954875279510765644) (lf 4228341791) (lf 4228341791)) (node (lf 1728667) (lf 936853186835775550) (lf 1728667) (lf 1728667)) (lf 3195139)) (node (node (lf 123705863954585) (lf 918817891967795224) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 116011631378500) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 1153035866567475262) (lf 7047258181) (lf 7047258181)) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3359055) (lf 548883) (lf 548883)) (node (lf 10773132748219717271556) (lf 819738703387082776) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15772262603) (lf 950352991003951142) (lf 15772262603) (lf 15772262603)) (lf 7047274535)) (node (node (lf 6198790635083801870468) (lf 878304191582781456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1564839) (lf 1008908577555300380) (lf 1564839) (lf 1564839)) (node (lf 62128917192777) (lf 7010501413119470108680) (lf 62128917192777) (lf 62128917192777)) (lf 16175194343)) (node (node (lf 9731956877) (lf 89620801880094) (lf 9731956877) (lf 9731956877)) (node (lf 12819292327) (lf 102266125123642) (lf 12819292327) (lf 12819292327)) (node (lf 2023635) (lf 8560226076996030562318) (lf 2023635) (lf 2023635)) (lf 2023657)) (node (node (lf 1261056275853246472) (lf 139648916504700) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1597507) (lf 936823494854443016) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 7010510435711887654948) (lf 794719) (lf 794719)) (lf 3522833))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 918821190502694940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886871749) (lf 1004410481794383934) (lf 130305886871749) (lf 130305886871749)) (lf 13282128667113555558440)) (node (node (lf 7453250302387237781643) (lf 878304192119652376) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1974445) (lf 954876376337989660) (lf 1974445) (lf 1974445)) (node (lf 114912724066449) (lf 1153025967338799112) (lf 114912724066449) (lf 114912724066449)) (lf 1657386792662138960)) (node (node (lf 1204243) (lf 878304193998700596) (lf 1204243) (lf 1204243)) (node (lf 1384601) (lf 837768495059386420) (lf 1384601) (lf 1384601)) (node (lf 14564368585) (lf 1153019371074240532) (lf 14564368585) (lf 14564368585)) (lf 17114816747)) (node (node (lf 2080595987) (lf 954842291477118992) (lf 2080595987) (lf 2080595987)) (node (lf 117111747289221) (lf 122606285078542) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 8781713118765142343716) (lf 123709622460577) (lf 123709622460577)) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 100067101294620) (lf 11342749833) (lf 11342749833)) (node (lf 8707854107422429315212) (lf 140751649931332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726091)) (node (node (lf 918828891447050372) (lf 100066497314844) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061900174174208146) (lf 9371702681051725103134) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1745107) (lf 7010402336126691033100) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 83418980840616371656237060) (lf 900827140340645946) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126002723126591642) (lf 1008906380411404342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 140748495519780) (lf 1007643) (lf 1007643)) (lf 9445881521099734106334)) (node (node (lf 88521357615255) (lf 837748703850086416) (lf 88521357615255) (lf 88521357615255)) (node (lf 1646665) (lf 1062965520469164052) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 8560226092389193351210) (lf 1876163) (lf 1876163)) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 1008905279020367900) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 1152999579059339272) (lf 44535523156041) (lf 44535523156041)) (lf 130307497500845)) (node (node (lf 113810124955783) (lf 8321785884) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 954849990743326750) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 8560226075896518934540) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443416757)) (node (node (lf 3691241495) (lf 1144024269602144328) (lf 3691241495) (lf 3691241495)) (node (lf 8523341855) (lf 1008922873085821012) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956932425629850) (lf 936856485370658884) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443)) (node (node (lf 1008894837821472912) (lf 1080947480969052184) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035269) (lf 127557510103144) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 8707800059272789360708) (lf 7315693605) (lf 7315693605)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 918817895189413912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1679437) (lf 140751649685542) (lf 1679437) (lf 1679437)) (lf 16577798375)) (node (node (lf 7379454317793767399558) (lf 1080971122617221136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1958079) (lf 927851479636181020) (lf 1958079) (lf 1958079)) (node (lf 114912858317001) (lf 6272640657369000624136) (lf 114912858317001) (lf 114912858317001)) (lf 17114718443)) (node (node (lf 10805715087) (lf 878304193193394216) (lf 10805715087) (lf 10805715087)) (node (lf 100617327796375) (lf 109962706518088) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826967) (lf 1153051256509267982) (lf 1826967) (lf 1826967)) (lf 2007273)) (node (node (lf 10805780631) (lf 774702708455309328) (lf 10805780631) (lf 10805780631)) (node (lf 1663171) (lf 1044957718224109576) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 8560054952304818077732) (lf 1843423) (lf 1843423)) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 1080950779503951900) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1062965523287736382) (lf 130306155323589) (lf 130306155323589)) (lf 15638241481)) (node (node (lf 9887580933094851559428) (lf 1008895936929988632) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 1144027563506122780) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 8560226073697495678984) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 10403094675) (lf 98966986260532) (lf 10403094675) (lf 10403094675)) (node (lf 4228341803) (lf 954862085371232308) (lf 4228341803) (lf 4228341803)) (node (lf 1843417) (lf 8707800032884510294036) (lf 1843417) (lf 1843417)) (lf 8389566573)) (node (node (lf 10671579275) (lf 1143993478645252112) (lf 10671579275) (lf 10671579275)) (node (lf 8412634141899923931268) (lf 1004400582968360974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 8560145025396877279270) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 1384585) (lf 113261241024540) (lf 1384585) (lf 1384585)) (node (lf 61028197556239) (lf 140753059340392) (lf 61028197556239) (lf 61028197556239)) (lf 16040943787)) (node (node (lf 43432789794827) (lf 109964249595932) (lf 43432789794827) (lf 43432789794827)) (node (lf 3557187605) (lf 6715425577628246376478) (lf 3557187605) (lf 3557187605)) (node (lf 1744981) (lf 738678309214519308) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 117108257235077) (lf 102262903357475) (lf 117108257235077) (lf 117108257235077)) (node (lf 8389091357) (lf 918836586887086138) (lf 8389091357) (lf 8389091357)) (node (lf 1810635) (lf 140748629737510) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054)) (node (node (lf 105014166282391) (lf 1008885489690476560) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874249) (lf 116009618112550) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 1153051258388316202) (lf 1892547) (lf 1892547)) (lf 3227955))) (node (node (node (lf 22541129293829) (lf 3473791) (lf 22541129293829) (lf 22541129293829)) (node (lf 15906218155) (lf 837769590141796380) (lf 15906218155) (lf 15906218155)) (node (lf 53331750412361) (lf 738678308946083848) (lf 53331750412361) (lf 53331750412361)) (lf 1080994218401956012)) (node (node (lf 1187857) (lf 139651063988252) (lf 1187857) (lf 1187857)) (node (lf 16443154581) (lf 94569275293736) (lf 16443154581) (lf 16443154581)) (node (lf 679959) (lf 7674512145478718750734) (lf 679959) (lf 679959)) (lf 2089207)) (node (node (lf 12282175639) (lf 112163273277516) (lf 12282175639) (lf 12282175639)) (node (lf 12819325111) (lf 1144037459111149664) (lf 12819325111) (lf 12819325111)) (node (lf 8389402717) (lf 1044949473497514064) (lf 8389402717) (lf 8389402717)) (lf 3383707)) (node (node (lf 123156108083344) (lf 6641539518842936737816) (lf 123156108083344) (lf 123156108083344)) (node (lf 128106595131529) (lf 130856850292846) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 8781695128555888640080) (lf 15906709733) (lf 15906709733)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 1080947481775046680) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 950373881993625642) (lf 59928820162573) (lf 59928820162573)) (lf 16577781927)) (node (node (lf 2885787659) (lf 107212048400400) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 109959484866588) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 8781397851398063046664) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762366017742)) (node (node (lf 114908697043081) (lf 1144021519011135528) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282405017) (lf 116559776284756) (lf 12282405017) (lf 12282405017)) (node (lf 9076798002143725928598) (lf 1071944682177413140) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1908953)) (node (node (lf 10268876937) (lf 711647907975233552) (lf 10268876937) (lf 10268876937)) (node (lf 97926681115941660810297348) (lf 116009215295500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 8560226089090658467876) (lf 1843297) (lf 1843297)) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 810740295393411100) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 1099000917376532542) (lf 130306960629957) (lf 130306960629957)) (lf 1925227)) (node (node (lf 112711552835723) (lf 1144021517937393688) (lf 112711552835723) (lf 112711552835723)) (node (lf 102816485367955) (lf 1080987063388209180) (lf 102816485367955) (lf 102816485367955)) (node (lf 8265082710607389065360) (lf 1153035862943596552) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419347153)) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 837769594571014198) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777817) (lf 1153052356423565332) (lf 1777817) (lf 1777817)) (lf 14093884496544902398014)) (node (node (lf 837756402512576650) (lf 8855193839290336739344) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5302198343) (lf 116009215361044) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 1153035864956862502) (lf 876645) (lf 876645)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 1342130965958639626) (lf 11543740444) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 140753864646772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129722662989)) (node (node (lf 9731956875) (lf 116553869975580) (lf 9731956875) (lf 9731956875)) (node (lf 3557072917) (lf 8264961087021922041886) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632852) (lf 1044923083876270092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724936101522781798452)) (node (node (lf 954846693886673028) (lf 1144021520219095098) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389042205) (lf 1080966173472718906) (lf 8389042205) (lf 8389042205)) (node (lf 2056415) (lf 140748898172970) (lf 2056415) (lf 2056415)) (lf 17248952545)) (node (node (lf 8191210140627843104910) (lf 94568200765464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 116010423418930) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 1153029269497610302) (lf 1597603) (lf 1597603)) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 878285499884830736) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 954863182198259740) (lf 15906218149) (lf 15906218149)) (node (lf 53331750412305) (lf 882793497022201864) (lf 53331750412305) (lf 53331750412305)) (lf 69826572574827)) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 9371783751342576058408) (lf 34638307680295) (lf 34638307680295)) (node (lf 974871) (lf 1062937482520002574) (lf 974871) (lf 974871)) (lf 16577880247)) (node (node (lf 12282224791) (lf 116561319788628) (lf 12282224791) (lf 12282224791)) (node (lf 17114325179) (lf 950340894362599432) (lf 17114325179) (lf 17114325179)) (node (lf 6241820701) (lf 140751448309840) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 417827) (lf 756688308603781144) (lf 417827) (lf 417827)) (node (lf 8560262142083443769540) (lf 17181696160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 1153052360450097232) (lf 15906676933) (lf 15906676933)) (lf 3408201))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 810731504132325400) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443753096) (lf 950373881590972452) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 1153055660864077932) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370117) (lf 107213927612432) (lf 110511187370117) (lf 110511187370117)) (node (lf 1564843) (lf 900822184887795740) (lf 1564843) (lf 1564843)) (node (lf 62128917192781) (lf 1098966279136378888) (lf 62128917192781) (lf 62128917192781)) (lf 140203907735787)) (node (node (lf 1225023080250834952) (lf 954870333990141982) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12282388647) (lf 98967590240308) (lf 12282388647) (lf 12282388647)) (node (lf 2023641) (lf 7674611224670521081870) (lf 2023641) (lf 2023641)) (lf 16577896681)) (node (node (lf 10330573011789929414664) (lf 131949717749827) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 950352988990685192) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 140753461575790) (lf 15101305037) (lf 15101305037)) (lf 3440913))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 819741997224149020) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 140751649718314) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129453998121)) (node (node (lf 13624254603) (lf 878300893584719896) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176328683662) (lf 1080976068271767580) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178595473) (lf 7674647250169005228040) (lf 132505178595473) (lf 132505178595473)) (lf 62129722695761)) (node (node (lf 14026940553) (lf 11544060028) (lf 14026940553) (lf 14026940553)) (node (lf 12148088985) (lf 7822239241346715402292) (lf 12148088985) (lf 12148088985)) (node (lf 6510288921) (lf 9002749779680795328532) (lf 6510288921) (lf 6510288921)) (lf 8523833451)) (node (node (lf 7969714099905612644488) (lf 837748699420655632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377215173) (lf 1098994316951322636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 8781695104366632828964) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408159))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 11342766217) (lf 92367298560028) (lf 11342766217) (lf 11342766217)) (node (lf 8117504253868195217548) (lf 1062965523690389572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7449960491)) (node (node (lf 918813498284261508) (lf 13087637532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6863008549520194945170) (lf 139646433460252) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696403) (lf 1153051256106614792) (lf 696403) (lf 696403)) (lf 17248952529)) (node (node (lf 46732801187861) (lf 100066497888310) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 927841587118587958) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 1062939682751217700) (lf 679963) (lf 679963)) (lf 141304358985967)) (node (node (lf 10551960982613777399830) (lf 6715425569931664982032) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 950363984912433172) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1153051258119880742) (lf 1892581) (lf 1892581)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 918833285130780700) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125265038) (lf 720654014831771656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057873069)) (node (node (lf 10671480971) (lf 123158389325852) (lf 10671480971) (lf 10671480971)) (node (lf 12148170901) (lf 900806795214782494) (lf 12148170901) (lf 12148170901)) (node (lf 8117540287063797563540) (lf 7674611223571009454092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16443662517)) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 1008918475039309900) (lf 8523341883) (lf 8523341883)) (node (lf 2056395) (lf 1062953976402378814) (lf 2056395) (lf 2056395)) (lf 3219847)) (node (node (lf 123705863954577) (lf 927825091356753944) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035271) (lf 122608701145156) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258149) (lf 1153049060707205182) (lf 7047258149) (lf 7047258149)) (lf 3375425)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599102173218) (lf 8264979098121896673304) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13758980235) (lf 1004407181648838694) (lf 13758980235) (lf 13758980235)) (lf 7449927719)) (node (node (lf 7379382255801213173892) (lf 900827137522073616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368207) (lf 1080966172666970140) (lf 1368207) (lf 1368207)) (node (lf 53331750363153) (lf 7674584199774221926408) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 88520417992841) (lf 86869740642334) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577454263) (lf 1144016571477246010) (lf 16577454263) (lf 16577454263)) (node (lf 1728663) (lf 8707800029585975410702) (lf 1728663) (lf 1728663)) (lf 17248985321)) (node (node (lf 84122774184073) (lf 139651063988348) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 950373879711924232) (lf 565315) (lf 565315)) (node (lf 778319) (lf 7674593222366639472676) (lf 778319) (lf 778319)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 927828389891653660) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 950373883335802942) (lf 112713566560397) (lf 112713566560397)) (lf 16175145191)) (node (node (lf 1155085) (lf 900827138058944536) (lf 1155085) (lf 1155085)) (node (lf 1384593) (lf 1008919572671741980) (lf 1384593) (lf 1384593)) (node (lf 132506252353741) (lf 7674728314962298044424) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792527921232)) (node (node (lf 3422724115) (lf 918841538447507508) (lf 3422724115) (lf 3422724115)) (node (lf 100067639099544) (lf 900818889842688052) (lf 100067639099544) (lf 100067639099544)) (node (lf 1777877) (lf 1153025968144105492) (lf 1777877) (lf 1777877)) (lf 17114816699)) (node (node (lf 2080595979) (lf 1008885487810871312) (lf 2080595979) (lf 2080595979)) (node (lf 125907840311429) (lf 1004392886386851854) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441441) (lf 1153051257985663012) (lf 141302345441441) (lf 141302345441441)) (lf 3522847))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 15637749925) (lf 102266124582940) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898083468) (lf 1044951125986181200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726059)) (node (node (lf 918828891648401540) (lf 107214597963804) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273685835922) (lf 837764099294576670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 8781289767206029213708) (lf 1728707) (lf 1728707)) (lf 16577896691)) (node (node (lf 99516071190675) (lf 918841538850160698) (lf 99516071190675) (lf 99516071190675)) (node (lf 483381) (lf 1080963974449463350) (lf 483381) (lf 483381)) (node (lf 104576584825608356753915930) (lf 936839992696242214) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 88521357615247) (lf 918813497142902800) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729796874309) (lf 140751649538068) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876131) (lf 8707800044979138199594) (lf 1876131) (lf 1876131)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 1080962874132037660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 720657313366704136) (lf 53331750412365) (lf 53331750412365)) (lf 1080994218402152652)) (node (node (lf 13892706439) (lf 10939760668) (lf 13892706439) (lf 13892706439)) (node (lf 134702322573461) (lf 1008893186271871006) (lf 134702322573461) (lf 134702322573461)) (node (lf 729159) (lf 8781587004781436207116) (lf 729159) (lf 729159)) (lf 1103514964915290292)) (node (node (lf 10268893331) (lf 927853686511222860) (lf 10268893331) (lf 10268893331)) (node (lf 34638576148511) (lf 1080980467123880020) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 1062957274937262148) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 123156108132504) (lf 83571205439512) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455598217) (lf 127558315409512) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 1153035866970128452) (lf 7852564549) (lf 7852564549)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 927825094444171288) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928551710733) (lf 950357389318963242) (lf 59928551710733) (lf 59928551710733)) (lf 15638257863)) (node (node (lf 7379454317793767399556) (lf 79173158985744) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1958031) (lf 954873077803057180) (lf 1958031) (lf 1958031)) (node (lf 123709085573325) (lf 7010510420318724866056) (lf 123709085573325) (lf 123709085573325)) (lf 17114718439)) (node (node (lf 114909770817679) (lf 900827139132686376) (lf 114909770817679) (lf 114909770817679)) (node (lf 135801968418983) (lf 112161729773644) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023623) (lf 738678309751390228) (lf 2023623) (lf 2023623)) (lf 17248887001)) (node (node (lf 10268893321) (lf 6641512492847125954576) (lf 10268893321) (lf 10268893321)) (node (lf 1613893) (lf 140751649439752) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 9002812838871671652388) (lf 1827023) (lf 1827023)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 86869740339228) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1062972120357503038) (lf 114912724033677) (lf 114912724033677)) (lf 16175145161)) (node (node (lf 9887797112474035109892) (lf 1080971123154092056) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 92487031319406406334308386) (lf 1080980466318344220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085524113) (lf 8707800026287440527368) (lf 123709085524113) (lf 123709085524113)) (lf 141303419363537)) (node (node (lf 12013707411) (lf 98964368547892) (lf 12013707411) (lf 12013707411)) (node (lf 3959840811) (lf 1008905280899776564) (lf 3959840811) (lf 3959840811)) (node (lf 15101272217) (lf 8781587009179482718228) (lf 15101272217) (lf 15101272217)) (lf 14020088513050675347548)) (node (node (lf 12550660251) (lf 6641539514444890226704) (lf 12550660251) (lf 12550660251)) (node (lf 8412670170696942895236) (lf 1004407180038225934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005191840) (lf 8560226090190170095654) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1908905) (lf 116559775957020) (lf 1908905) (lf 1908905)) (node (lf 100949364644900102929465414) (lf 1099008065611399276) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15772246187)) (node (node (lf 43432789794823) (lf 112163272884252) (lf 43432789794823) (lf 43432789794823)) (node (lf 7852171315) (lf 810734802667208734) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 747685508469276684) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 117110136316053) (lf 102265521143866) (lf 117110136316053) (lf 117110136316053)) (node (lf 434205) (lf 927843786141843514) (lf 434205) (lf 434205)) (node (lf 2056413) (lf 801734202898137130) (lf 2056413) (lf 2056413)) (lf 17249067249)) (node (node (lf 105014166282383) (lf 1143993478646038544) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877828) (lf 122606687879206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990891) (lf 1153025970157371442) (lf 1990891) (lf 1990891)) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 95119232770189) (lf 900819985864507420) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 747685508200841224) (lf 62127843434569) (lf 62127843434569)) (lf 1067481769849749676)) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322458773) (lf 7600869298665473605672) (lf 134702322458773) (lf 134702322458773)) (node (lf 778263) (lf 855771899660582926) (lf 778263) (lf 778263)) (lf 2023655)) (node (node (lf 10671546515) (lf 1144026468625399884) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 1144046255204171888) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 1062963872007028816) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 303139) (lf 6715326495137909162008) (lf 303139) (lf 303139)) (node (lf 128107668971721) (lf 134154579869812) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 9003056057440805912656) (lf 15638241477) (lf 15638241477)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1143997876692549656) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 1044951123436044330) (lf 59928551661581) (lf 59928551661581)) (lf 15503777959)) (node (node (lf 2885804043) (lf 1144021517400522768) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 1144024264971190300) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 1153012773199069192) (lf 132505178595529) (lf 132505178595529)) (lf 1974385)) (node (node (lf 10805715085) (lf 107214598930486) (lf 10805715085) (lf 10805715085)) (node (lf 1499317) (lf 123156846051424) (lf 1499317) (lf 1499317)) (node (lf 6510288981) (lf 1098966279941685268) (lf 6510288981) (lf 6510288981)) (lf 1153056760913527000)) (node (node (lf 14563877013) (lf 756683904920027152) (lf 14563877013) (lf 14563877013)) (node (lf 97926681115943859833552900) (lf 122606285062156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 8707800041680603316260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 1333122667058085896) (lf 819747494782369820) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 121509793800333) (lf 140750239719486) (lf 121509793800333) (lf 121509793800333)) (lf 7449976939)) (node (node (lf 112709673787525) (lf 89620801110044) (lf 112709673787525) (lf 112709673787525)) (node (lf 133603213615283) (lf 123153624596508) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855378520966094717072) (lf 8707908112678497615880) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17248952557)) (node (node (lf 1220629) (lf 900827140072210486) (lf 1220629) (lf 1220629)) (node (lf 138001528610995) (lf 9371783759039157452854) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 1153055654958497812) (lf 761931) (lf 761931)) (lf 14093884496544365527102)) (node (node (lf 1946329101) (lf 819749699845537808) (lf 1946329101) (lf 1946329101)) (node (lf 5302181895) (lf 122606285127700) (lf 5302181895) (lf 5302181895)) (node (lf 942181) (lf 8707908129171172032550) (lf 942181) (lf 942181)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3309941) (lf 2617368583) (lf 2617368583)) (node (lf 10994736881380117200906) (lf 139649520484380) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644899552838074382) (lf 720652915320127496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 68727060930637)) (node (node (lf 9731956871) (lf 116559171977244) (lf 9731956871) (lf 9731956871)) (node (lf 7852171301) (lf 819742001921966110) (lf 7852171301) (lf 7852171301)) (node (lf 119311307415701) (lf 1062937482385784844) (lf 119311307415701) (lf 119311307415701)) (lf 13724904574675183108148)) (node (node (lf 954862087250813074) (lf 918844288233209928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1423205655862738972) (lf 1144016568390221882) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 1826971) (lf 855781796473192498) (lf 1826971) (lf 1826971)) (lf 141304291786976)) (node (node (lf 8191210140627843072142) (lf 810731499300290584) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485861384) (lf 122607493185586) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 8560226103384309628990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178813))) (node (node (node (lf 79791760605864921497911300) (lf 89619861569552) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218125) (lf 1008906378532012060) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434513) (lf 936836692550746120) (lf 62127843434513) (lf 62127843434513)) (lf 62129856929871)) (node (node (lf 10035389073414974177288) (lf 878301993499017246) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512784544503578646) (lf 918826691282436136) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038938879508502) (lf 1098966279539032078) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783975)) (node (node (lf 12282159239) (lf 1144030866671910996) (lf 12282159239) (lf 12282159239)) (node (lf 140200551866527) (lf 116009215262728) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369933) (lf 1071984265401319528) (lf 8389369933) (lf 8389369933)) (lf 3326221)) (node (node (lf 1351843) (lf 927836091439497240) (lf 1351843) (lf 1351843)) (node (lf 7969930299079227113608) (lf 1004393987374891044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 1153055658985029712) (lf 15906676901) (lf 15906676901)) (lf 3424585))))) (node (node (node (node (node (lf 548869) (lf 3391821) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 6863008534118911098904) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302231115) (lf 1044957720103157796) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1153055660998295662) (lf 1892455) (lf 1892455))) (node (node (lf 110511187435657) (lf 878300893047848976) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400975) (lf 918836583665713180) (lf 1400975) (lf 1400975)) (node (lf 53331750395921) (lf 140748226887688) (lf 53331750395921) (lf 53331750395921)) (lf 16175194347)) (node (node (lf 79724190736521) (lf 1080971123556745246) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282388631) (lf 918834391085056054) (lf 12282388631) (lf 12282388631)) (node (lf 1777815) (lf 7674701296663068655630) (lf 1777815) (lf 1777815)) (lf 2023669)) (node (node (lf 1261056275853262868) (lf 131954482577520) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1144019321196298398) (lf 1004407179635572744) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 140753864228980) (lf 14832804045) (lf 14832804045)) (lf 3457297))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 10847144912192706764834) (lf 837756396002066460) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912724082885) (lf 950363986925699122) (lf 114912724082885) (lf 114912724082885)) (lf 13282160193960349040680)) (node (node (lf 10403045515) (lf 878301993096364056) (lf 10403045515) (lf 10403045515)) (node (lf 1417385) (lf 112158508154908) (lf 1417385) (lf 1417385)) (node (lf 123709085556937) (lf 7674701293364533772296) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488510992464)) (node (node (lf 14027071633) (lf 13087637628) (lf 14027071633) (lf 14027071633)) (node (lf 1482921) (lf 819754096549871668) (lf 1482921) (lf 1482921)) (node (lf 5973286937) (lf 1153011674492731412) (lf 5973286937) (lf 5973286937)) (lf 8523833403)) (node (node (lf 1269787) (lf 900799095143366672) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 1004384090293698574) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474257) (lf 9003056033251550101540) (lf 141302345474257) (lf 141302345474257)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 15637749927) (lf 1144006672784883740) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 1071972722945146948) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960235)) (node (node (lf 7527046280383705464964) (lf 98966985670684) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273753084066) (lf 6862945487022662680606) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942163) (lf 1153055654153191432) (lf 942163) (lf 942163)) (lf 9445818464107210014928)) (node (node (lf 83417800140907063963435012) (lf 107214598537270) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 954863184882860086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 1071946882005975076) (lf 1007691) (lf 1007691)) (lf 141304358953199)) (node (node (lf 10551960982613777399822) (lf 810727106085814288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 1004407180440879124) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 1153019372550635562) (lf 1925349) (lf 1925349)) (lf 3195179))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 129205167038635) (lf 927840484519739420) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 7010402333927667777544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 130307900154029)) (node (node (lf 13892706443) (lf 131952334995484) (lf 13892706443) (lf 13892706443)) (node (lf 16443154611) (lf 918821193724297246) (lf 16443154611) (lf 16443154611)) (node (lf 9003002018649834406036) (lf 7674701295563557027852) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16443547861)) (node (node (lf 2080579607) (lf 109962102538312) (lf 2080579607) (lf 2080579607)) (node (lf 4228309023) (lf 1144026463994871884) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1071961175657136190) (lf 1663131) (lf 1663131)) (lf 3227907)) (node (node (lf 123705863905425) (lf 954846689523630104) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455614601) (lf 116012436684880) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 1153051259730493502) (lf 7852630117) (lf 7852630117)) (lf 3440961)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 10773348921001831055364) (lf 837753101896597528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197963) (lf 950373881725190182) (lf 13893197963) (lf 13893197963)) (lf 6912794663)) (node (node (lf 7379454313395251101828) (lf 918841536031588368) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1958055) (lf 102262903357468) (lf 1958055) (lf 1958055)) (node (lf 62127843385361) (lf 8781388844198808289288) (lf 62127843385361) (lf 62127843385361)) (lf 17114734831)) (node (node (lf 9731956873) (lf 107212987924510) (lf 9731956873) (lf 9731956873)) (node (lf 12282290327) (lf 918844286689706056) (lf 12282290327) (lf 12282290327)) (node (lf 1827015) (lf 8781587005880947834894) (lf 1827015) (lf 1827015)) (lf 17248985305)) (node (node (lf 10268893333) (lf 684626310076760080) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 936823495659749384) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 8781397866791225835556) (lf 1040479) (lf 1040479)) (lf 3227925))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 15503515783) (lf 954849988058529820) (lf 15503515783) (lf 15503515783)) (node (lf 130305886871693) (lf 1044951124778221630) (lf 130305886871693) (lf 130305886871693)) (lf 15638257865)) (node (node (lf 42332338626571) (lf 918841536568459288) (lf 42332338626571) (lf 42332338626571)) (node (lf 1974417) (lf 1080977167783411740) (lf 1974417) (lf 1974417)) (node (lf 123709085556881) (lf 8707745983091911983112) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107217)) (node (node (lf 3422773267) (lf 1080971125033140276) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 918833288352202804) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 1153029266679037972) (lf 14564368537) (lf 14564368537)) (lf 16846315707)) (node (node (lf 3959676955) (lf 1080943082922541072) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172896167502018) (lf 1004393985898496014) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345375905) (lf 1153055656032239652) (lf 141302345375905) (lf 141302345375905)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 15637749925) (lf 109962706092060) (lf 15637749925) (lf 15637749925)) (node (lf 61028331806735) (lf 1044957723055947856) (lf 61028331806735) (lf 61028331806735)) (lf 16846282987)) (node (node (lf 1171471) (lf 102265520603164) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 94568604205086) (lf 1482805) (lf 1482805)) (node (lf 1990867) (lf 7231790286609372577804) (lf 1990867) (lf 1990867)) (lf 16443662515)) (node (node (lf 117108257235091) (lf 954870335869190202) (lf 117108257235091) (lf 117108257235091)) (node (lf 483357) (lf 1144014369366966326) (lf 483357) (lf 483357)) (node (lf 1827037) (lf 1044926383753330726) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318)) (node (node (lf 105014166282395) (lf 927820696397660176) (lf 105014166282395) (lf 105014166282395)) (node (lf 44535120437257) (lf 116009483894820) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925351) (lf 8781587021274110623786) (lf 1925351) (lf 1925351)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234469) (lf 98964368424988) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434573) (lf 7674512142180183867400) (lf 62127843434573) (lf 62127843434573)) (lf 1080994218402152620)) (node (node (lf 13892837519) (lf 8322048028) (lf 13892837519) (lf 13892837519)) (node (lf 12148056213) (lf 1080950780309930014) (lf 12148056213) (lf 12148056213)) (node (lf 974937) (lf 1153035863212032012) (lf 974937) (lf 974937)) (lf 8523800631)) (node (node (lf 10671562903) (lf 954875284275494988) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705591) (lf 1144030862041382996) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 1071964474192019524) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 123156108132496) (lf 1143997876691763224) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906181) (lf 129756533358700) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 1153051260133146692) (lf 7852564517) (lf 7852564517)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 954846692208443416) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162629) (lf 950363986388828202) (lf 59928820162629) (lf 59928820162629)) (lf 15638257831)) (node (node (lf 1138699) (lf 89619862355984) (lf 1138699) (lf 1138699)) (node (lf 12819194023) (lf 1008916274136809500) (lf 12819194023) (lf 12819194023)) (node (lf 132505178595533) (lf 7674593206973476683784) (lf 132505178595533) (lf 132505178595533)) (lf 16040911055)) (node (node (lf 88520417976457) (lf 954870334661230632) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 113261241401422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 882793497827508244) (lf 1630359) (lf 1630359)) (lf 2105577)) (node (node (lf 88520954912905) (lf 6715299469142098378768) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734412161093) (lf 1004380791624548364) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 1153019372147982372) (lf 2089183) (lf 2089183)) (lf 3408153))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 1144001175226662940) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510062301325) (lf 1071972722542493758) (lf 121510062301325) (lf 121510062301325)) (lf 15638012073)) (node (node (lf 95117487743115) (lf 89620399226904) (lf 95117487743115) (lf 95117487743115)) (node (lf 92487031319405306755432466) (lf 116556554731548) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132505178546321) (lf 8781587002582412951560) (lf 132505178546321) (lf 132505178546321)) (lf 17248952559)) (node (node (lf 12013723795) (lf 107214464319540) (lf 12013723795) (lf 12013723795)) (node (lf 3959775259) (lf 1080962874937835572) (lf 3959775259) (lf 3959775259)) (node (lf 1777865) (lf 1153035863748902932) (lf 1777865) (lf 1777865)) (lf 2089087)) (node (node (lf 12550627475) (lf 711647914283483152) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 950367283044712462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 8707800042780114944038) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 1342104577679573002) (lf 123156845821980) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100948774286038799349235726) (lf 140753327775852) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9224444023324234301610)) (node (node (lf 9961376916589078724614) (lf 113260637044764) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 855771899526365196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 117110136283269) (lf 102262903431226) (lf 117110136283269) (lf 117110136283269)) (node (lf 1024053) (lf 954865383906115642) (lf 1024053) (lf 1024053)) (node (lf 1810587) (lf 855777398426681386) (lf 1810587) (lf 1810587)) (lf 17249067233)) (node (node (lf 8191075032088930599054) (lf 711652306021744664) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135164195684672269221896) (lf 116009886548010) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925315) (lf 8560226096787239862322) (lf 1925315) (lf 1925315)) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 918834384642424860) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523123217) (lf 765699906710355976) (lf 44535523123217) (lf 44535523123217)) (lf 1080994217999302828)) (node (node (lf 44531361898509) (lf 107213927727134) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098977826827436180) (lf 810740300225347624) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974919) (lf 882793497424855054) (lf 974919) (lf 974919)) (lf 2023607)) (node (node (lf 12282159251) (lf 113262784905294) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866551) (lf 630578720192692232) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 1071971071261786192) (lf 6241820749) (lf 6241820749)) (lf 3178765)) (node (node (lf 319523) (lf 6862900447727854010392) (lf 319523) (lf 319523)) (node (lf 119311039013001) (lf 134155385176180) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 1153049061915164752) (lf 15638241445) (lf 15638241445)) (lf 3293509)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855906) (lf 756691601501437980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59929625468941) (lf 1062965521945559082) (lf 59929625468941) (lf 59929625468941)) (lf 9076870068535266164902)) (node (node (lf 9597722763) (lf 107212584484888) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 927853678659469340) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 7231889363602151653384) (lf 114912858284177) (lf 114912858284177)) (lf 62129856946281)) (node (node (lf 14026940557) (lf 112163273670732) (lf 14026940557) (lf 14026940557)) (node (lf 12282306713) (lf 131952939073648) (lf 12282306713) (lf 12282306713)) (node (lf 5973385289) (lf 140748226986004) (lf 5973385289) (lf 5973385289)) (lf 2056315)) (node (node (lf 10805780617) (lf 94567663894544) (lf 10805780617) (lf 10805780617)) (node (lf 117111747322053) (lf 950352989259120652) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 8781587017975575740452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667058069512) (lf 837761893560287260) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 130305886822541) (lf 140752455188542) (lf 130305886822541) (lf 130305886822541)) (lf 7315742763)) (node (node (lf 112711552868493) (lf 107212987154460) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816619585683) (lf 1144037459110920220) (lf 102816619585683) (lf 102816619585683)) (node (lf 8855446076609906966672) (lf 8781695088973470040072) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175177937)) (node (node (lf 29139004497941) (lf 918841538581725238) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 900819989354315830) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 747687708834709540) (lf 1007709) (lf 1007709)) (lf 14093884494345342271550)) (node (node (lf 10478164980977407000588) (lf 1080958478233501712) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 950349691261059092) (lf 13893181639) (lf 13893181639)) (node (lf 827459) (lf 8781695105466144456742) (lf 827459) (lf 827459)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 819754091852234780) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 7010393326728413020168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13429788193594314408036)) (node (node (lf 10671497359) (lf 116553870237724) (lf 10671497359) (lf 10671497359)) (node (lf 7852171285) (lf 9371765731446508404766) (lf 7852171285) (lf 7852171285)) (node (lf 134704738771093) (lf 140748226920460) (lf 134704738771093) (lf 134704738771093)) (lf 112434676543674628493180980)) (node (node (lf 7822230218758660702340) (lf 927851487487967304) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564735) (lf 1008916276016054344) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 936846589766008882) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 8191210140077751713934) (lf 819738698689249304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614661) (lf 116011228725310) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 8707800055974254477374) (lf 1876069) (lf 1876069)) (lf 3244349))) (node (node (node (lf 79791760605869319544422404) (lf 107212047613968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1080963973643681820) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1044923083607834632) (lf 53331750395977) (lf 53331750395977)) (lf 69826572574823)) (node (node (lf 10035389073414974177288) (lf 878304192522305566) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437512780695877238806) (lf 1144006672785571880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777875) (lf 140748226936846) (lf 1777875) (lf 1777875)) (lf 17114783927)) (node (node (lf 6715326495144419672198) (lf 123156242071648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 122606285029384) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 140753058922600) (lf 6241755165) (lf 6241755165)) (lf 3211535)) (node (node (lf 1368227) (lf 94568201551896) (lf 1368227) (lf 1368227)) (node (lf 8560226109437932765320) (lf 950352990869733412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1153051262549065832) (lf 16443547845) (lf 16443547845)) (lf 3457353))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 55528088969221) (lf 7600878297068635340824) (lf 55528088969221) (lf 55528088969221)) (node (lf 13893214411) (lf 140751649669156) (lf 13893214411) (lf 13893214411)) (lf 7449944167)) (node (node (lf 110512261243017) (lf 878301992559493136) (lf 110512261243017) (lf 110512261243017)) (node (lf 1958059) (lf 954865381221548060) (lf 1958059) (lf 1958059)) (node (lf 62127843418129) (lf 6272631650169745866760) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735783)) (node (node (lf 88520417992845) (lf 86869740380190) (lf 88520417992845) (lf 88520417992845)) (node (lf 16577388723) (lf 100067101868086) (lf 16577388723) (lf 16577388723)) (node (lf 1728711) (lf 1153025967741452302) (lf 1728711) (lf 1728711)) (lf 2105591)) (node (node (lf 1261056275853262856) (lf 1144046259834699888) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 2621502) (lf 950367282642059272) (lf 2621502) (lf 2621502)) (node (lf 123160135106764) (lf 6272640672762163413028) (lf 123160135106764) (lf 123160135106764)) (lf 3490065))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 900806791724777500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 950367286265937982) (lf 114912724082829) (lf 114912724082829)) (lf 108807456308923179341512744)) (node (node (lf 13624500363) (lf 837759151089598488) (lf 13624500363) (lf 13624500363)) (node (lf 1417361) (lf 1144026463994478620) (lf 1417361) (lf 1417361)) (node (lf 132505178579145) (lf 8560145008904202862600) (lf 132505178579145) (lf 132505178579145)) (lf 1657386792662171728)) (node (node (lf 7674566190327676371080) (lf 139651064365182) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1482905) (lf 7527109350565335220276) (lf 1482905) (lf 1482905)) (node (lf 15101272277) (lf 9002812830075578630164) (lf 15101272277) (lf 15101272277)) (lf 17114816755)) (node (node (lf 2080612379) (lf 927820693310242832) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 116009215311886) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345441489) (lf 1153049058962374692) (lf 141302345441489) (lf 141302345441489)) (lf 3473695))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1384613) (lf 98967589650460) (lf 1384613) (lf 1384613)) (node (lf 8707854109071898132620) (lf 1098994320709419076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846266603)) (node (node (lf 918828891648401546) (lf 107214463729692) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 756691607138664478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679955) (lf 6272532573176966791180) (lf 679955) (lf 679955)) (lf 1990771)) (node (node (lf 83418980840616371454885892) (lf 1144021519950659638) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998013082) (lf 9371900852629469298742) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 1098968479770247204) (lf 614427) (lf 614427)) (lf 141304358887615)) (node (node (lf 10551960982613777367054) (lf 819734305340571664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 950367283447365652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 1153025969620500522) (lf 1990885) (lf 1990885)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 954862082686615580) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 7674485120582419595272) (lf 1712209) (lf 1712209)) (lf 132507057627309)) (node (node (lf 10671480967) (lf 131954482479132) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 927828392979054622) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 1153029266142167052) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443547829)) (node (node (lf 3691192343) (lf 109964250021960) (lf 3691192343) (lf 3691192343)) (node (lf 8523341879) (lf 1144027563506499662) (lf 8523341879) (lf 8523341879)) (node (lf 2056347) (lf 140750240350270) (lf 2056347) (lf 2056347)) (lf 3252619)) (node (node (lf 88521290481808) (lf 1008889885857382424) (lf 88521290481808) (lf 88521290481808)) (node (lf 119311039013061) (lf 122609506451536) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 1153052359242137662) (lf 7315693637) (lf 7315693637)) (lf 3473729)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 900803496679899160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634004080183119200394) (lf 1044957720237375526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040927463)) (node (node (lf 7379454317793297612932) (lf 1008895936393117712) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564815) (lf 1144016568389681180) (lf 1564815) (lf 1564815)) (node (lf 62128917192721) (lf 1153011673687425032) (lf 62128917192721) (lf 62128917192721)) (lf 16175194319)) (node (node (lf 114908697059465) (lf 1144021518340046878) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388711) (lf 954873083708735560) (lf 16577388711) (lf 16577388711)) (node (lf 2023647) (lf 1153035863346249742) (lf 2023647) (lf 2023647)) (lf 2105589)) (node (node (lf 88520954929289) (lf 5829855753602429288464) (lf 88520954929289) (lf 88520954929289)) (node (lf 1630403) (lf 1004417075240370184) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 1153012775078117412) (lf 778271) (lf 778271)) (lf 3277077))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 1008893184392282140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301381) (lf 1044957721847988286) (lf 121510062301381) (lf 121510062301381)) (lf 16175145189)) (node (node (lf 42333143965709) (lf 954870333587488792) (lf 42333143965709) (lf 42333143965709)) (node (lf 131952939434128) (lf 113258019799068) (lf 131952939434128) (lf 131952939434128)) (node (lf 132505178579089) (lf 9002893888271801679880) (lf 132505178579089) (lf 132505178579089)) (lf 16175194349)) (node (node (lf 10134659219) (lf 98964368424995) (lf 10134659219) (lf 10134659219)) (node (lf 4228341811) (lf 927840487606960180) (lf 4228341811) (lf 4228341811)) (node (lf 15101272265) (lf 8560226080294565445652) (lf 15101272265) (lf 15101272265)) (lf 16846250171)) (node (node (lf 10671579283) (lf 79173158928400) (lf 10671579283) (lf 10671579283)) (node (lf 7822338331541218279556) (lf 950352989393338382) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 8560054953404329705510) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 128104447385737) (lf 112161729380380) (lf 128104447385737) (lf 128104447385737)) (node (lf 43435743043599) (lf 1062965524495695952) (lf 43435743043599) (lf 43435743043599)) (lf 16040943819)) (node (node (lf 43432789811215) (lf 107214866432028) (lf 43432789811215) (lf 43432789811215)) (node (lf 3557187621) (lf 1144008873956327454) (lf 3557187621) (lf 3557187621)) (node (lf 1728659) (lf 7674512144379207122956) (lf 1728659) (lf 1728659)) (lf 16577880243)) (node (node (lf 117110136283283) (lf 1080971125435793466) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024059) (lf 900822188377571386) (lf 1024059) (lf 1024059)) (node (lf 1810643) (lf 1071947981517602854) (lf 1810643) (lf 1810643)) (lf 9445881518900173848766)) (node (node (lf 88521357582479) (lf 954842294161932304) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259970569) (lf 122606553661476) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1153035865225297962) (lf 1990887) (lf 1990887)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 1144013269854748700) (lf 11611234445) (lf 11611234445)) (node (lf 44535523155985) (lf 8559955857719852957704) (lf 44535523155985) (lf 44535523155985)) (lf 8855504637150434525356)) (node (node (lf 7600770206283894702214) (lf 13087244316) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 1144001175227432990) (lf 16443154597) (lf 16443154597)) (node (lf 729111) (lf 720657313769357326) (lf 729111) (lf 729111)) (lf 2023667)) (node (node (lf 10268893319) (lf 1080976073842098252) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 1080987064193646688) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321741) (lf 140750643003460) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1008894837821472912) (lf 774706007527112728) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 119310502109321) (lf 129757338665068) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 8707908152260916215888) (lf 6778560549) (lf 6778560549)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 1008889887736987672) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 950367284923760682) (lf 44535388872717) (lf 44535388872717)) (lf 16040911047)) (node (node (lf 1006739467) (lf 79173159247888) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 1080973869248479260) (lf 12819193999) (lf 12819193999)) (node (lf 114912858316945) (lf 8707610875103090622472) (lf 114912858316945) (lf 114912858316945)) (lf 17114718415)) (node (node (lf 9731940489) (lf 107213659013160) (lf 9731940489) (lf 9731940489)) (node (lf 12282405033) (lf 1144027566593523790) (lf 12282405033) (lf 12282405033)) (node (lf 2023575) (lf 936836693356052500) (lf 2023575) (lf 2023575)) (lf 2105561)) (node (node (lf 10805780629) (lf 684626316519211024) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 950340894631034892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 8560145024297365651492) (lf 1826975) (lf 1826975)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 94569274605596) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323533) (lf 1098994320306765886) (lf 130306155323533) (lf 130306155323533)) (lf 8855486620552901755048)) (node (node (lf 112709673787531) (lf 107212585271320) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 1144030862041055260) (lf 102816619602099) (lf 102816619602099)) (node (lf 132506252353681) (lf 9002947931467330224136) (lf 132506252353681) (lf 132506252353681)) (lf 16175177961)) (node (node (lf 12013756563) (lf 1144021519816441908) (lf 12013756563) (lf 12013756563)) (node (lf 8254873643) (lf 1144013269855338548) (lf 8254873643) (lf 8254873643)) (node (lf 14564270233) (lf 9003056024455457079316) (lf 14564270233) (lf 14564270233)) (lf 14093884496544902529118)) (node (node (lf 12550627467) (lf 7600815242275805528080) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1099000914155307022) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8781587019075087368230) (lf 843877) (lf 843877)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3228021) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965346338) (lf 131952938975260) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100949364644900102929465358) (lf 140753461166163) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1941613)) (node (node (lf 9961593089371192508422) (lf 113262784528412) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987412501) (lf 7822239229252087496734) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 936836692819181580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727329169461)) (node (node (lf 810731505810817156) (lf 107214866972730) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1024029) (lf 1008908579434659898) (lf 1024029) (lf 1024029)) (node (lf 1827019) (lf 936842191719497770) (lf 1827019) (lf 1827019)) (lf 141304358904033)) (node (node (lf 8191210140627843104918) (lf 756688302966538264) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754491495030974873608) (lf 122606956314666) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990851) (lf 1153055656971763762) (lf 1990851) (lf 1990851)) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 107214866432035) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 927841584031383580) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192783) (lf 855771899257929736) (lf 62128917192783) (lf 62128917192783)) (lf 1957999)) (node (node (lf 44531361898505) (lf 878300893987373086) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 819747499480105000) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 936836692953399310) (lf 581655) (lf 581655)) (lf 17114783987)) (node (node (lf 10671546503) (lf 1080980471888609364) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 1004380791356112904) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 1098992669026058320) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 352291) (lf 711652312329994264) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 17181597856) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 1153051260938453072) (lf 16443613413) (lf 16443613413)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 94568603435036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947140) (lf 1071972721200316458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1908841)) (node (node (lf 10403029131) (lf 878288798956634136) (lf 10403029131) (lf 10403029131)) (node (lf 16040583335) (lf 954875276826345500) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353743) (lf 7674611221371986198536) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946257)) (node (node (lf 10805715081) (lf 116561320181844) (lf 10805715081) (lf 10805715081)) (node (lf 1499305) (lf 139649520484476) (lf 1499305) (lf 1499305)) (node (lf 5973385241) (lf 6567779561946705330196) (lf 5973385241) (lf 5973385241)) (lf 8523849851)) (node (node (lf 119307817394313) (lf 810727101253779472) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840344261) (lf 950367282910494732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 1153035864822644772) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (node (lf 1384615) (lf 900812289282998300) (lf 1384615) (lf 1384615)) (node (lf 130306960629901) (lf 950373883738456132) (lf 130306960629901) (lf 130306960629901)) (lf 8255299691)) (node (node (lf 112711552835717) (lf 107213658325020) (lf 112711552835717) (lf 112711552835717)) (node (lf 133603213631667) (lf 131949717749788) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855446076609906933904) (lf 9003056017858387312648) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 17248952553)) (node (node (lf 46731190542357) (lf 954870335600754742) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 7600977392753112088630) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 936838893184614436) (lf 761883) (lf 761883)) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 94567664680976) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 950352989795991572) (lf 15503794375) (lf 15503794375)) (node (lf 876647) (lf 9003056034351061729318) (lf 876647) (lf 876647)) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 837768490630152220) (lf 12550774955) (lf 12550774955)) (node (lf 8191291231262545068174) (lf 7674476113383164837896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13429734148749317144652)) (node (node (lf 113810124972175) (lf 116561319460892) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 837756400431480862) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 7674584201973245181964) (lf 134704470204565) (lf 134704470204565)) (lf 13724936101521842143284)) (node (node (lf 954862087049461892) (lf 954873085252239432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341815) (lf 1144024264971616328) (lf 4228341815) (lf 4228341815)) (node (lf 2056403) (lf 140749435043890) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 88521357598865) (lf 837753097467166744) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595147973) (lf 122608298491966) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 8781587032269226901566) (lf 7315726437) (lf 7315726437)) (lf 3277117))) (node (node (node (lf 110510650499207) (lf 878288798419763216) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 100063880069148) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1062937482117349384) (lf 62127843418185) (lf 62127843418185)) (lf 62129856897103)) (node (node (lf 1225023080250851340) (lf 900827138461597726) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11437512784544503480342) (lf 837768498280611892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1827033) (lf 7674584203072756809742) (lf 1827033) (lf 1827033)) (lf 16577781943)) (node (node (lf 1253401) (lf 123158389555296) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 1004392885984198664) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 1099008062188847212) (lf 8389369885) (lf 8389369885)) (lf 3244303)) (node (node (lf 1400995) (lf 7600869289869380583448) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 950357388916310052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1153055660595642472) (lf 16443547813) (lf 16443547813)) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p25636 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171c10a8c8b03e617b401c82110f66211c42c87b110ba1ddc36c86db0e62134c65c8cb319561aec335866d082210f41388e6318bd3a7604c80b28cbb32d465987310cb93a6e1c584d307313a6638c85189d2f00641654e0d8c863832738c5f7042a322c014803d007200d46558c6d18be0e3426f8e709d2b07cc2f682db04153a0665a860b0c863a0232ec63b0cb93a4e3e187b904ae09542df8007044d3a3673683b48cc7026410a8c8b194a07cc331833104a9198e3d68215191600d40f986630ec708442f685e30e072e2465b46638cc632543e287630f761eb410a8c8b006a1c0c6524e8b8e2a32e2381c2cd042a322c0f98703196e3a2c70485b7044a0bdc17c8ca304021b347058e029d170854645823517111c0e10a82db1915198e3d68215191600d47458cb11d1a328c38186629d230fb431b47038e220b6c65b46638c2a07f410a8c8b03e62e2c5c78211041217742f485ed0bde08c46598cb719561b341c685db0cc618dc38183ed062201a41174e8d9d1632c43d68215191600d40f98e8d042217b4747c711196d3a3610a82cf19153a2e3d68215191600d40f985e31d0a0842744c06b045d3a1e027864e9d0b0b340fe82151916380c16782db194632dc18186cd1c153a0e0db81b5004d3a060fb87b90f86089c00382589cff32cc39886609cfb1f1c3b38e529cf7190c65a475d8eba002a3b0c761001539e63668cb69cef07d4112822705f2016c652829718cd39d642e88409ce70e34738c43d076939be1c585eb09a60e6a736c439085215a23e6c8610f99216e0c3876f8ede1e7242bc563088d112e36e81470896216a422c38d076920fe03585188ebf215c36c465f8c7a07dc32f421d8bfe07ec177821c8cbf026420d865f107e1d7c3e182588edb1db44224e6b90c21ee2734c1fb00a2180411047bd844e016c63347678ece1ef2733c19718f5395631e8256971b19ac32386490ad12e26658870b197108663878cb8842b085410c47cf8f76218c3e247798d7632e23b8c4130ee91dae1c680510c020ec236fc28f18cd17961c680510c020eca225c76b0f2111163dc8224882721843e143378f76218c3e74335823631ea173c44b0aa2111210ac1fb04f209dc1368cb318be327c10a8e551956180417382a504410b9e72a8cab0c0209e4659827718be09b464f8215013218f416682e718da399465182e9196e179465b873118da00cc0dd80990c7a07dc5c68b8917161b7c3af87c304b60cdc19a84130cc202cc421841d90461de2209c1bb071a104420e841307620ed42a58529103e13943b88581104a168455d46df806606ec1c6877510aa02cc20883b509a21b7a732c03303760e3404c81f7066604ac12d87c30ebe1dd43c580b3028e104426883b485cf0b3431e81f705ce0bcc6518cb70666179439886c904b61f0c3af88550db1395613b8c5f04da327c04c8279196618f40fb85e7083600dc72a8e6519460ccc12d87c30ebe1dd441f80b30cc206ec3988c6d05e632da732c03707160b9c1748c6d196e06ec26980b3073639863bb8e5f90ba1fca72ac27718be00dc13c8cb30836179c1c5826d193e085404c863d03ee07ec15282210b8e17fc65b87310cc220fc420875f0ece1f0c3f9825b07360cb419984d3194639546364215813218f40fb81fb002200a40288215009a32ac636838b0bce106c0dd80b30eea1ddc3af87670f861fcc12d839b065a0ccc2698ca3196e397636682c88433091c0fd8e5b1956397c0148049009a317c6368219043a0b3417082ef194632dc0fc812b0d92134c0dd81471cba1e2a10cc04d18da012462f802900220e2c0fd85c70bba17d42fd85ff043232c46598cb70836134c1cd87ef0fe61d7c3b387b910661ddc7308e63993e02640dd80b29cc30a1c1428281196a319c64a863b0c0e016c0fa85c104521b2417b82c71945397e1238e5b195607ec10d821f059a0bb417082ef0bba17ec6368ca3196e32cc09584d303f21b2439886dd10aa39763af87cd056a0ccc1978c9f0506329272dc1fb00a2180410f4e5990ba1ec272bc5e90072084272ac133059119d62c085270b6119c633885c50ce9394e0fb805b044d394643687a09c9f13ec3d2885f1035380e64582d918d937fe7018dfe9a430b6c16e8d209c0b01643048226995f0e2c01e839b072e32bc1e584d318d932be65b83cb195d380e701869d1c091ff642787fc9c9b164429784b30b61392e2c884c90a4e1462724c5910a621d642d94e478b22124c203845e9c5f164c7174e45814209bc06043ed87da0f7c28c4e438c9a1a62720c72f0e5a176a71fce1f03ba100e0d8802687fb100c28083fc8c9f0e3426f85fd07691936327864d0ad138f64138e3b90d2204a71cc405084138de206846499a3091c66847418b2a14643a0856889e713e427987389c6b164c1de84070922117a719c25f068d38c62c884991c5f0ef42314e2d877a164424c845e9c571cac3a64e298b2212942c185ae9c4f165437e872b0ea2389614d83469c471e8443687929c431ce41a1c7a9105e21ca1a0c3430ace0d0270fc173035e077270ec487015e03fa70dc58f034e385a70cc1b303ad385e1b28e129c2b162428d856d0b3d384e0b481c29c23162424785230b45383e291859a8147027c05185689c1b07dc19882569c1704cc1634e0983e60832703c0470185) (q (ReplayFast.packedGroup 6 0xaf60148303192a0bdc10a8c8b007a17bc0f98287050a32d4633860b00b608a43dc88610f5a0ce202ac029060632541808ca504d60af41838305056e0bdc1008215191607cc65985e9085a1eb43d8886110ba1ee43e18841066a394c62f8c9f087e015465582e708362c041438355196a18ec330405585ee0e341cd826700a90e6e10a8c8b1966137c65b82db073510fe10a8c8b03e600a417b8cb3085a1eb443087c3060632541808ca50f72394c64f825f04d508962df822880ab085464581f3009e009c02a8225045217cc3048cb0885b0854645802904d60af415b842d006a0cd462f442d842a322c2f4833b83e60ce6108820d05b61c0a19ac0471cce055a12dc047066900a610a8c8b04b6317c01a8029196619442168cb70bda09ac196820103e61de439882110f621ecc42e88470fba21641ad81bb0cde31b426882e31c161b1c36e425b805232cc10a8c8b0ca210b465b85ed04d60cb40f9833b04de327c3bc8339005232cc19d826f193e18f4328842d196e1cc43bc8215191617b4135832d040207cc001803904b631b43e382e31c162174363875e867700a46598651085a32dc10a8c8b067600e463682e30ef20e6e3988b02867719443bc8215191619442168cb70bda07cc10887b10f6a217441188410fea0cec64f80a1197231ec32e811b055e391406382530096011c1cd433b8f5a21843e1802919660854645826b065a07cc72a43398c7a10fc108409588261eb2014c215191619442168cb70bda09ac19681f3067602540db833d0672327c6528779005208443d688610f86383436d8254805308546458029007a00d46558c5f087a09ec064442d84020b9436682c686771944135832d0402085464581f30c8e1b4419f833b058e327c65282cd05c60b946368cb7007217b410887ad0f6a218441187c30fea383465a86af085a09ec62f87bd04a910b610a8c8b196e17b433686710bf217c41cdc411195632bc65840958ca208546458b8b171e02542088e6d085a32ac62f85ef007a1ef473c8215191600f42f7838b0ca207cc3bc866f042213443da839b1d0b208c3fa4e79842a322c0f980b30eee21743d8877904211ef604c8097193e0a14633466f837631b463d82e3032e056a04ac26b065a0254138827b068e327c62f866f1d151de6100821519160b3416d8e79058d19be10a8c8b006a1f1c42e87b1041a1ef204ac0950c9619441008215191607cc1408287050a325465a8c670c16016c3bc866f0b8e17742fc85f1058e32ac65882cd007a08d41078227171339ac3d64095812a00a464f826b065a0d1c5c48e850f5a21843e18e8b842a322c0f982911cf6095a742c6510402085464581f3041a32c42f8866f0ba60b1c38882cd196e17b41084b89842a322c0f986b70d5e32c465a820d0c8610fe3d688610f86095a04ac43f012a327c135832d0402085464581f30ce21adc3578cb1196a178c321860704b61f1c42e87b1106a083400280390b8231b436382e31c15083610a8c8b0bc607cc10647918376294a19ac335019510fe64f843f18be0cd4062443f842a322c135832d03e600d404c86710d6e1abc6588cb50bc6190c12d87c710ba1ec4106c211041a3a145c4442d885a10fc2b44651842a04cc636826b05820ae409b8129004a004400f82011c063a2c6598e8d0ca232dc2fb8215191600e40f986eb0e22134465881470bc61e4410888230f69194610a8c8b007207cc2f682110f66211c3c78147028a1344269865102fe32ac323832b0bf20ecc2ed853504a60efc2004e8d837631ec62f811b04f60302745c133042a380c6368011003e09ac1968c8b03e617a472b87b110ba21043ee8219196e1cc41ad81bb18f6317c08d8e450186327c20886de971308d464a46db813632d41498c668ca32e2c5c784d109a632ac2fc8e8c876b08fc117426b842a322c1358201076a0b143668cb7058604cc63682df0db50ed61818c9505ee09ac10082151916194465b8e5d026631b470180391712085464581f30bc6182411a83b50421194632887bd9d1632c2328c21519160c0c64a82f70c1208d474a83b58f5a21841da44458266011c0ab43b5842a322c0f98444844b085464581f317162e3c1d983ed1962182411a822484d7085464582e5196e17b41718c6d00720b3410081f304221eb443087b90f863a7c1da87bd05960bdc1808303194a32547298c9f014209ac3288e7f850a32d4633860b00b608a2729c33104ae09542df800704511ef610a8c8b03e617b4166803904221ec442e8841003e004463d811b1c8a03040618c9f04f6104465987310dbf18f433043b59d3e085464581f305ca32dc2f682cd05c631b401c82110f66211c3c787b110ba1ddc42087ad10c21f0c1008b8b171e317c0dd87bd192a1b7c11a8cb106360b2c0088025025204d40a384d109a632ac1da85f307660fb430885da876b171473f841107691ef61468289050232d46528e0d193d1b7e1718c6d042a322c0f982e5196e17b4166803904221eb443087b90dbe1ef4305828719691ef610a8c8b03e60a143de46df98be1f0c3dc8215191607cc64f809904b23a4c2df83311ca61b7c6524e7f8c72085464585ed0166026464f864b1cfd09ae137826a8cbb085464585ed0d361ad435d865c9d3f0b341718c6d05ca1b6c65b4e638782009a36dc6c70ba6) (ReplayFast.packedGroup 6 0x2dd2754c165030906de0db840b0ad12c160398186937726ec0578b049c27163c1b78e12825316540944ea781c238b23c4c7ed0f1132660c08c8d8f2e1e0a404ccbd191a08d464c418990da20220c0c18909de06023e1c59103c21f0a752c7970fc9138626484e09d4702bc23780fe840f1324103484d909e2132315c6f30c561c6a750c5190e3618cc1e34e9f82ce216270cc37302f206cc2cb8e190f42077274cc7e3070d394e28f8e529d2f0c840f84e95893638ba272c4c909c93a4e1ba81b31c4e3a32710c58d1c413a3e0aa814f004d3a362cb817903660772745c4070ad13a262b284489c4b16242b8871f1c49388671081c28b6f165c2db412986ea04a2740c1c3045308a41c34e7f8a5a1ee2327c5550a9a193a26ac4c3072a13523eac86d0fa939ee3488e78903321b440c84fa9cf31bdc37d85da8c97192c1c34e778a9216f2738c591096214bc2d747eb8fda1faa736c871101b213c4064e6780ea061a729c13f030939160638e3d815e33723fcc58f06de1fe266dc0af19b5389639c863b0b3d380e71287bc996f165c1bd8e1889cb054c27245bb9c8216ea2cdc5210912166a65ac0df1c6932be26685688b770dc41a28347057e16ea651c48b193f01d40024c958946118a645c71f0b79319e2c184ab0b5d317e03a81828ff31c7c3fc8e12971f1484245859c9717038471a482d90da21ac2df44df8ae6137a3d0c0dd03e11b763f187e910da20bc3d0882d0dba070a106c4c904192dd626f81651062070c3d5c7ed0f552c062c184ad0b612bc616d8d94946f1e94433c2fb0faf217c3eb48598ae6148c26f8185108320a43cbc85f0f2d20d637986ef0bb51fe61a185bc8feb02bc292807507722dd40c384fb0f2621b440c47df85620d123e9c7e30fd221b441787a1105a070c29f859e844b089443547d18b2e0ddc70c47c58b2e1f0e1bb82188ca319443d040c98e521c9c2ed401f803e03223dfc4cd0e4e1b4a3dec5950e560dec3a847b98992161427247b189921392270c39d09c11ea60b483b48f3f1324270479b905e20b23bcc13305851d9671181848ec705941da475f8b2a0e0c381c68d0e9d024e0bb83c10a310246048800d01251b76277859e8db71b8437286c78d221a4c2ed46758dc61b9c2ed46738d1a1d22337c2b70681198e15b83448cbb1a0c34385da85e31634178465190da2092327c17903ad0bc62cf882510da1e8443582f0866f147c26183368c9720b441787e88c772094302c86d10d516fe2c686ed06ce1ce22dec58d0dda0dbc39c45bb84d2176a2dbc37302f2386226fc5230b3d10fe1de8400885b21a443343b58b1e0d840d681c28737204c19ec8690ff10ce6261851b09b238f470a433789b2061417cc81310d21e52178c1c309f21ce216ac3790e950af6307874885671324372864d0bb50a7e41787a8853b21a43cf42298f42089643687e2843305b470c42158b2219d2105caf106ae28da103c585073a138a102c61b0c321462094c72b01971bf43a5402983fa186c7444009905e1e6a003cca500520cbc6514005800a32940148ca3065e00a46518219196e1b2410a8c8b0bda0b540f98b8b171e04a464f8007192a07f4146828b019632d4633809b04ba1f1c42e87d1106a0acc15a82f7001217043028607076a32c403580690e123a62003c129193e00a46518219196e1b2410a8c8b05aa001465281f305f20acc3e988470f7e1f241028c67052632d4321860b000d081604d805b044a0972094c0291946086465b86c9042a322c16a8005194a07cc1428281050e319c64a8cb505f2016c30582b3066e08a2065c281051a39ec64f40078452001c12e40058506327c002885d0f8e032a002c20b0052328c10a8c8b0f6220d409482890522325465a82350c86182c6588e8f03e60b543648005042104a63e88765041600a46518215191607cc2dd8205025231b40958333056904a610a8c8b0bda32dc2f48cb30bde32ac10582070b7a07cc02784df0c9e10f462f809905120a3c64a8c6700b6002c178812902bd082e0148ca3042a322c0f9820b192a0a5414f829d193e32d463383350f8e21743d88338841700a4651821519160b3c19e8c9f042a322c15e820b0f5a319c43082a11d01001600285c0867b00a46518299196a182c73b87b910c21eb40148ca3042a322c19cc2cf0579032e1488e7b042a322c0f9828f0671031e063800f01950cee10086cf06263a5c117433984b6319a19ac64304b50af610a8c8b03e60af2105c05b03e60cd411385b70b7e082c04a825a866b07cc3dc87bb10c2218c3d687c5041616e412d42bd84163a5410485e9196e39c4659426b908e1f7a12dc09b04b108362c084e480ab0c4c28c402980520c0c64a8301194a0bdc02a820d193e085464581f304b61eb443087b9050e39fa12dc215191631b401c8e0303e61d8a106c215191631b401c8e0303e60ce443087ad0ec501560148303192a0c0465282f7042a322c0f98055041a09c413d8c9f18be0ce44308662841b2e3c5c5826b00aa0af4655833b193e00a41818c950602329417b8215191607cc19c88610f5a096c19a820d0bda1c0a12dc215191600d462f843d04b50cee2fc833d067e192c7368672857b00a41818c950602329417b8215191607cc2f7803d057a327c19a87ad10c20ce63dc87c31ca50cd610a833b1915))) (q (q (ReplayFast.packedGroup 6 0x3dc62a885ae9edf05040c24f6d9e0a209237dc0610df53dae1c885689ed31a343a74f6780ee04027b2c8310f1204027b1c56d0b393d863288e149ebf0d0c39e4f5d8c3e1aa27adc60f019139de28b81dc8fb31f643eb829f10de39da7acc407052611727abc2b70e560d12794c0cf1e52115a7aac269068d3d4e06781c09ea3196c5274ecb80e63b2a7a7c2110fee1eda709c1a71c253d360d381c29df70f1c28c481b819e3bea390c721103506c60d880e303a9322e0b48c8b0dda13ec4374f4b8f36167a7a4c72b0ea13d1e1de845c9e8b101440d46ef8dde1b4a281c5030a2e068a7a1c04b075d3d062b284469e7f0ee472b4bd1979a2f4411a8be89e7b0ecc2fc84469e77077479cc0e301ce009a79bc6f10e913cd615f86d29e67101c2324f318c022112797cd711a9608d469f4f2d901a20aa795c46b1cad3ca62a381c09e4f0ef425e4f25853a06f2791c51308c93c861c081d69e3f2034438873c903b16340b386ed103a21cc39b4f1d8d1e1172405c797101515de2bb81410dae136278dc56308913c6629486e507461e7a78bc6fd07021d42780cf011ca53c561c18f138e561d2a788c86f02ce13ea787c80d0f4d3c36022803f05cd3c2e2be829d100a06f42a384209e13151439b4f078a921ce2133c267068d3c1672886051cef39dc709484f8a4e213a781c1b303b93c063b7887490171e94405883c9dff195c3534efd8816110a77dc3b908a93be602283ae9def10242b44ef58a621d642da417582f605d2779c5310eb216ba778c0e108c13bbe3478460902b15cc2cf81a7104a39440e04807872a135c20f880710290e6e2ba83950736135a776c173004d3bae2b284649dd3196c3534d15872a3452773c40708b93b962a384549c0b178c704481f8afa04fc702400b8016207a771c5f307613b8634e84529dbf0be40c1475d8eba1e2a768c1870f2e20a42d14e659ca220942d14e57880a114a72ac79f0f6205541d84e3f809e0ec2713c0dd0f7d38161ca84d7102e1dbc7294c958f2e394a5c7c68108a521b60b38e5290d318d41fe48638be60eb2430c3bd07f1217e020804509c52176031851890b30e9c3cf484f8b0216ba0bac175004d0ace37082b2908f0b44732483d8b163b422c4c58910b11f4e2c487d28dbb162436e48378b2e38fa19cc56d067120ce1b88e26905f164c64a48238b122e3a049c5970125096e0fa825a904308dc70241f783ee39520f9c1f31cad07162c781c48b4716242d142b583f20ad2113c1f5044d09660fb825884ab07dc12a425783ee095a12ec1f704b90e5e1c5839687330e2c1cc421183e6084222ac58b08a9136626184d88b4316242d047398b1a1ce20e0c58f0381071e2c781c68e77163439d47378b1a1cda39fc58d0e7d116e2c5845a88b3162c22c44538b16114a22bc58b08ad083e0f9820e841307cc104481d905e20723c3c82f0f0d1ffe41787fe8f1b21743c6476190c61d823f8c8630fe11ebe43187ae900f213c4034785909e1e1227dc85f09f51f0642f87c0900b21a4402481b90da206a3f0c7e110791fde3f087f68ee7208c3b9478f908e1e3a2e0c8610b811d76430875c8b8320cc2e0481f906e17022a5c8210a95206e40f854a89f7206c27d481d903a13ea2cdc5890b353b760b481c38b1e070a76dc5230b3b16242ce430585ca1b3409a8305058d1386294858509c13a7e0b681d68e7b163439e4e178b1e385a15ec59505792c062c88b008ef308043bc42198b2e086219dc619067539be01d8e6e866b07dc19a4e5d84023972715c5951c5538de2c98e36844307ec11043ad871a0eb21d9c38d07651b4e26686d28273133c09c421f83f6087a10dc1fb043508be0fe822e8b6716442d945b18b2216c22d7c5910b5d13a626484e889c7132427144e78992139a207c391081d0ebe1c683ae87630e341d8445f8b26117a2dac5910b690f1e1c783c688c3164c230445d8b261172231c59308c511962c984648ea316543a847498b2a1d223a6c5950e990b2610082c88597080416542c784020b1a161c20105850b1610082c49c17080470541db8b2e076a0eac59703a9075e2cb81d683b3165c0ec474b8b2a1d2a3a7c5950e9d3a362978e9e8f7f0dcc74646f78dee1efa714c52f1c51387e2cb8e1e9db303847234ed782f20df40eec59703b91c0e2ca835d0e053b561df85189da7120c32d8df69da307042a384549d9f0ef424e84009d9b196c6c04ecb82ce383e2918589030e21047074ec98a46216c70a4ec7880e111a42dc85b10613b16319871a8df700fc044464f8702193a15ec6fb05793b0e2c983bd0a310b562ca86f105a93a7e2c88583094a16c273ac5910a6a1d6425885b49c73162474f47f39cea1fca409c81310d21e540c04c678b22319a19ec3b91c720f5419e88049d8317d431b4ebf8de21d4c1e9c59505ab1cac16a439b87360f4a26fc58909bd3af60b68cb68b3f16242cf4ebb8b1e05940e14eb986ce20062df87fb844a0e1a3f6c85f0ff51e763ce83d50fda2002435c86d0b1a21ac39c46738b2a19ca1b6c7250b1a0db4376873885e30bc427784ed1c413ade0578cd68197165c1c080ca89af130c26b4eb58b2216cc2d78eb3896e079a19bc13f066d3a062c78e809d6321243544eaf87720f62756c1890f011da60f28e4c8017002c41187689d5715cc0d38b758b1e) (ReplayFast.packedGroup 6 0x1a2624d88608d0b160427146638a7a15245ba454d8f5621d439d4385809617e473943198d121a142ed41f5840207fc1a4411b8caa176a019c325006504460fa8820806700cc2c8859702220e1408d803317660c6408b82af0a9a2f3c5e98bf90d7e2fac11a820a86330e140198bb30cc60c622a6c55b0ab20b842a6466397a62df480b823700b62faa2a6cbd7068913fe27f8bfb180a08dc5bf44ff89fe2e0411a8b9089ff08cc11c8c0e870b046c2ad855905120a041a34323822e1bea14ac55b0ab20d1414a8348828b1f4c1c3411b8b2e16548008145046200cc5d9901d17be3fe40ce8197170a2f141918c01047230bc08d82af0d7e30f2191cbb30a9a13fc0248e5b05de087c3cf8c29187217ec2698c3316310516191814517bd0c8e2c8859706460c665d9820a828b2b2418b8ac48223046c0f6405b8bea012410f403380b616442cb80331ff62ea2019c14500662ecc2ca859702220c5c18c8663070a2b3c1b08b0a870b0da41b18aca86332f7c6008bef170a082c1198af8822300cc5d9855b0ab2165c18c834505c604445cd8bbb17be06ec35b431980662b245ef811182223ffa14bc32504150516019855b0ab216442cb82e1068a0c6c5648ffb17bd00ce02d82cd0b2a16442cb8b7705c20bb41778297172a2ea45d88ba5176e07ac01981bb02561b240bf8319028a0e143c5832d0f9a0ad214bcb7705c2156c2ac85950b2e0c6c1c2829706912dde02d8b77051e2eaa5bbc05b06ba2ecc1478ba9201a2ddc809820b04662eb212bc64304ad2fbe2c88597033a042c0f7405b9ffa016a5f1c1ad1d752f5e141834885570aac105405b80b62fe42ca8591055a1d6a35bca1f06ca29222abc5950b220826361875a80b7016c5f88bb3202a0abc2ad8559050e0a445ef8347062e2b2202dcb9b1766016c1238e5b055e2fe45f18b9b0aae14342a684ff0d7e1aec3618beb07f22fbc2248be70796106c586405b97660b345e786b717ae409c11882090f5a39ac02d828117a5409e10582af05022f4c11a8bf90d7e2faa35bcbcf006a2ecc16683350f8e396410482110462178c2f48beb17de1adc157500f8ab615647194bb39766403c5fc4bb385522eca812c2e30f61408e202871f1fcd30ce61c8731186540862e8822d004d407e30a822ea03b0c6c5644095866a0254108465f8bce197a80dc061045d406631e8258a02f2f4c5e7823316f9198e2ad85590cc5405635a8bf8a02716442cb8323864607aa808c69b0eb52b262cb8ac915ab0da41b3836315a92b262ca859715922cec1b08adc959316542cb835f06ca2b82562c5950b2e2b142ca859706c20d8c564500f8b22165c15381ec8c170164305500d8b22165c08f81eca017026c12c500987a2189a605c0f101852ece2ca85910eb52eb65d9828f05122eb25d9cbb315f30a2c605405b80b6182a562cac506d22be2803c05b044d182e3058226a00b1a6c7f150038cca176a800c31b07093d8e28d8f629fff16442cb81ec9ffb16442cb8ffb864e07aa7fcc5910b2e07aa104c03504113fde29985b29feb00bc7044ff38a6607945804ff1877211c422a4fef81da1efa7b6c03f020a3db27f1c6450cd5062e02f818b1fc53fb61f885f3008a0eca2f8c5f10bee1c6a7f5c52108e216727f4c5210b453f9e23b86811fca1cdc27684f50b3a3cb42294fe590e221cc406879b08a613ac2ce4d4d8d022e3c3768f1e824301142f983f10761045608a81210885350663e8d4d046635027f1c041011d3f860cc815a8213042408e845e9b8f0ccc6e349bb937629227efc78910613f7605781029fb7124c2d74fd98b02149c2d94fd788ae3f5629d859c9fa715bc241859c9edb02740614f25809a014427142fd9eda167a0fcc1f503f20bf26ebcdd7104d38ae34b8e2a8f471e8c057857d1e493f462a284529f9b1e7c7e687b09f9f1ec43cf81331f9b013c0ab4fcb8aa615541a34f5f86de3d7c7094fc9897e081c25e41779c3e05dc0ee88370aca0f1422f41778a2a05dc22f840d881a009a7e3c46308c214542b281dc840f14a41034fc5808e012c27144038dae076c0ec8177080539ee73c874e81b3036406d80268e9b1d2c73d874c9c1f122c7074fc38a46167a7e0c56308813d860d981d89dbb3d8476e4fbf8dda389236bc1af02e6075a19cc6d706713ef637682fa9f77059c7c14fb9807e030a7dbc40508ad3ed6057839519993ece12f83409f63158c3a64eed8d021cf2770c1771dd92e3e23f840507722e3a403c47f080a3b844034faf827e147c0d387649f5b059c0b28a229f5703740ed4fa98a5e12cc2da43378af2059c19b4fa7834e3aea3b2c1690eca3b727d2ce590eed3e8e097817c9f4305943b28eba9f3f013c4224e0f80ea383a7cec53d0b3d0fce1f983e30a313e6e30986110a310a8622f82a108b9375e402842295e3375c1698af09baf375c6d64f998dda3e2e7c5859c9f2f059c0c24f95872a135a6ebc2cf1bad3e4e12f834884cb09942ed4f918a5e16ca433c86710dd3e3e24785a09f1b04f40c24ce7815e0e546734f8b90d620920b0c0730301056e0b0801102b53e260768e34992b32543d24f878a6a18cc1fc4f85857e0adc3754f83827a1622060c04901813e0603981009eff20a43cb886c9efb03b42324f7b827e38e27bcc07904153dde0b28f75827e16227b9c6bd0b5d)) (q (ReplayFast.packedGroup 6 0x168c29f853b09d607147878f86a0c313bc83050bb8a7e1682830c0cf20c2115a85cc6f1214d42de37890b58d2e429a794c0cf08f242b42d0835d104a1d4472881890cee3ca2859c48f21473c1485150b188f23b92279c1c5038e152427950af89163fa2856c4790b423b9441250ab8c5a3f561df83f88d2b1a54232483d88f2033c2908823077220947ea8189107942a633b90a786f23d227cec68d0df521ae43587e292d73944302873b0e7a15244b547d386d21f8c3f487d30c0a1e6c7ce84f2a14b01dc3118cc0a14720942d046518ca21682850c5f70dd5427e34b908a85670acc84a45c18b821b6284ec73d09ea2e922cdc3cf0b35425e3c987971ca220a484b509b9c6a0a4c83e5099880e36f214fc79b053e425e7e1853f1d750bf6291816506de1bb417e86630a7e388284ac52b0f713b960c48e51019e071c0e284f71dc9424e0b281c6a123148c821508f881602a27b5c4cb1ed5423624785a2a027404c412508b81c2125c230c40708c1422626784cd05953a2e2c98e8a89c70ea42715087880e3002768c48b00ea3b42842c7311bed36360728d8ca0ff144c0364f29a0fe3ca23f8c7f110713ca623c8f28a107033c8404eff880e124483e84470cee3bfa840cf2920ff13dc22c507d880e12447a3507b86f21d3283cc07502013f563d38e51101a20947ea8454995f176c7208caea0ef14fc2ce4fd783823ca429f8189104a3b6a6d9c7a71ca220344128fd6996332c46cc82331b653c7e3408f1f1cad099e741826689b304fc26c476b8a8213ea274c7b109d214a43b550758bf22112839c04d02bd41c6545834b14d541be3f4879b1fd141b624485a29f2715547c9506b87723fa441281891e553d2e7a587e8829732146a482331aa104e60a58138946f0ac451b4add86ca0da4540415182d20d940e340538a6e0544029440f840207f418a42b7852640720bdc36915b9036e15b840e80ff01fc0bd80daa0d308040ff8340a0cf154c3a543d5877211a41ea50658bf217dc3cf5063808e0562830c80f0f56070282fc5530ce541767348448a0b712a41ce844296eb15c45ba505980ba009a82bc16502d2282209cc1b502713cf679e8442a0ab10cc7a1505386ca05a474045c18b822152133c267004d41461a78a88a09f0de476a50418e564102826c5e304213f161a78a8a9e4b0de47d945ef8bde0842207c3711f65028e051840e80a70e9442f8fc51e4a014a79fc4691e7d0346363901c80170344005504b873a14a4731807f07f5412634b8b2ea08f124c2d850458a6616c21d3c3a716fd09a620482690ca9410e2b8859ea0831a3480e503f8d2e407281ec357069e297a81dc35306aa0d2c546503985623e4a81bca6d069a2ca281ac34b06a62a327e8c36906e2359a76ac25f1f950dd637e83751fa11bfe37f8ed4a05b033c202902ca0671be428c50318dfa0dd47a443ad8bf20eb2816c1c71e1e40b2329c653081d40be33b8f48a05b11bc22a481b8902101440d502b8cb626fa106c527041940a629783bd09320fea731c38f1cc5409e3c081008eaf1d5c09450218fca0e1a80ec6fd06fe1d427b4c6fd06fe3da280bc55d08c94056102822e9f2b170c7ca46b388ca1acc22f50138c0a1cf2798c0511e61400603a8c849fff32340804ffd85da3fee02682208fb31f641b782fa9ff319242fc85690e5e19aa771c3e91dc53f6e09982e3058d19262fc86490cd53f4634b8f489f2b17343354f8d8e3a0d1a7c3c0cf08a93d5e02e80889e4f09e433840c584de0312790c5c70ba619aa390c4871ae5163e2c787209dd33f9439e440d81c210322dec36f0b7938be0708e2e818b02840624e738bfe08826dec3c508c9368e251868f1de11d961dc87649b1b03ac0134ccd8aca117a65ec0730205300624d8c00987b0ffc79383fc95c3118423283bd09812b761b2836116752b5656a8add15c110fe2978499087d1d9620280cf03823c3c22a45bd82ce06143b287930a9218142de4c39835a0d847404c3386960d3c5814c2f871e132c28c4c0f851a0a243a840db81b608ac6074139857204e2614c4fd0a16068a09cc16b0271303e1e0806c95bb0d8456e48db91b6237c0134c05919623240134c018d1e3d1a390c1ad0e4123ee0728e3691f323e447d802697f70ddc7b04bf18a5e12642d84bef86c60d7c5404beb82f20df40ed4bd7894216c4280850508be15940ea4bd38aea3e5256ec35f06c62b725e2c57305f92ede0b38f8c976707f48104bb186ea3d5a5c8c59517210c8e38f85be848309041914bad8b063f6a5d5c1791e4115de28f85768d0b149c34246f785761bda5d2c6811fa21cea178c71f06d20bc2206c46308c20f14206459b8b361224415884d0d552e6e23883b908a5018e03183e1078d2e562028ff09723132c1c78539170b1bc428c4b81924a247432d892096ff149c2c0879e96fb0e441c784a101c2117a5bbc38d0722160c256844090132ddc40482370472363257cc4a915f1087e124821e96ef32f46de82331b452c2e39c896b89f2070a4aec0af199911f64b5846b08fa25724b5c96b08e2256a57cc38d071e021429b83fa95970e341c78f86959314ac2714ac58a72132c1c788218dea05c428c4807828204f446f478b92e625a41ca897a8df71d4c79b439b877215f42928395027e135c1cd88110312201a35bc4871dd1) (ReplayFast.packedGroup 6 0x3ada71ece8d16263ea40638e3d137d450e1ab87218d363a34338855114b2293c32d8d810b4a1c844ce91419ae611b47538a50a27b44f473a8a56a19b0da4866513f86ae27f289ece7521a70d5c58e50c98cb6432277dc1e321a13a8e4fe8b1d16322c441cd8b14828305047544c5f8a4a317a405c3b91d4511d60678475077205944058d949c47388c6ca483f907e3bea864c0f1219112ae427820d16fe17cc0278ee307d212ac31b4e0b8d9a382a703c09d1c0d00c601890d2a2770074012817d185d3d6e37890e91eb61d2a89cd133055a26fa89bc04f075d44d60f290d0a04f01cc81350cd834e147c8664bb78a462eda899c5232263059c582419b8336063428c4ecb890a3b2a897c34d14b12bfe1aa8c3315fd3e860d38fa09d673f64759884e9fff01d47ff8d94a25b2c0c1a98a588cbb1b8432e512b90823e5a894cd951621449e1f48d8aa24b1464891c30f20293a6e01d8e9a84370134176821aa243017c0c980888897134c6b5421f8086087a16bc3c9011504ae269803b02561b2416b844a87b30f646ca511f9e7220da88ec36912d5446e6b98d710d3a35d222bc7ab10ea1e9c40680cf0d02115a88cc52f09323dc47a351178cee1cf288ac36912d63a62889c4ed030d3c5e5d585671e2d3ebe06e8bea89c707c40f6816d1e05102e1b28fae8567165c264872b0b0a15a4205852b0de21ef427182b30c2e44467708518a0df41bc1c344d7827e135a842c3691d55404e80984de9cab1d543788f128263160429386e916fe04c472a4fb1a10a37ea26cc57909b13a9675281808f3b1494374910f0f3e04ec1c9879c9e473ec4791510f8dd2425261ec63518793a2e0458004837b15e409f81bc8f3b1e740c043a78b0213241d389a91d16391c30b8e40a21b1bc43aa8f14a20b058c882510b9d1e1ec2884c1a705e1441e0b6910586ee3c0a82dc6e909c92d2e12f902c81ff03fc2d04a7d96960d5c53e504b81ba2fea810c797204139b63c387e8840f06b45ba41318be61c6a05bc0bb0aca1554254820720b6014c0988e6d016e412c74740bb8aca155425483a10176110a881c53508010bce2ff82f2a0cf1bc483390cea1a71784869502d83661cac1bd83469b17094c31b4cb1a05a362c11b8cb0a05b080c11c8cb09d470da40b2902c88ab10147518454a20314c42da50ff870603b43a885630ace119428a81dc829b04fc03c814ca1fb0d9c1c387e30c0a0c8c87dcacd14b243e60d390529f4b3e940594e619cc202ca051c0a30ad10fb63088f9b07da14ac1d94f4f807a3d3c1cb46ef8bb6390437182bb0ddd1fc63f88628a1ef06840c88518a1eb1a0423d871f0d6e2124879c1890c0a395c27a8736a08f160c82350f189061682701c1b30e561bc470150ef8de243b63aa83d2939f3bdc2ed49a9892611823e9c9cf06ae26a236ec7e30fa61b743028f0789da3c1a875c37706890896112836c9cef39dc3a84e7d817202fc01347a182f2075e0eb87a103b9096e73e825aa1d31bc43a7411b899613342ae855f0235402e31e900a97bf14141868d2697bb2f7c5ee85189aab0cbc1998d54a1cf0264872c63d04b9364e33382e69a4f00a411780690a31348e00b800f0119347e68f82d905b60b3c6934d1f9a3e0b4416e8d929a3f347c1698d22a1c70d341ab8b08a1c317b416f8039041d3c7e2f1820e9bbf377c6b285ad1bcd3bf61c1869701da3f1a733c4b31cc714bc2d74d958a4a399a0d7c1af03a9204e07681f117d505364098bd281bf128406f4053810a14dc2c2839d040e12a402983fb029a398c05b8efc8fb31bb43ec4d299a5234941688d949a530b641678d289c170bac705477988da3c7a161c2c30ef204d40d150df8d0241e27efc56d0ade15cc54f4dd7880a11ac32d8dd70b4103fe7ef80fea1bb010c7fdc5f50441189e26784c902bd0bce1798ffa8bbf177c30483d10d46189a86dc251033a0222277c4791f0d0f6627784f707b143660d9872b1c05139629684e4a1af2f945f38568a17713e443550798312181422b434386d21c7c39d83431d75418656486ea9e8b0bbc7394efb840a3bea17fc6ed05fd218624888609dff38d40668efe9e1315bc24285a088a7212442881890f3616842d1853b09d6114a756c58b0ade3d12751cead1d4539b60988156810f18d4043843e97af122c83c445788b2115c27a8f0881bf037c5eb81e30aa2155422f851503a9116e23c9083104a42ec83041c5838e071427b84f90a8e152422d8e6d0e7d41de23c90b11b66209483b50d5819e069c0e087a70f0a3a8a3a4c72b0e91434e1e78396a1a312dc77a50cf8a621d542d950cd827e3e82865c5730b3d43260638cdaa18f06b41b081c489e70da427950c581d64262861c6310c5a0322279c6051ca213ca83bc1c7038a13bc83b5083831239448414db38f4e36cc840c80d09d61162830c5a10b4614ec8304f878ae21682772c0cf1ca20624772835d0e9e19dc8404f3586d2399623c8be39dca20947c348598dca14ac42c4ad59cca2f8a0bdc17b15a92f5e0f18bd68df31be479a4649885219225e9c51d17a53a863158ea085e315c41784c8b8b1a322a40fc51f103d0cf6234833c873711b41cd4f239e461d3a860c4090ca942fe36686ea9bbb0da4340896a9bb7377c6ee869d1bb53bfe07f80ab1dfd42f61b28369168d3e1e0678479215a)))) (q (q (ReplayFast.packedGroup 6 0x37e26adcd551ab52c561c6813b027e2c544bd4ea388e211dc4b484b5130d3936238847711a212d44734e4592ee12d44af4cd9834a2dd22bfccd911c615fc4bf4cd98ae2336271ec2910e950e6e478897b130e0e6c4b44e198eaa1d644c34d199fd61684455846708ee2b2c4594cdb88d63ab44128f8699b315cc4774cd382da2e421eac015004a008c00e8c0511b621f446988d102ce147c6ca8075072a1e643fe83d499a312c45654c67911a224462dc5310eb2319a25ac4b515952f4e3408d1897130c6c463475f8de21d7a58fc34f163d1d7e3a9875e963f0d344774685871a0054012868516fe2c6e3748156960f1bd458349758a561bd461748d791ae25d258bc731083d2c562958b1691af0d5c46b4b098b2e06cc7b54b078b2214c46174b03849e4372566c6f50b2e05e461747a3834e1e8c7a64a598abe156428c49fd8b0616ba4dfc5310eaa1c6a407c51d1dbe2f4a3bccf450e351da61938a468e43078c82546ff82ce19f603a85250b8340840c345bb86ce2c4474c44558dfe16ea1b5c31b148d0ace26c84d70bd617020e2c1c505650a5e2b28440838b29645c489fd052e2b34755835d02ca137c4128e51038a2c1c84283b516062c7c58486770d2e2c543b4845b137d0a5e8978b09038a2c1c5c489fd1d261c820e2c1c516360a5c5668b8913fa0bf458f836b16120d9433e436b852e2b345c489fd06d6115214bc2970567071458d4297971227f43bc8b8913fa0a5c52c880f03c62c6c1a68b0918b62c7c33e8a59171227f414b880f03c62c6c1a68b0918b62c7c1bd82b298b72e244fe8c3389be2c7641887eb16330d9c1c3480f94b2203c14b4b178dd2139a14bcb8913fa071458d89bf14b2137c414879722660a5a589c37b02da06cc70181dc96070d841b48b0920622c7a4dec153221d24960b681df0fa1203e825834d16111c0e0e28b1b101e1bc43a98703124a137c52c492590521e5c40787530de2071458d8923160e2494105832508aa30cc5668f15161124960e291391635248e3a98f68901f2c7c0e28b1b0e422c1c1b38a590c96137a3bcc16712491c8658f81c5163605fc52c9085069a2b3470c8b088b6b0d9c0f2cf051d3107160e28a590b6a26fc0f289228b6b29640e280f1162e079c1a98327160513e623d8720838b13e40e289be89f3296400f90d1163a14c45808b1308fe0f242da8755163e26f427c8b150942085458c83951ad244dc7a18d170376335a27cc3b90d022e3c6a68779101e203458384f90f5621c47a6873b159a1c942db8b088b6b14c45808b1321a2007c1e48fd90b6a12847518b89864e44b20e2ca5901e2071258bc1c503c2248e49189fc838b14c458b87550eb22c7c4de81c51d3126f64de836316112c5e4df85b30b063914589492392460c6c5c48b170f2e1f941a68b09137a0e1a5c4d0fb160d2c5e58b81811712078c4df807304160d4c1928b0297132c5c00f85251f2e2c1c2db90e2962f04ec09e813f16062c64237c6e90419071658e89bf0c0a2c4458a846f159a07142d68b1714b111be810846e838b03b45fd8beb038911be4df8f05160e0c844fe816508de44a258bd0e306ee0e1c3f1860516222c547f780ed160e3f1c3769116962318140c4868108f642724dec35d1caa2c7c52c8367160e0c6c491c35316051da6159904b159a1da4581836506362c1a3b4c16512450ace1598768924b2c0c491cf8314b11da62cc817f03d50ace2cc817f124a248c0d98e2714b2075c58384df0a0a058c28b8367104a3e0c7ba8589163e06245818b190276429c37482b30cee1a5c37b84e716262c543638f3f07462c4233ec6f121da2c6c29190a70d1a2c7434b8b1508ee171632585a288df39444b581c70cee03340678e31162911567558a58838b2c241b68b06803f171400f8455038a11bc0df8357064243f458341c588de3a345278e7514ae07143b484b30aa22964338865b228107164ce8e8d149e0da452b8487038a294424c8bf10cf335842a882911e8d11be33e86790f8a438a22ac5c5003e11544de846f0cfb19f44e0c45714b111be1ab8acd1d7a438a22ace8d08aa293c1ab8b1288ab3a3473a867108aa11bc7d48755137b296c1ab8b1e88df27044de902b0eaa360222acb171cea1544746845509320ef422f82931e8d1156338846f08aa29448648b1488df434c52b445588de1a6c22a867114b629643aa8ecc962f14cc7c88bf10ed216c4233875514b6270458b8455819e435427b84548e430da40e2467d8f8a287a33ccacd0cb30d5c50f4457869e292a0e2c68108ae033c0e24631836632dc1bd851721b2076200fc01f0b8b2c441ab8a4c84b719f433c825a821303b45fd401f803e44fc4ec404782ca033c1b48457038d007e89e8e8d003e3e445f88e4d02120d5c0234109949e29444ce8a5921ea031e3aa8a5a808f031c34d8671162629644df80af19b60abc32c823119a2094c11f825119b2334c62d811117123fd200fd13d1d1a1c848a18e3d0b4a3adc2c08b19027e2c4c2a885c502122c542368d17008e007c0ac4109877a04222e2c721228638f43aa8e8d0b4a3adc58985810ad615442a7852f0b8a11b47538b148b8b2c6409f851f16261a6c3388d7319ae345c20d84d71ad2205c7cf804f0ede170c2e2863102b23e5c88d812f160e1a6437a8ec29d6f2c4c06389bf090e) (q (ReplayFast.packedGroup 6 0x44c01181df01de235c0de8ba9158a07a4227836f1e6a251a22cc36917c5113e2cc86f10e5615fc794436f83d2235c23c836517c507a656481df837a044c46b87c50a72334c56684790b3215fc2d08825031218140ef898b128a0d9c2df8b110a8a2614494896706ee3fc406684e283bf334c0ef835711e1077e29c8acd08f200540128023003a077c1ab8c0483bf1c7c2cc857f0b4220b4412418591ae11e40898599030a1e7c45781df03e206f445b8f63104a18142db88a503d20c8c45c41e98366247c45041df91ae11e43cf88af1ec620947288015004a056444e81130b32008c00e80ef113e07a406781a719de3d4c0a1816911460c6c4524185830a044c0de81df0b320dbc0f885b686df148c46b84790b3215fc2ce88290f2e0054012879f02b2044c00e808b037a077c1b7869b097e113c0b384af08b2365446844af993e257a22cc8290f2e1c0a227c015004a008c00e893b180a24fc03a813f18d90dbe00a802502b20074045859900460dbc49d8c05127e01d409f81f118d50dbe29184790b3215fc2ce88290f2e20942c58015004a008c00e816706de236c46888e709860ee47d588190dda23c21b7c1670a463e5c09f8d9512bd06162cc8185022607c20c2c1df0a6a2b340de852311ae11e42cc838d002a00941c78023003a15fc3cf859d10521e5c0c2844f180a059c899836f117d113e29a8523071a0e3c09f893f02ce44cc48a836f8c6a0ffc0378186830b1f440b1818483bf06f4089859911ae00540128023003a03bc2bf879f03d205640ef853512520dbc45e8903027e23dc5dd86f1121a15dc89d436f8a4611e42cc857f0b3a2094728838d002a0094011801d019e36cc0b290b11ea633d4677867706ba069c46d88e709a61a0467d8cfd11e21c047a441df8a4611e42ce88251ca2005401281590b3207a400e808b03be05947a9883d034e23420efc8ff117a240c03a84ae837b044c58f88d7111211e447c81bd12920dbc414879703be22a4291844f11fa033c0b28815119d113e2918535071a0e3c566893902ce44cc488863507fe01bc0c1813b089e253409f88ce83bf2c7c0ef88ce86df3e1c4ab41bd8b322c7c4a788d711120f2425f897b115206f441290ae837b0ee423c8189037a11647f886810a76256449b836e837b18140c48539019e23f46698acd12b206f449c497b8792222423c8015003a05fc03a8e8a91f3044c58f8929129223e44674937926e2094067883d09e6058c5c88958926f13bc4ab4929894e2b2a47cc8890b320054012801d0792077c454879f011607c403a8159129a12be09f8c6a83bf0c9c0ef436f99a623f2089c11305ab2c7c14ec8cf06ae255a0efc353125106f61b38ba48227077c19081130b3207ac16a879f0b320dbc2bf88d7037a119c25785a1104a0a744788ddd11cd0a7614e8ddd11663ddc4bb429d91723ddc4bd41bd85aa0dbc0ef88d7002a00943cf81590b3215fc0de8e4d113a345c4038b88837b24dc4138829053a1e5c47c81bd210a25ea47cc8b9221222da0dec51b034e05940de813f102a060c05580cd00de049a1b7c11305aa077c46b8015004a22f41b78321113e1e7c4818159027e23dc25a84af11fe11c468b48f7921e235c2ea85d10d322f4c48248df8c463aba1b7c11303be22f42cc81eb158a00cc1a988f683bf0b542cc88d7002a0094011801d0afe237c47c8e4d11e230141b786ed11de1c7c7c5852103bd23e646f85990afe0b5446b88f9131625145e28f0505fa14844128d1915f2259a47cc8df0b3215fc16a88d72212069c75189470b4220947288e1691bf0b540898015004a008c00e890f11f21bb41b388df15f223fc2908e2512190b5608982d5159322f41ab890c91bf22f444f879f02ce3dd44814577917a0d6447a80db11ed0b562ca88d705aa2b143cf88df06ae15da46fc8ef116e3ddc4bc479f871a0054012852b0b0a1e7c58d844e8aef16642bf838d002a00944778e4d113a168441388c31c76036c46381570aee237c227c58515910b5616a87530b3215fc46b8015004a008c00e844f0b4220947288c57180a385c0d2891f1185315e2cc857f11ae0b543a9844f0b4220947288e1b1f51247e1bc872b0b2a0e442658ed50ad1113e23b8e4d08e229f40d3896306ca113c57c88b2903b386c23b8650889f3aac5ba88ee8227044c82541df91a2148c57c889c8227235c0ef81130e562c242c28e270b3215fc227904f1185113e49b88290f2e113c82788a08e0704fc7cb444f8a46113c7cb904f1235113e09f904f123d044e38188d70baa174434c85990eb6077c58a844f130a22dc47784770d02137c6fc88250952044c0c4860512ce1efc5cd89450a8a16fa227cb150b321d6c0ef857f002a0094011801d0e3e0d5c726889d11ce168429186811fce20946fc8c5720f2113c089881d0f7e301258ac8f106ae262a381c38d1b26077c46183570e0622da49bc4df1a3104f609e8b15126d3eae37887531e293ea61ab89449f3f0e341c884ad0b06110a6d9c165019e11e46d98fd69f231cac584837b1da934ce2d68d329ed702f43364f69925a1a0449b4f43849a3ff2766c1df02da3b3276fcfd31e5a3cfa766c3831f553af61c6884f1bd60e5446f4eb78706359a756c0770009364e25780bd1b25244e03a807312253a9e46b85d50ba21a6c3408699097a) (ReplayFast.packedGroup 6 0x30c49e8fb512750f4e2988acd07761a140b383d312ee394c3c98605064626121e9c1670dda1a142c580150046007462d8cd10186022c1e9896d0fea257a1e9c1670dda162c261851f1ca61e4c302881906460ee44b343bb8d0a221c3e9887910fa2244633816719a2207c44541df837a07843428531159a035458f88d70baa174434d81df0d322c5434083bb110e1f4c43c887d06ce1bb40b38f010e790eee340801503c200940ac847b05aa0eec45488a506ce0ddc6ef43bb8b76232c09f893e85ab34cc69c41dfa21a0a720dec0d5037a2c540e0c7550706419a0decb1f053a1cd40898531159a235c2ea85d10f8a06f434d8699038216ec4a241c1802a007487a81c11d1a022c340847b071a35b464081df114a22ac1b383cf16223ac20efc0750b7624ea0e0c5bb127906f60e08985128a22dc3ac8c5b19a239240b38fd912e2259c0de881f12f107060e08e49071107061ab81bd8b061604473889d030b33441ea4113837a226206acb1f01aa412c14e40d58016078c069c8e306ae25fa005c8d70226077c00580d30ade11ac0c282d501aa12d47d589690a42249471388b9128e23c476d813d2255035606982d50366235c235856f080a06fc078859903821bc43de872b123e19dc5848b8120d6114c2c385a109a220944138189100a3edc795841f08460eec04b803701aa1dfc72f83990bc21a944c2838986ae239a0e0c2d5124a389c45c894711e2059c09e8588830b235c08981df0016034c58f81c1030a1a04156894e830b11ac2b784051fca061439e836712722b3429a906b1291070608981df0016034c46b846b0ade10141c481c10dda3ba4376838908d615bc34083d30712113c29083b908d615bc2c5859d1f162094414854103122e5427d80cd2209113e49288b3096a22aa1e9c5230c9616720e0c3891c4e249445288cb0382061480943899c4e0d9c23581c10d6e1c7c4a241c18d020ab453e418588d615bc27684f50b3a3cb472b40d381a6235c23b847d096a25ba069cb1f1296034c4b98f911239034e58f894b11ae034c4b784b512b614841dc858b1fd220a42cc89251c4e22b449e81670afe1bb41b3876b1f31034e58f894b11ae1a044928e27115a24f446986ed06ce404a005c1df0226113c0c2800b11ae25bc23b8b1f129625c47c388251ca224744698e1b127a036c1ac892a8017044c0ef844f030a2c7c46b845907a61cdc4ab865b08d615bc20285a11bae209c402841f006e12e433b867b0cfe002c0d388ce801711ac202856f0b42209c402841f085a209472888770b2a0e2470b8939158a4074454871d02ca336c39981c1098a131c2f580d300151cde08981df089e0f4c22c86f111ae429c33b84ef0973196c23584b889df0a9c0e243d388b2235c58f894f130a11ac3788595214e0f4c33b906b12c614d4277913b11ce0d6449080db125913be29a838d071e021438a83fe88b3061422c89870ade0da436e838688b3235c0c2846b0ade16844128ddd054e249a0c2cb1f11fa240446b8459030a42e44874185830a241222cc4590baa174448288d7120219dc34c85950de21e7c235838d071e41ac22988ff0d4a14d430f913b010a0ffa22cc90511ae24042358b1f11fa116433b879f0973114c3534459a062243c0c2c1851219113e15681de83d30c7c48841df82262c7c46b81df03d212e43e8844f0cee116422d88fc88b319dc46b847908b21bc43a98f1306ba41dc480890d1f6e3cb427744598cee235c23c845b12022434487871f0d6d113e22c844f11fa243c37887530e91113e7328365089e24e44918958889f3afc227445988f2116439b47d1819e1cde15488f48d6f15bc2028fe521e61cdc41284ed0b39138e4268f5c8973166425e801d004603bc46b81df08f22c7c2ea85c90cd6138c25c86f10e561adc68587d1120a25bc2b78f288fa311e43cf8be308b60d74817479f9202196c48646b788f2033c4808905121a429c33b84530d6d12e62e485d50cd6166425e801d004603bc46b847909721f443ad8ed31a1e033c48244e38b921754335894b12ae23f44a780cf0cb6342a257c37706df138c5fd41e98226077c3cf84af03d2235c23c898b12e215bc2d08825106206243f5836f163225123e8c98b0eb63a9c4c2479f895e07a446b81df08f216641c6838f0de23eac66987bd097a26144b888b70cee148c76f84530d52259c30f853507f112be58f895703d317242ea81e90cd6166425e88d703be11e42578d730e6235e42bbc70f1aed12be257859903e112e64b7875b1d4e25ca257c5c90baa07a43358599097a15c42cb88d703be11e41c680150046334c562875b1bd637dc2d080c3104a33b4302841b095d07a646b8b1f03be07a42b884790b4220940c4836f0c0a12e229dc53507fd12e67d5844f06460aa448d44af92e60c8c49e444f8552249a1b7c59711ae077c23c8599002a007456687bf158a14d406684b901160c7c0028913115a2e5445541e986ae233a0efc88d03be224458f888903d221fc44c887d22123afc44d41e9963e222446b8fab113611ac2b785a1104a181444c832306aa221c18d888483bf235c446846b0b3217542e4869b097a2264335865b030a226c6b981ed19a607c20c2c56f2045044e08981851132044c0dec35710f906160898599030a077c0f688d7037a033c0f441bd803a))) (q (q (ReplayFast.packedGroup 6 0x39ac1054059970600bc11c82ab0f6a1dcc02c8c190f5a39ac018820300f60f2c08fc38504fd01ee03d805704162eba02cc3d100f6015c02c8baf05163022086cb83005e00c4107810d0462094c11f82ab183630243da87b700b21dcc3f0811f18320f442ef84d7183a09ec5ce411f823e308a1c2c4c907920f3c60b84310759083e017869b0ed630742f4820f183608e415587b70fc2308c35a86c3183e30643039008841f153c27e86bf0d8216ba086c1111846047c5c1802f021a083c155ce090bda178c61087111835083e60c855d0a0e1eb43da8e6b0ee6082c5d7845f00ae03dc4db89b908e601ea105c2930516307c3058c08823f16b45ea4111854e00c66118111006204365c18239070900c608882310062308c2a784fd023e0abc35d86bf0d86306c2d88235033a083c60480450219047e2a784fd023e048c2d84111822200bc1058b828223308c39b871518360aac20a82af04a208fc5c18c0902221eec3d782db1e3d105661186bb0f3d0f2e26486b6870b1c5460d420b84a2082a086c4cb099e07f403080270ac215741208089021a02a2018c73700621a92107cc17183a306c2ae85070a9e13f460c83f908820f2c20a8b0c8063308c38a8c1b0f161cdc2f683850d761d6c338877f0822083c60b803118320f2c3f8839680631e2c39b85ed00623a143da883b21c218a45df83c9079e18945c140319cde00c41cb8bbf17060f24312c25102460664048420f98461aec3bf8671070a1e2c39b85ed0bf210c43368c190c8a307c350862510721ebc16d820e8f3f1cdc352c6a518391e2e304860718120a3460f477f8abe142411a8c0f18111db609285ae8ed7153c27e86bb1ee51cde39b8c208e9307141a7835714951cde3878c228df306745ea46dd8e2a308a1c2c4c9007a00d460b838517391ade1e483cf07a2305c82a8c188cf71574264854f0cf51a9639881c48cff03cc1478bae8cf73cf41d7458b8b162f52329c03f0996133c04e90588b171324267819502b1162620d8c3e8b0f1e4c0c044198832310a26ac51d09a91506279882489f72cc41ca8b2a89eb1db433044d98c86182c3e7825889af00ac07c807a898f0da436e44c58a2e2f7a25cc72b20f512d61bd90d888fb1494768412b8bd604aa236c56f1d9511a628f84d688b3047c86d44538de226fa227c75520cd108e28f84d8880b17ac74d43d596fa002a053c0a70ca50f4e2c28858879b002c75043bb82d21f621cdc52120d90e2682983870a7e1fa43cd8f8e83d31cb437c41df8c7a02643f78e850fee104c421877b04ba19841a880b2838f37f46d58239198506f66c0869d1af906166b9841b1ad104f61e483c68253360c6bc869f1b01045634b90fe81ab1a5c0b6838301da43fc0ee85131dd5033e6fa8df70d3a37e2047c29b2059002e06a8ac900162c7c46b8185022a023c4ac80cf1246253a067c7550b222b144548b0702c61bd4298838d002a009406788890d0a233c0ac894d027e32547a6835d0e96154c2d78e671a5a12b44a483951295033e37a80cf08f63b943c0810100e607a2047c115001616440c28ac501aa235c2ea80230b920074047869b037a04a4077889b019e11ec4c5813d12e619ac32d8d0b1a2216b467c413d913622e400a801d027a12944b4808b00ea318c2d68c68827b079c67b41298d3617542e4812912e62ddc7b58f9e825322e4236812909661a1434d839a8253104445c869b002a175401285c9131619ac478868502b2196c09e8d30811f1644562838d002a007470c81291172261c62d8cd1063e25cc4b48919011e11a403c8475113612dc427878b19550456005818511ae04540e389850b222b143ac8cd1063e0e2425b81df109e23bc45b8967122e05344bc438999a2316c44c88b712e2202c4b341c7822a002c0c28591158a2c7c46b8015003a071c454894f18b6334418f894b12922444047880b08d201e444484b70009071e08a800b030a071c1b483710b222b141c68015004a00741c4875919a20c7c25b8dd9011e213c6f08ca902b20f3469588d11c8a04fc45541c78e3e04541b4873500160614583816301aa235c011801d01de0eec06781c70f5621d439d835506e2341c3ac892101b63da21ddc3690b222b1400a801d112221e43ac8cd1063e022c445888100f20dc46544115830a2c7c46b84f9022a222444c8355110a036c441411591ae0da40058185160e058c58f811506d23d3446788ef06aa230c06d88c6822b1a04298838d07220e3c3d387ab101a21d4776873b09ea1c7c5d2846708da11cc4b889671602160c08a83fa830b061414ec94506ae232a0ded0ef0015061658f829d001643bc00588d7030a0d5c0de898b1c361eac43a83650dda3bb44c241bd9c361e9c40681bd113244d434288b7081625e20efcc5b12e106f66688c5b12e2206c4b3418591de23c419188750fd60d941c3400b8016034a06ac00b01a6035458f88d7002a00942988acd037a0784342815903be0eec0c283d307aa253c886898687ab14c456688d7002a008c62d8cd101860f543af838d12e61e2c09e895c87a722e44548fab116506162988acd03c20eec342838d002a008c0c2889d116622bc3ac8c5b19a2030c4568ce7115506163428531159a0f4c4738c5b03090f4e2988acd07760054012868502b20e3401183d314fa24fc62d8cd1027e) (ReplayFast.packedGroup 6 0x20161a68a0489ef201427b880d06ae43bc575480d900a13dc406835721de285a406c40b06ae07141a990ef1666036c5a44805901a0d34402480d901a20b61ab881b869a2832406c40b0feb0d34394c35306ae1cdc18d8b3889ef1bc427b87f48df30d4c39444f789a2104428d86f910521e5c4128189101a206c41390a91e5613dc729482786ae27da40dc4d10822146c37c88251ca2386c7bb8357038a282406d881586a6280a406d0a70d2e20341ab8ae6901b1344208851b0df220947288e1b1eee284c4fd8a0710170d6406d89fe8feb0d343fa880586ae2b7a3facf7706ae28323f9ce1b0e0627d23f8c3670dfd1f8612f8f8c85bf0d5c5b440bb86f60dba03fc17905be037403f80bb106d1ed61a687b48fbf120400247bd81da2faa31dc5530ac6110a2b5c3270709051e1a6876b028e1ef4543856b064229e22b5c56b145a06cc0b6892506ee07743e980cd01da2aa423c863b15661f647018ab68fb311e4376836716223bb4340882510e24204846463b9d7e2adc55a83230c763e1a2b5c3650fb21f4c3ef8ab3091e2f8c554856b1e0a42dc55b456b891e1e044128849215e3e3c549856b1dfd1f7e1b28ebf156e3c147328825155242bc2038c0115251f661538a528fa3181488b468d8d1a0c9c3e7c3850df51ef60a387bb864e1e2a3dbcb4722122d123d9c4650015051e0a387b3150e2ad41aa8a6701b6294a3dac35716a91ece0a387af86361e2a3d3c35716d91e2e1a9878a8eff0d5c57441478efe1e3c0a38b5506ae2a1a3cfc6f10ea1051e0a3879194f21d761ab8b44828f148c0a3875d156a410c412860506462adc5a58a528ebb0d5c26f8825028e06cc1bb875d16da1cac71981c48ebb18143ea81670dda16fc1b382fb0e3a1f7a0a3c1670a460b343c888d911ba2ad4516904306ca425c4128ea9030e2dd4728802d035206ac0a8814700ae1d723c8c4df104a39441ab8e1b15d11e3e4f2835714291dfe3bf8a6706aa2ad23bfc77f0f1e2d141ac8b228f1f137c4148797176e1e2e1ab8b308eff27941a98a008efb20041c3853d1e951dce18d866c8ed71dac54f4625996e145c78a40858c660214312476b86ae2d8203cc52500f2237a3b2c53303c205b40d14761912a0d5c43d47498e9223341ab89528e930d3c1a688ea8e6f40f481b472994060d5c4ed46f99fbe167a36ec555069104d609a817c8aeb0e3c1c8845d0015128e1c783910016128c78e44d58aea135218cc68f00160c62369cf390805010602081568d7731c411a8c728d6f123c7b28e108d6b160c82246ad891e1aaa352c5650aaa09dc82e467f9ab635541988d528cdb1bc41c2874a8cc30aec36946598a6216c2326c1690ec918a61ab834f1479189629b8ece8c171d843be460786ce3e622ffc5e70b121fcc33045ed8a6a1bc43a98ec48bbf142432688348b172dfc71f820c8b13179c01b839689b317ec13c821f086209e42f28e5b0496100226bc099046613620c2c18519ad10662508ef0882f1c9c39486c71cf50f2e17983ca882b01e47644405a0fa2cb21c2c72b070a40dc395903d070b0d541c243d186c20d9459c43cb9cd217fc830404d809a3fea1c2c72b20690b7e0bc80dd03b90b4e0e282df05a6078432c42d3838a0b4c877832715fd0b4e16f82d30e921f1487e8ace86d70d5452342df85a607141b2834f06ae0e1c3f18f05149643bc52d42d3838a0b4c0e2835706aa0daa169c35714910aae1ab81c4849b0ddc79d420f841e1624627423f9822301c1198b92843b2f2462984d31885086e2ae84c90a9e3cc42f283e9088d083e20b841882571ab47f1411f8bda0842085c10b1ead04467e28abe821b09347fd405b8992133c839403180622ff4123803117fa15842af84cd099e016c17082c9058e0c041a3405b80622ff402d8279183a09dc5ce810d170615842af855d0992153c609834902220bb41778bbf184206ec3988a8d02560cbc60b8c151e62179433f8447095226ba088c03117fa016c60981110abe15841a48279183a09dc5ce855d0a9e39a460b844908362c9c2a7855d1cd211241a68a62822300c45fe82d105a62efc1798c2080b700c45fe805b043a00c41238bfc80b700c45fe8c2100b6091c018821b17f9016e0188bfd09922efc1238e5b182e134c0888c1b00b61e445ce4111977e00c45fe82471cb6305c269810d1706132428384fd0c3e0f3c1ff8b0e821b00c45fe804304923d14610810d043e17ec352410d80622ff40868bbf008609247a28c210aba13242a7827704f22e7460e873103762ad42698c171e6217941f58446821b010c26484cf05da06640ae4031806204345df403180621cda03ec04520e900c608880390dba306c2f182df04221eb47358031023e305c1078c0904a21b7460d8609046a01f48038bae80fb00c4022807c841f00c4022824300c21be4044411f80721b7460d85e305be08443da8e850f661e3c01884d31cde10141e48251082213243e980911a4605fc0a480af1f722e72086c0310082162a03ec6f91ead01ee1e4809080b30a4423240318dba2e0c0188203183601641e883cb023e306202ccc1b170600bc11c82ab0f6e1f842f18059183e181c3144059983601640788b83005e08e415587b50ee604342b0850b00f62ebc02b807d17aa05fc0f7820b8522077203dcc1b170600bc11c82ab0f5a)) (q (ReplayFast.packedGroup 6 0xd4c43b836902ca13e43d18b2f208e2cb2159c3530f7e03347f782b3165e01cc23d868120f2161a2a5c8b700f10b5618d82b586a62712159c7bf0b6e0c7c7f78af308f61a0414982d480f30cb404784c306ae01e45b98a191306260453e858d0a3e0d9c376886d02ce0cdc3c987950f2e1d2c3ea8605103238ec2f582fb05fe18341a9812d8d92147c2c6857909860acc36c872310aa1cfc3e68641056a04b42a544698b1a130c0b3851f0dda21b43c9881906ce1f5417f860d066e0bec36487951c7618142bc8353110216fa03cc35708d2023c277814300f22824155863f21f21c0a31fc36712061c74400446989de0d5c047814300f218fc1a982ab0ffa2c943fe851f027e22ac3fe813f08d22d04192848715ee01cc64c8fdc88d30ddc7d982b91206158c76a81b304be1ff44a28943027e15e42688325110a2bdc30380730cae06043ca87991c76213423483930886119c24988f50d4d1ff61b3902110d918fe2c685790986265c44b8893138e147c4368167066e0d9c376863e80f3286c5a689d310da059c45787990e961ff43c2839305560d4c59b81b31316262450d837704be3f2c48183410ac60ae446b8325110a2bf42218467092612945b3807916bd235e50d8b65064a02bc2438cbd15f9221605c80bf1dc23cea303c58304fe112422384a50bc9050e0a183210286181c1ab808f1146235c442834d1671221670a88250c0a0d4c1b683271651181e1ab88e30c0e2dbc53e8805963a3852303c4ef02860d5c47188fd110a20143a7848f0a3615e41a990a30c0e2b4c38e89030389241638e890383660ddc71948fd93a2271c28d8e15178a0d9c3768825136a181477689cd11f303b488348e3811e0d5c44288a186a62cda442c3270287023c277888502860d5c45088d682871d6c1ab81f10286036c0e2414389a2056c68e8143027e280a442c4ef011e22141ab889911c52216277808f110a0d5c47188f714122b6c7bb8b4891ef0d9c38181a708163b7450b488583e21d6c1ab88e3110a2fec1bb80ed0526359c6c1836711eb1a045a1488596de221450c48e394362dc45b98b4d13a63dfc70848dd86a62ca2450c7291133228470a88250c0a2264504836d141922661a688988f430df43d048d986ae235e1a68b5a91730d4c59b88b781b60aaa459c6ed0b1a384c0b48e4e903f2d9450d881f16bd22be50d840b15dd22b6193887691572b6c1b48fa08e071bb41b3858d0af2130c483890b13ee147c0b383370e0618fe3c9879506a61f5430288191c760bfc17d87390e7a1834364863f056522a61148e1a903f059c40f48818e460aca277c35709dd21ee8848a0883af06cc1bb81d6907b12347b3480d8cd2400a405c58309263b1a1bdc1b306f61cac3fac287068d1d2e2bc8e5305f30be423446c79c3e0b1a227c383056e1b5c00586d2856f0e0c08a80ed0a2e076a047c08f0d1a023c15b85310ea61bc43af905f1d690dbe0b38e0e83830e147ce408f83820dbc04743f387e620fa1b7d0ef06b30c9c3f943398d2e002c363408f90161d2c0e0808f064e0ce43788359214e1fca1acc3850af21bc434b83590642113c1a98f2916410d6628d85790b3e20947288e1b10ed0ce628d85790b3e209472883591c360c8419c4359936a0d644d9408f8e961fd4047433993860ce44e3408f8fe61bc41c283830ea2023c1b7480b8fea20e2402c353166512d637884b48feb0c9c0e047f386a61cda3a7c35316491d2e0e08ecd0af20d4c1ab84e30a36167c4128e51064e21dc70d869186422c92271c3271071113e56c8ad115b60ce60a183388383070415b844f21de20b2227c4e303ce113c3aa90cf0aa60a4479b44e3a21a1d543788383022a1d3c00586930d22222c3aa85310de21d2c2a985af08ce1d3c33b866d027e147c3a487f50cea3e5c22984e30f3113de1a6835713910ade0e082b709ee20143f9882d206219dc34b880d107a116c509880b13f520f64fb835913e2036c4f7480d932e0d644c880db1325201615b887a8fe715e441e880d0a36167c41288291ca21e5c402834d0fe520f637885790e56429c34b887b0a36167c4128e51107a22044f98f29140d220628d85790b3e20947288e1b104d20f64ca8e1b131d13de15b81c1105a07c431842b783820adc27b831b10723ddc43b44f7827e147c27b84df1eee220227bc83d10b1032e065856717550ade1a68383056e159c39587a111510ade0f884f711520adc5f548a986ae22665ab8f7b167113de37883830ea2023c7b041c189ee22640f181c0913313dc44c889f1059226644c851f027e227c45184df10521e5c1a68f97114b0d5c59c48a386ae22861a68b56913f0d5c5a581c49133389c394489588e601e2445c34d06ae2d62394c2f70fe913de27b8729111614c43aa888311230d5c508488b89ee1ca4445882710f6146c86588251ca2386c446c3571411222e27b8729110f0c6c37c487b86ae285a394c72910f614c43aa888306ae2b921bfc75506fd220e25689fc90f71ca443d8882910b3dec53e4883827e147c42c84df110320a43cb8f9710fb0d5c56d487b8e5221e618d887786a60d5c569487186ae2bb242cc35715d51ca60b2840b069a3ddc42c8c951f4e0d7472a872890b320e418d883d881620ee1ab8b4890730d4c1ab8b328ee70d3456f437f86fe1dca406c34d1415) (ReplayFast.packedGroup 6 0x3fbc18f83770dea05e420787bf01ce392c34285810992443429883d3027e152c41f8091078e0c542e78f9b1f9e0f2c16a8353165e2bd4340880882c3051c3a7836710022414155414786ee1ba410682ab05c63eca098c6f50b021324298883f09760c5418c85ae81ff038c0d983570f5e2d141b382ab10020ddc3f040e38f86038c07f910d05c903fe2c0868503661ba41068155029e03fc62d87591ce204c42c585170b96093207fc31b01fe1a140d9910d02c213ec3748b7f0726083409d816706ae2dcc0a38b65015e121c785879503020aac03982a515f9051e4c486e90b0214c42708b5f00ea12347ff879d019a0ee41d38b66827f14c471484a5073a1384370870b1faa161207fd10d06ae274a071d10d0f4d023e071808f01fe1fcc193831b069a0d5c4168c33167103fe45180e389de019c04780e3084603fc1ab8327063903fe1ab857311f20c9c15a835306ce2cbc23c864b0b41038e047806709de108c0a384e306ae07c42db8a091286271c0eb816301c63e0c59240e397f603b400580cd01ce038c2db85730a561ba42108e8f221e04fc4dd80fe89c713bc033808f08460d5c1b381f10e6a0ddc5fd80ed1ace1d6c6198997142611e43618d608847138c0a3883903e214ac3748357055625f44bf842186ee2fec07180e71daa442a1c0c35713a1051e3c587d305be051c18d875c828f051c58e8f08829b0c8c6198a14811f108404788d909de228c1ac842307020532211c34d09ee07c42b9852b06ae20b43f9874902ce383c3748587089e108c5a745878276055471c88a7089d0e06378859702f20e044ba840f0b0d177e34586fa8b0f14ac1c081f11e2e193c36b831b0db63f32047c08f0843019c277842106a60d5c155889f166e1ba42c384e50aa6240a2c3c31b169a1ba45b8857313a6286c0b38e0f16be13845b2846d064a2bf22c2c4c907a6161472089ce8af31bcc41a8e411ded152e2ef8e430c2e1462211c3a509cd10861ab82ab16962db2205c3671a990f36264906517190cde22f800a86331c3c7e740d9895242aa047c0670f69021e0a38b6880f3002c06c406780ce01e4043808f06a621dc19b832106310cde1b488a886330d5c592408f864e01e2043c079011e0c9c172407980f220b40478079010e236203cc07900ce023c1e68161104e0c6429887591d6a154c2aa888706ae0da450490570dda386c3d287d705f640e40e24319910e019c18c8336879b019c04783cd010f4334033887900ce0d5c0438ada879b0e2c1a9840b06ae0aac59b80db16990e2e1ab8aee86e744248428a088633166418c837310f627ca1b9d08510f90cde41d831986ae23da0fcc31907223df4005406780ce07e40f083270f8a1fca17fc56103b907e6033832103f10be618d883883f3023c0fc82e510720d5c402874e85cb0d5c45041f9864e019a09fc48508f22cfa043c34d06a6021a033c42100ce20b4394807905ca1b5417c808f00f204fc62d87f3069a07e2172c337029b0d34452413f98b604fc36a82f90a9504fe19b8b3b069e2d32033c06700f2108437c81b30eb2316c29884d1027e39d42588e71064a154c0a682e521d504fe62d8efb064a2244048857906ae265c50789f9015e14741ca848100ee0cf409f8a1282c30d5c50d414d8c661c6c28b851322060fe4022807d02161b141488f02827f127c0024067836601e4210875909a204fc17f837300ce12c4738863305f2154c36a8423102e1dbc1c5406789a20c6c0ad831f027e3bec62d80670daa108c40b876f06ae05841a98af5029a2caa0b0cafb02c2272a033c13f0dea1d6429887bf02f2165c5e5851900ce3fbc1e6438b830201bc1fe85fd1f0a0d1217fc13f00f2108477d82ff0daa0cdc21188170ede0d5c4e38353164a0c940c0807315ed0bfe19680790842316c04782f90a9607e41a98357010e2c920fcc2cd064a0d5c0438587167a053457b40878b1a147c261833702ce21b437683670e961e4c3ca879710320e2c2f587d50c0a38ec17f81f9010e0bea2c3c3571681152e1ab881f16990be609f87590a6215e425886330e36144c88183f900de0e4c17c81808a8b141428b871a88d318cc29a8688884310843f9808f084223641ab831b11311086210846906ae06cc3d0874e88d31084047854506a60d5c499892f08d2280a2a2c35714362dc47dd8b368843023c0eb816306ee0c6c0d984210a961514446454b82c61bb41b382ab04be3ecc15883470e3a219c2df454586ae3dd45a444fb86ae2d32210c1d702c60d5c50d8f7516e1050e3768f5e825b185c72140878c1a04b203cc34d00f20d5c043832711b9021e1a6808f141a2d6c4a8895508d21ca459c407980f20d5c043832705a9021e1ab8079028613bc047854b0b0e19043e180870c7e0c761a98690810f021c18e874e810f130c1b386ed06a62b4c0d384f902d23c147af8b2f1c42200c33b80870a8a2cac28e848d11660edc21082b3165910862bc84d1015e13ec2104641864e01e231fd0f90dda0d9c56383870b761f8c3f38ae70c0a1e1439e86770c7e2b942438e1d1fba033403b8e3115c518fe4d4907d019a20f45714587864e22822a5c32705690ace2498ee680f301e41ab82b306360b561a98b34856701e41ab82b306362052159c08f09de050c03c83570a62134409f88b905aa152c0ad82b303ce))))) (q (q (q (ReplayFast.packedGroup 6 0xa5e2aa8296821f010c1a683f7097e02340879098881f14ac29a85e4881b154c42b440b8de238f479b44058aa63c6a1fac04713d10fb62aa8f4087a305b40ee43cb808e2ae21c0c5d707220ce41c0435381320d4a1e3c41b06a50ec61ca88d0833f067c0c785188747165c888438b9dc2077219fc33f0da20b2a1c4c2b30a022eb21abc6291485074e0e981ee863b185438c831c8233018401f811906ad0e061c787b286ff0f241d84117807e045c8904227806a3a72000c001044d043e02e810e869b0fdc1a64373949e11ac528434d8d620d321acc30f0a310d5e890808d07ca0fd4892421f8bf609e410f4353806e39841cb410f821e02321a6c60f049e3b02058c77101610cf64cd89d700ea28fa18ec7091a4d050628f814085f700fc7ab42f997de2a3c1b38a7085cb368c070868f105e15442808eb485bf295c7a881c484cb390413242d586ce3bb2132c265068d09a63978268856b40ec39b41618be60582155c50b0989023e1c7808e84cf106c2c4424d8e5a19820fcc6870d061a2c00585da83d3170c1f641a7a0d2099a0b0c6c1224d05560378cb0829f16447469047107d053643785be828f0e0c03341439962001207fc1e90261029e0538346811f17242eb81f8810f0e3c1c887b280cf105c3a6404780ce023c043804701fe050c1908759109e127c23385811ce20c9c62d88ad06ae051c0d38353165a2c94597864d1655051e1ab8327226a0ad20a1c7bb01ff1d6475987af0eb214c475a85531f3a155475980ff0efe42f41ab82ab0f6a2d1482b825f1c361bb451b834881ff1d642988eb50aa63e7475987a6808f011c190808f010e050c02381470dd221e40d3814d06d203fc37c414d8dd20dfc1724147810e050c02385810a62051c7e787f306e23ecc15541478636011e0438143011e011c0a6858120b6051a0a6c58120b621da023c14d008e051e1ab90f90e9d011e0a6804721f229f2023c143010e023c0a68047042a13bc0f340478dd2083409d814708ce053c87c835720ae2d3450489c706d2011c3d18b4309262d020a7c1a7094212cc25690f906ae2d345048b3d16862d041b48ebb1e1e2e3a0a6c08f10ee050c043808f029e0534438414f9fb2213c09281e6829b023c0438143028e1ba4106814f02aa1a140a6821503ce0d5c56d890915de0d9c37683870fc61814776873d15ce19dc206414d8b0216b40a6816106ae2b6c4fb85bb0fe22b9c5f88ae282c3051c1c5414d828e0d5c56d8aef136a128425984ad15ce2b8c2058ae4828f1ba4106815516fe16042988755219e114c42781e711063b8a0a1c0670f5e019c0a190f90eb9050e04780670efd03fe0b28e80810f021c07f831b05f2050c0a3835706420cf20a3c08f10f2021a0a1d0410fe503fe043808f09de03fc0a181ed028e1d6c3f988771fa20b920a3c5730dea0e1443b835306ae1fcc4e290311e5241220a1c83901ff0c6c043c4ef011e019c043814710ee20e42b9835306ae1e2c49a8931138a2c941b28e1b1ca220944118b2b01fe0b940a190ad1e1219dc2028b2e81ff1bc43a987cf01fe17b20a3c08f09de021c43b81470ae605341a9835705ca2cd44e290b316490536378835306ae0d3459a4147810e20e207fc3c70cb9038e1b28388810f023c2778067010e0c9c1ab80ff0e6a051c0d3836920ae070c72887ab104a21d4071852b0dd205342b990850b3e16844cb8521090a0584507414d86ae415c0d3836903861e943eb87970556228c1c08a1716921bb46ca82fb16ba0ac42708b630f4604ec3d885531f25038e39a82df029a038a0a3c24d10b103fe1ab81ed01fe0b540a38a1b063a2dc20a3c6e90a560d5c82b80330de21d4c0a385ed22760f1c315857306b21d8445a8e0f12c90b561ab8b6d1d7e1ed207fcaef01fe2ba20b0c4e11421051e374852b00661bc43a985ed22760f1c3158359111e22c44a0896102ca388c70d40ff8dd214ac26480330de21d4c2f6913b078e0c9431580911a4e0e8c1ac4087811e13bc04383270e6a03fc1ab83cb063a15cc1b989972166286207fc73505aa2162043c327011e019c07f808705560d5c1e58161028e1ba4295904f204a3c921e5d0f91691051e18e8a1a81ff023c033808701fe0d5c57781470ee50f1e29586e50c5e1c6a1d3c00b0b2625d21d1c1fb029623ca1acc0c90ce50d361a983570fe642d42b98b25103a2cba19ec815210a05947c18b36863b4214755831986ca2d3216ac31b049b0d5c4fb8adb18662bba0b0c35707a23aac40d414786361bc4374852b214e19dc34b835713ee2b6c573890909be38e409f882502760f4c0c484e715ca3cfc1d18ae2827f1bdc098c339214d03fe047885881c71edc56b408786ae2ba45b48087168a2dac2b984830ca2386a047c08f09de019c07f80e306b103fe03384ef011e038c07f8357105a13dc298813f0eb204c42c08e7118b60d343f98b51169e2d4c374857d015e01d42928b7f07260cf209fc72909ee04fc46c834d105a222c59c86ed0b760d9c3f8838716a62d3c3f180ed0fa238c209fc755070619b487486e9064a1a4c25584528263127c0768f711ddd03fe03384ef011e038c3da40e78de20452071c7c301fe038c1ab80e705520712073c5970366051c0b08fef06ee1bd40bc840f0d0a1604264853101ce04c478c845481cf165c0d9814702c2) (q (ReplayFast.packedGroup 6 0x287c0eb82d30122195c0e2867712d6212435341c5880e106400f409180a6295403f801f0942037c50f8209038a14c4157875514b6075c1698b010a4a202c08389a90122391a169c525003e071429882af0eaa296c527867105be0d5452382d30dc611bc18d813b0b7a2922169c3c909a20e546f48ef919660c947bc42af910619c416f8df68413014c52a801f01be0aba03fc05314aa007c37c8a4b00fe0214528820914ae0abe89a875905c908260428a5100a6295437c8a4b21de296c03f8a1f08ce007c0eb847f149e3fcc4ec8525003e014c52a8ff313b2021452886f9149643bc52d807f143e071476c908b01230edc33b83430a860d546458091148d075e00f8a4d222a19dc717408580a6295437c8a4b21de296c03f8a1f010a295c6ee8e98810b0ab400f407f8e42007a029c9c103ae07141048a5b010a29441b9807f0a36148c371805313b101fe2388a4d0e3e007c46188c11f7e410c52488250c0a1cec226807f09e6287a042c20914b6075c15781c5010a3efc0ee4085803e148c29089d9010a2932157c01f14ae120c2448a4f17162932104c1d70de2082485a8a5084131cac0e288c3118211c423b8a4d14ae1bec2f686870d0619d41b541dd94920c6c37b41d78dee031c19389d8818f148c2e240918636292200fc0c714aa007c4ce81d7143e077452d80910dea292478288251e1242bc38c8a4f149a123c8438a568123077452d80c714aa075c50f81c50122292417e83550ed22762048c209149a14d400f83bd038a0abc52581d7018e07b40ee8a5b143e0da417b83711ace2f743ad835502e21a3c3198e95093615cc0489102841307141578a4b03ae031c0f681dd14b6287c1b4899d14aa14842458fbf14920dc46b382091ac10abe0ee8a5b03ae287c0638a55035a0bc40e241dd803e1bc485a89c083af007c0eb80e714b5075e00f80ed018e075c52481dd104a18141b684af149507760638a55003e267478490af149e3e2452641d7818e295400f80ed133a1bd44098fef02f20df429c8a4b03ba0d8c2b08ec3149a122c83740c7803e031c50f81d714b6096e77e82b70b5a18a20ebc1c508ae071438f80c7143e007c7f786e4818f075c06381d70eb206fc0e2801f06d21c7c1a78a4b0a620b4c0f38eb9208e292433882df08d5075e4ce801f03ae296c1b4825b0d1e127c1c49119109e293c52686e309020e541d68dea84b7075c52d899d14ae096c243848d149e38a4526425b803e096c24983890522378212dca570ce20b7c6f282af05120a44141828f0462370c7008dd104b634420ebc1c5003e183422b401f933a11e450f8a5103ae0b4c4ec81e708ea007a23cc1c508f2296c38f8355148e0c6c372ceb9149111e60eb81c5221a115a0ebca51133a295423c870314b61c64412860503ae0c8c0e241d7933a295452884790e3220c43f5870314b6075c5258363070d075e528899d14aa1b9450f8a4902f20c840eb470394aa1c0c4ce8a5108f20e1c3f4879b0e333e1c0e24703933a294452a86e5143e1c0c524835f0176292a381ca51133a29543728a1f1d26270237cc34f03891bde1b581c48dcb116c79a8e650cee296c1b28361149240c4525405394a2230423c847106e626740298a4c8ae715cc52346e3808e294a36cc0470b160d5453546d3808e0d5447546d1808e2a82364c04711c91b1e02388c486170c2c18383408d8b33041198dc08d3f1a8434f8da11b7608cc65d46b78d3a1a7c6fa40e1808e287206cc39d01b101e60708078870317641c046a58bce0f1a34ccc591892134c5e542c1871e0e341fc42659c823a0c0138345058209921c5c38b0a2a0f1441b438b9c6e11942b2838a8d231cac74183468d17148c039885b1c211a266e38dd289d30bb4274467b954e2b0432d8ac28ce71b3c7ed466199061cc463f46458a46059442d8fc28703002c0708380896b191434c43818b920e0205dc4b50175144603b88de8127165c6178651223e07742b0809286f701cc35b433d8e1e34a218ec37b214d090e078833c8233090c08c4245848a0c720bbc1e902ed036629a80d885f7011c56e4105820a0bea08bc251022d0aae28882aa811f176404745798a1215e203fc37d00fd136626c8f308cbb09e435245ff883617fa328c0ed00163ce2327c72f1ea9131e1b484c68c9b011c53d464b808e28d2320c047151d14fe0238a2e8a7b155474444c78fc6131c72886050a7e14f4585463f808e2b0a317c047146104fe37881310dc604fa315c52b0e3518a61c1869701da3c8a306c3791c5517ee3df86c68b7f0b4c4ec45a1846a326a19ec17f00e60cf22cfc71f0e4a2a321d6c863075a1b122c6c047155d162e0238abe8b13011c51945878c4631ba2bec787020515ce18b8a488a9739b4081406380c6067a28bc04713451406023899889f7011c51344f7808e2692277c6d70da5138e3b8825489bf1a044f144c586aa267a260c04706d20d9c51144ad86ce0da456d44ab88f6437a235c3711ac511562c686ed1e220c8a211c423199603e4686442381ee03cc675435986b2338c07b8cc686b303cc07c8d02866f0c341ac41af808e2382048c0911eae14d402283f882e705cc0d741e9871e0e4419b418b87e2011431b867b031607a2060c51720fd02860508273018110861e484c0882f011c4d6405f80be21721a6c0431ce5) (ReplayFast.packedGroup 6 0x6400684dd0a72057203fcedb108201fa265c0371cde1fdc3bd80b3808e02ca0fcc1f9214d11fe023847e89731b8427044af808e2632169c047150103fe37e903105a603fa251c04714e1128602389ec893b1bc47a4449b8a462b521adc04706b5125e0238a88892b0b7439b448b808e414455d44818bce1b7a23fc47f155611cc54a447f891211dc54844798c3a077223ac26101510e4674b85b681b7011c55f80db0db1007e0238391157d002e005801e87030e0400f446b8c0e007a1b5c36b003d0d0e1a1801e88d3240c00f44579696007a226c65d003d112e76a801e88333ecc00f4403a01e007a1eac665003d09f613e801e84f309e400f427384e6007a13bc277003d09ee13d801e817f02fc00f427584ea007a136c26d003d09c6138801e84df09bc00f426384c6007a130c261003d02e605c801e8427084c00f42a98552007a1dbc667003d0ec6334801e842f085c00f40b5816a007a1c8c04707220d5403c834f15160e3c13f8a7c875b0c9c1fa43a7808e2aca1d1c58b008e3f1206dc01f01b63f1205ec0bd003d0e460238ac0871f036c00f438d86ce3ef2132c04704ca2b045188ecd0b16011c3aa80bb1f890996132804714620c9c02387c520e1099639a8047146207843ad400b801609921c5c00b1b190e26005838a8703002c73e4373801613ba1b6c00b0745051e005814686d7002c40643438016221217ec00b0af10bde005858485e3002c41a42e580163cea033c00b00cd0b7e0058f5a85a7002c36d40b7801602da160c00b1dc10abe00584b8834f002c0d342a780161bba152c00b2185034600580d0853f002c6574175801605d214ec00b1d05097e00584028413002c33a41f9801639e2064c00b019107be0058e4083d3002c41b41dd8016176a013c00b004d075e005869083a7011c5144185879218da0c1c5f7217d04c6098875a830309dc72d41418da61b1a089ce151082050207dcf25003d037602388ba81a71af404840c3854a007a047c0c30121022e02388c8810f1f943cb87e30c0a394475d8f071d5101e60238a6a804b154c7e0402382d20d9428d8144803b0c6c53e4015854e007a005c01d0016008c24b85d9002a009403c81e88047021c069857f00460074005838d0baa1724335808b0eb6011c47388d311de196c7698ded093a048c468859b1985022e1c0801c810f0f5400e40238946007600e80d30226008c0c2800b18b6127c3ac804711a2234c2408ebc803b008c0c08087003a060c047887e803b021c2cc81d7002a00740118185011606040c180dd011e07bc80088fe81bb060429181dd010e410c0c188310f12008c0c281d7011e002c1c8838f0d6603342cc8015003a022c1c681ef11fe01d424580dd194603ec63c89010d72106c63f408783ba021c2b88023030a06044b4889b00ea023c322890e810f07742cc81d7002a007401181850116060400585d70bb217243a985df03f21cac04390e903a60824023900111a108261a7888883bb011c477418580160e3423441838a460da414f866310e61cec33b8575010e119c06685410b4506060eb81808047075c0118181808e2272011c1d7071a00540128023003a044c0c0813b008e060c46d81850a6214d40f8808b11a201d48008c790e1a134c641418582260604023813b11ce060c40388c7004a007400a802311b6147c0eb818501a607c40ee88290f2e082445e8165160a0c9445f4209802a176456688cb100a113c4784185830a044c0c080470276060c012801d002a008c46d81d704be08240f388ef053a0d3c467420991a6239c1c685d50b9223bc335865b089635fa0c2c1130302011c09d88e70306009400e80150046236c0eb800b071a17542e488ef0412097c06188d30cd6121c32d834f119e0a740f381851ad612641d8429d959a443446588f104ff1c7c75c425f83ae002c00a80250bb20e3c8238e470ca2079a104c113008e239c477801d002a075c005838d01a607c40ee848f106220ac3c4884d069e233c104825f0cee1aa430f886101162344387900084bf002c043907d019a2f5c468420983ae07c447388ef001617542e488d30cd6196c6c0875b0e0242d20c1c38d0a56139c47786e906aa231a0c0c1d700160e3400a80250ba2172400e81830112011c47388bf00e606043cb882903ba1a14814815911a218dc2c341dd81a615fc291848f0b39060e0eb800b0b260054265838f003a0774037808b0a6a18d416084670932034c2bf85230b3a20a43cb818302c6059c28c86f50539077602381d700160e3400a80250046007447381dd03e2079c342853120522b340ac88db11a2232c03a848d02ce31b4407849311a507760eb800b071a00540128023003a07743428531208e40a40ac88db11a6345446841dd91ce075c005838d071e034c2bf85231f1e20a43cb8f9711960824468853503ba0fea104c015004a01d462f8c6b02c60e9c0ac41dd892230f20ebc1d7008e0d5447741d7808e0c9c46341c584be007a06ec00b092a1a3c2ba409184fe007a042c3710cdd01fe0b38f6e80a738d483e80cd0cee1534849401f808e014c00f8a1f06ca077200fc05306ba007c03f8a4906ce0d7c52d8a4b0e5603740d987f51ced01fe00f8e271381014e029808514a1014e0298a550b7e014c52a801f00fe12841048531055e1d5452d8a5701be))) (q (q (ReplayFast.packedGroup 6 0x141c27e84d903020124136821b07d6016c146828b0236423c5d9405b8ac2016c149908f04a1016e283850900b501262648f310aba141c2a784fd09b209dc223403b80920bb401d4093806e179c20d81df04cd00ee02482ef04ee00ea02dc61d023500ee01d84c901421dac02d8c471746106c13c8c5280b7028426484fd0a0e024c1fd83ff0d8200ec3b585f503f6133428480ad04f209b4018805b024a1f4c0578ab5021e0d3c62a8a870b5a04c2056cf2709922e843988047156902861e480ad01420f2402484fd0a0e024c1fd80ad059a09e410e826d0e6200c402d863d013204942ff8bc7170e06ec80c89af0f9203cc1358bb506b60a3c1988c26815b09e4086821c8127087c023803b07921324049876b156a043c5d08c4318a6083c1a780370bd60e6409187ef04da1f4c2098031015a0952087c10f08361cc4623410f8e622e8a049c3c9043a04340508049007608741e4810d0e622a9410b804303f6083c20d83f704da024c3618698812731042b0855f099a133c284850b09fa2afc34e8c4505220ce418d8347012605ec613410d988e2e8c01b82670bce106c0ef826d006102865cb84d3173d019e054802680931324267907304ee00ec0fd85610abe133426785070a12142c27e804907fe0fec36085f5049609b413c822100620034007805b024a0434388810f03da12642d680ef01420d1c03382c902b20a3418a817b1786125461b41598236185415140a185220282087c5610aba142c3b284bd01da082c570410d824a15840f3810d1dae0caa086c293014318b408d405b87922e645f68be1177202640dd86a4809309dc1e4850709fa010c581821f04920fe41368221024600c42ee804900b62e645f68be1177202640dd83c680b7142427e81f10b5a1de2024c0430ac209b42ae827703f6133c040802701520a2c149855f099a1424285828f0ca2069c3a882c9062a05ec5e18c2505a21cda01dc03b00b615742a7804908921324266803b2142028413a803108222e645f08bf317720264265403b8aba153c024844903f613341b58395094a129c25483c90a0e13f4193862d00760ffa050c395095212940f6855f0ade0c9c0f8404983f6133c28384fd00920e04050808107fe0c9c08640a184e600c413e8395094a129c254841107921324267850709fa07c4831803b17da2f845dc8b7b07fe179c01683971d0a210c240873117e61c2c5fb403b83e22f8420881fb0992133c021810f02b22fa45dc85e100760e5c3f7841306a609f4050865317da00c48058ba686a72f84208855d0a9e11245cc8275006206ec1a943958aba153c220827d08850dbe26f89ec81d70f14075845e84a3142c28384cf09cd07961b3877c82ff15c41b740758e6e011c03a8a6921de014a03ac047002a267c029807514420ad40bf8a5d06ca399485b8a6482ff0e1437e901d216a19dc22d8a6480a7011c03a8053144229bc06fc4c704a101e60e2834680a7011c0f28a5d083e037c0238a69055201e4537807514420e5427c8a65093203c4536871f06d205fc02981e714c619642438678872b011c00a899e84a30da41c341e5808e094206fc04714de01d4510836901be079452e40df802a01d40238a690a620aa403c8a6f1442267c27c8a6501be411c19081e681bf011c00a899f055201e4530848d14c60e5452e804714c2267c06f841f8642276a1cac04714da15ec15480790cb629bc38f8a6900ea288478287f9100621942a3841f0e660e541c986d516fe299a06fc04700ea2884537836902ca19f203ac075055201e203ac04700ea29a42a189db0a4a297429180df0b4620c43f5843f163229ba21fc047070a29b41a7846914bd0b5637682d481bf120c247848908ee298c2a4899e80eb01d4023852514ba10fc2988467220227f40f18a63090e267a03ac0470a9a299406f899f0a86149452e8075087f011c3aa825194de09fc5364075808e276c52e8075093229843f886ff14de0d743364075808e276c195825304a210fc65c807514c11536023852514ba15344cf85bb14de0e142b7c4690569153639082b48a93298465a8a648a870ad4023852514ba441c492837711f21f0c066899f14ca29a43ec8e0314dd14961548079008e150c53787370a4a267c19089db0f7e03347f7831f14ca28e423d84ab204d150e74987368a4b389c39b45118ade43c2287cea5070d13560b28369070e3a043f187e50a9218143cb91130e7111ce2398510820f041c70344c3807a17ba032c1fd00c90c1e1838672893f0c9c0a0445586e241a40f783450c9e0afc0ee424f84021b340ee410f849e043a17ec50f05f90e561ca880310222c5c26a43b98b3e3ae2156c2ad008e26bc156854d096213dc0238543131a149424f89a7077215d43e984c306aa11544cf831b134115d615680470a8626342a684b109ee127c4d387591d6615d4262c9a1063613122bac52507720d9c22a834f18760ddc28b4541808e15022b9c99f06aa26ba2a6c047055a26bc77985530a9a0d3c23485168a9b0ab477a81e70a87011c1568541935e0c9c26241f583ea1d2229cc5530db914ae0238a908a3708d464944f39e1a042a277c0471531139e036802689c333143988cc289bb01dc3ef44b9864e0ad217bc34f1485019604e8065004d036614e8348816f036425c80b705ed062e2f9818a82bb) (ReplayFast.packedGroup 6 0x8040ff90690cfe233200ec01d0c5e162c00f8047069e115c545401d8db20eb42c580b7081615ec0238165003e004c1e58fc3104a39443b18a8b0db200740e181a51762051453e401d86ca007205bc0b701b7004c00f40b7808e044402380b71462115c00f40b7808e03fc00f85950d92043454580db016e0e9a06dc047021a2a2c1e58e15104a394408980db14f9044e00f872b1c2e069403cc37900f103fe0a88a7d0796007c04780471462086c29083b5104a0d0c54580ff156606240b28113082a01d418b80e081ff1b2400f83d301fd0ed61e590430b150d0e0a88a7d003e023c0238a311ca21d8c0c4c32107e9054600f8151213e0f2c00f808f008e28c410d8521155a0d0c2d188251ca2062470b85471735054633b841f0796086c290801f011e011c51885a3104a39440a88a7d0f5242e454541518cee0f2c7288151008e007c8188a8b076a13c400f867720622a2c84f8aad0b1611442b8858e82a3011c00f8151218e106a20fc01f213e0d0a20dca7d20622a2a205c04715450d3602389e085e7011c55842d183c24112098cd41047204c2029c04700a50aee15d83408077132401d85e4859f2f3c16d8bf4846f08dc6a382dd1a2508de16d82d91a35056e166832a809b0384195804d1a920b3c16c8d5f1a3a04cc18180410295013619580e1009a347416e82d11b0a357c388834d060635f464282371aa1013619586f502b60bcc026862a87f70ff410d43c79d1a086a1d2c5ad19810e6e2468397880e0e467a3821a862b160c32c411580ee0382047c015011e04540bfc31b0569045604780130721023e009811504360d3c047831508ae011c24b89df02fe29c218ac115011e011c1a7801308ae125c3468314811f011c047438b8186038208ac115008e0c760098aba822b045402384571519045610d8521008e1bc43af81150b1616341cd88290fda0c740708325056d0c7644a847313d63b344d7430786c2126a10dc307008e2a6c10d84fb0de22a641a7831d1505086e00a84f70716086c183804715361bc454c8571069e2a0c3958f29216a14aa1c5c307008e004c54d435780e61352183c04715320e9438f8075008e0c6c75c8a7285ef0c94070421b808e2a52070c307008e290c20d83970436148c02380e1148a290c82188250c0a0c8c1fd838a81c3011c205804706ae0e5c10d838b05ee038402383c713ae0d943958379038a0d1c66c8a4285ef011c17b845714790f1e0238a43064e0f1a0a2c1690a4605121cbc047072d106e1aa805b13ad0e5e009839687f70fec5214397872e102e521830707f70e3c1e3c35514710e5e5218a4504fe0e2a183c30705ef011c17b4395872e0e521e2c1c505690e961aa84ee87333974694439785b60b6469d43959b5a0b74692438b808e28ea1a9c17102d60b1a1a1c47f008e2a5c5568471079508961b18225070d0c660d98377068d0c5603f8a7084bf1b5c0fe806504bd0c1e0238a3c85f30c8413942ed90121a7c0a1417382e60a3c36b42eb9fda443c09040018c1239643b380011c090b960238aac855f0de483482ae85bf12bc0f889ab0c62140416f89a120620a1c042857285bf059429183650289023e22b808e857b0d5403a42b7869601d2152c047011e26ba0c1c2eb0305099e284826685370c9c4f5426b997e09ac6d240b1890e12141e5402b813200ac05890e6815b00fc04e80ac85330a6c14c81da84fb170485d838684eb0c645774273808e0be2135c2331b7d051e6a088090d3a051c6a142678a0e133423c425b99e203cc6674251832e11120c3c1870d461a846d441879b361a746ce407f951601fc0718a2480ff2a2c0788599119a12e44ef81f10a4638440b388290d16079423e8797147a2a3c5418f97030e113c15b813b00de01fc54383a51f9221a203fc4b91516277c29181670d1628f4247856d00fe0c9403a424b8be63a4210fc3070a05087616082e48437011c5204159985a30d434e8c30821f0564087420f8afa2142105c0150e5611a400981ec841328ac23d8a3083bf0e2c6de802683ab0c0418182a2838305b40ea828f1d3d069e11b8d86818b10cc02580c4830307f45d9829e82f705ec6d78233194105ee11c8235192105660ac8db10466329a0acc2390a35051e11c8235192d043e0878d96826308dc69e410f9b1208dc644405380a626ba057c48502061e144158f088043369c6c78237191d004e0878013015e1d542058553070a433c37381470041048e0918bc105b22ffa091c2d1059e2ef2010c0210709043e3aa85310246043c2d741238eaa049408790ce80271d54009810f8aa6102a009c0130eaa14c43b690ce821b0d3c2c54013821a114c3aa86f10a62043c2f885f30816154c2b185670ad6433c0f387550a6216bc05780130706096c87484bb0526112470f8342821f114c08680af00261d54378853105be362c15e86130706154c52c90cf0322079a086c453015e1d54152840a815f43bc3a440138382004c3aa86f1096e417c779408f869e268a009c75f0eaa14c400980af0df5004e34386830d5e004c3588ef500430c9c0f3401398b6114c17782090042004c0ff808e815f154c1938eb4815b01740134053931a0c9c1aa805281430d5402dc32700e9012631e85e7006e106c74e8a850ef60d3c27a403b848e00ec02884c91e6218040fd8561099e)) (q (ReplayFast.packedGroup 6 0x14a0bad03101b502d61c780da807f00fc0b88175011202d2020c13303320b8c02043e3838a0f8607b80da868b106406d430f869e036a186c67f06130d0406d4295861e0c0c184830d14b22f7414a83370ac22f641a283e0852b0a545ed83e1865e036a1ecc33118ea09c41368281050e051a132c36704c90ede1db840c81ff070c07f42b5821a070c2d8417f86aa00b206dc17f01b60ad207cc40701f1007e00f80ed199905de08880ed0786086c022817682ff004c32080470b3e3ae40bf84a2801300243ff83d887bf018404643dd98b600521d2c077091a0e9400243cb80be1464046838c81b7036c18d84a2874717f41d942198562146206dc4970972086415480da85af0aa400a427d84fa0e1c276886a84cb0ab41e141bf8222118a06dc08f00ff011c00a848f018e0d7c03f40cb8222086a00fc0ed1dad00760b380730b81005600e80db002a06fc00f80cb04ca079c31883a28197007c00e80db008e005416b81e70c4a032c5458a7d06be3ada16bc01f002a0e0c193866c81f3044422f4015808e00547e2801f01b60f2c3178047002a0074378857101f103c607882d6811b03c404643cf81e210821dcc0f1079d0226078808883e303c425e40ef81e203ba03dc0f100f507b607881ec83cf03c40f8412781e2079a029c12700a505561dc8052817b02f40294125824a014a08ec11d00a502d605a8052829b05340aa412d8a1a04b2098c06f0261000611a800083af41a40eb425185c60942062c11d01890f262fa8f42811b0f2404643cf879212fa1d9c3c907650ebe1e483ae8437100410d43c387f2086a1e0c49104350efe1f4821a87770fac10d439d873a086a1d0c3a104350ee6254821a873f0f9410d438d87c2086a1c4c3df04350dd61ee821a86d30e7c10d43678c5a086a18fc3e304350c761f8821a860f0fdc10d42ff87ce086a172c3ef04350206040821a8107020c10d42d58a52086a158c3c104350ab61df821a853714d410d4243808e29d2114c04713b9086602389de840f011c4f141eb808e29da0f4c047154d079602388d483c70f0c34a402180421b1411c85a0814f158c2b280a6839b141c80b41cb843612cc02941c98962086a0e1c4a5043503e63958f29216a0b9207bc34f005903d607b8c5d01ea319207bc0f701f233220d9cd0519ca03cc65241ab850e0e220c3c187046a36d434e8db6831307240c441a9840e31da0d2c43120e906260e581cd03d105a628582fe829b053438a8d9e829b08cc38a8db88227011c1e740d787fa062202bce29043500b602382a9002b00b406b8053022629fc00a8faf0b11005602b858d0b16005431f86812229044e00a858b0c7e0d9c02b858d0ff60b5206bc0150c7e015c2c6858b01ae16ec53f40d780ae16342c580150c7e13e42c48681005a16dc546836306fa2fac1498d64802b035c2c480570b1a162c00a805308f600b40898a7f00262aec0168631151a0adc1af80c70535044e2db817e81af015c2c6801500a6035c53f86fd00262aec732845b06c219dc8538a8c81af0d94732831c80af015c047c01500a5021e1488d6080af162c02b8abb010e18fc047811301ae27aa089c02d0f7a16240b28531208e2a94243811318722a32089c36906e2358426a8499063e090a06bc0870642023a06ace2d0435023e31f802d14fe023c2c481090771023e2da8a7e810f015c18e40798932086a02bc58b00ae086c85788310fd614842cc80f1070e023c31f8079010d023e047858901c60d8453f83751519015e84d858b154a015c06a863f0a2220c43f5848f070e035c53f836501ce162206bc9eb0b3203c437e8813216a16241838a8c81ab27ac291859901e2021e0f28a7f01be204c2c440578b162a9428888310fd6015c31f8079805a0e1c06f835d06c6162410c8a8c80af20c43f580d50d2e16241c3835d06c21274546402d8552015c31f808714fe0d9c016858b00f20e1c3f186051e0a0b542c488f90b1901e603c802c80af015c53f8087864200b202bc02d00ae1624589807982262a3202bc36502d23a6472887a903862a340d2872b00f100b6016801503e100b602b8013005a29fc1dc863e80af27ac0168a7f02ce015c2c48377038a11a420c902d0e3a0ac431f838d0fae053202bc02d14fe015c1bc85b50c7d015e0df81eb005a29fc20c82b100260eec31f402d93d60ffc20581b30b12079c01680130c7d00b607882ad0b1623b4474836903c6424c75d81a90356445426a83870d02015c04380d7005a182a0f1c369045106ce20583ff13d6078c3df81b300a603347f788330b1a18fc154858b095611ec3c08f810715102e1ff81eb1c4e07c21ffca8d06960c6c03a42ad855a1d5c31f43f5960a32347c043d38a6e086a005d06900150f3e243847b15390ef60238a22876b011c4ea43ad8a76086a1d3c3ff04350d0e0238aaa862f129c10d42df85de13a2152c79f0eb5047e16d811e840f33cc0798cd483130f3c10d415180620cc4615414584f20b9a088c3bd0435014e152804700a6044400989b08223011c4d780470e3e0d5403a838f1d72268205dc3770831014e05d8047136226bc4d58053212220943028323098902ee05d85010a8212bc02389ab05be145c1b08207135d02ee08880bb0a2d044e19382b682230cb4152410d8a5e086a07fce630435007600e8416816f) (ReplayFast.packedGroup 6 0x2ee1bf85fd075e17e47718023018a047460580170a4e16043d8802d06aa01d40a980f1005a0d3c06d835500ea0b8c1a081550176049a0aac0170b860a4418d8325045e051c07040238046034209cc1ed0b2e06242b4412980460ca473440d984160c3a011c023005a3cc4136834f05c20b7c29c80da817b09b4151402380460f82028c32703cd00ee1eb84eb07b5008e10980bd011e008c09c827704da00ec2a885550b063f2c234828f03da02a406c403b8426008c09c8033017a00ec0db80d9011e11a40f681fb00a2009c136827904ee18041c78155076611ac1a8821881b31804028838f03f6009c0b780d9056a063c1d940d99ffa068a060c2f100bd008e094808f017a084c028860104f20384234812700460ecc03b802d0dd21982011c26d04f202f40478213025209dc070808508d2008c1a0829121820a2402881fb01b20a3c060834907da180415883bf0c3a0a9a011c12705d200b4177839d078e1984039878f061208a401183b485df01dc3304129811e02f4109803300a2180401d81fb00f602241dd831d05ca04a413b827904da0fb41a3829121820bc20d8c127078d063e7a28ffd0f71055617784e4817b0fac0c78155017a09e4206418f87e2063c13b83b6831f0fc430081fb03de0fac15685670aa6084c019805100760fbc1e3810d05fa0d9c0948519031e06c21f7c0510c020fe420783ee87f318040fd81ef07d60d9a1fbc48f08f60d0a1f7c72b0eb6084c1f743f187d61804395821300a20bfc1df831703861d6c1f7c5670aa607ec17e877887d7180402883b304263ff488743e78d86005205bc0610111011e02380b686df011c1b74209808e08221f2c0470cf50cbe0238fac8293011c0a44309808e279a180c047156d0b260238abc844308841844007800e03d4162c33106b109963ad829b0e810886110868882bb08040ff906901b60574110c331065e37120aec20103fe41a434480da8283043429383b281a30af4016402f817a0f9438a86f3017a02fc1f282a904de038401680750b86088400a85cf02ba0ab414d826504360e74375811714b23f8468f80d1064202040ce82c505b600ba068c0bf017a173c2e18141020a0224195801901a20c04164802f0bf6049a0aec623091a01dc6268def1b32312c002873105b202346f98d2f02ba017a1f2c2a901c200b42e180150b9e1bcc1f383e50dd61c6c1f4829a87cb0fa41ce83e487d3188c2468df487cf0d9c24687111f610f96156829b07850f260f3803c8007079c001438f87a614b41d9435b9a4234dc16c8da4856b020c15a418f8a2a063c10d435188120bc2159c649012103e6088807901f20a4c15942eb86f2036a16dc37903ad06c6044821a82e705cc0b681b106e6009c328828901020ac403642b58102009a12ec1c501b509562d8802b091a0432129c4cf0aba158423a8026843305bc10c4247864207aa113c19d03cd06ce0cb81e681eb03d40d941f7855a086a0ddc43106fd035e6a28d7b046a353a04dc5050a2a0f0a043c60f030900f616b802b007a123c047403da20200ac01e86d1090e023a01ed101007a00ac047847b0686014e07c81111eb100f601582a9002a1234047402b9af2000e00187ad08260e2c1f2802b1aae1c54797828d1aea0a2c19a8cf6800700ac69f80031ad200f408f8576805f0c543ad40038006035c0018253000600bc13d8d73005a1cc46bc870b1aed00be04387cb083a00bc2088003005634fc1f28d5717ce335c11381bb01c2345c0c58c7b00a60e3c67b4087805e0f946ab809b087a335c04c825904aa190c19880871ae9026e04d8d72805f000c0158d3f0242091c63d802f04ba35cc2f482110f5a104c04dc3e51aae40640fb809b066233dc1478d6084bb000c0908c7b07ca00ac69f8d5704f6335c0298cf70516352c26b82931ae9000e01583e50552000c04885f9056a091c1f2802b0122335c6b883e51aae00ac04c8d3f0bc600d410887ad082603dc12e86390cd50ad60018cd700560f940488d71055200540498d3f0bc62f945f3841108720e8415a8d790eb60a6c378812905b60de40158d3f006a0f946ab809901b600b481d83511f4a084216dc3e51aae35840eb82498662036a001cd710552005404983e517ca2f9c025827b1ae61a746ba8d79000602e421d842b056a1d6c14d87430e8e1d142b4830d026e080401381298562017c10d4003855209ec6b980151ae21a746ba812900962114123808707ca00ac69f8d570662000c3988d770dd201d2123c02b1a7e0b6c16c8d771d0e345a001c35b0fba1f6c72c841300064132094c3e5005634fc6ab85fd1aee1cc416d82911ac20cc41ad87dd0fb63964209811f0007000c87240938c460e2a024c2b1043500ae1f28d5717ca2f9c13b827919ae35cc0158249008601246b885f51606091c34d82eb1ad2024c0c2860f0c2204a4389805f011a023a175c18b05d5091e0248d71002a035e35f8d78809300ac12480e104f235cc13b8cd707ca355c1f38d690126188c32f402b98f609e46b9827719ae0f946ab824707ce35a417380d701260f2468b80e1037601dc024832d00550f9e12383e51aae09e46b9863d04ee335c02886011cd23ff41708d17108e357206bcd7118f6035c6b443e584e20a1c1548d731aea0054094869d0e2a35c21c7c2330516352a029c0cd01e6)))) (q (q (q (ReplayFast.packedGroup 6 0x34025804501460a2c140809101a6043c002842301c201cc03b83a1037e004c1b78f95064208ba087c48d074206fc08940d3801e023c05180c301a503c6162800481a7012c140804505160a2407a800d0552005407080d3000a01cc03b842306b206fc19880db068203c480f832120620dba078c29b03ee0c0c11740d3891a121c24783a10da1028e02282a9002a030c047800f01c2028c1d0848d1d59028e011800f011e030c05180e1008a012c06980e9829a0012069c2a9002a12340898389037e117414282b281470aa400a80c3011e003c01180e1008a050c2468487091e0e840898111043604343684095864e0f12049c5310e2a27f2027c61503ed003e007838a8063043c143833101a5003e0078093012a028c2d683bf0776008c14680ba801f024c04a81c9002a028c2d6800f077e0eec0118147012a003c04981c9002a0efc1448281009e157c2b0815900620d1c124404f812a028c2d682890046003c14080910096097c118804f012616441ba82ff066e0cac38787070a3201a40748fa305e9028e0078093012a072400a83bf06ea0eec17f802301e20e2c097802105160a241408021046216440e3812b04420cdc00980a30e3615146ff833b1e061cc42568274825f0a3401040f18716153c04982ff012a16cc02781cb0776008c097400f809e024c04a81cb0776008c00780c301c203c42d6812f824e047411f40f18046024c06180e104e2003c2b0855f077e0eec07b80bb01b60a241a3400f81860f8404a85f9009e024c0e481cb00f2070c1df837507760bfc01181c50cd63e543238319024e03c40708591025e0694006800f002203bc098851906161c1c117802082630aac0be8371054504be07085911fb21c1c28c82ab017503a603483110269028e18287050a31013e04980a307760bfc01180e90346013c182833d00b5013e051809307760bfc07481a302e202540e483bf0386013c0e580790b22008c02d83270a8a347c2d282c306a6071439685d31e42027c04840e9812a024c1dd81c30146013c2c8837500463a1c0cd821f00b61c1c578404f899e1324614804f02be0b3402d40a38126025406180e1077e0eec01185ad01463144603819701d1028e04a85ad0186024c2c883bf06ea0eec17f80230146038401083370322405400c82810512088419382c6814702542d680c301c2024c0e48015038616441df83750776008c0168f210042071c398828d21ee1b2c6ff409f8096302c04f80a28257378c6f3869d1bc9025604a838a81e317e409540d382f6321c0d38d90812b034c04983bf0776008c04a808f03da02ea069c093077e0eec01180950176008c0478093077e0eec04a80210d8603c427f837501a60a440b4870721ee079a078c28501da07c421884330121034e04983bf0776008c04a80210d86034c1c1875a81a7024c1df83bb0046025404780210d860dd41518e1f03fe098406981f10742009c160806c81a7039c3ad40958462023c049837505fe07f4154828b051a0a0414480f1012a034c0f381258b2e0f440b691070ace146419d82a50441034e1ba81d906e615941d0846503e10256011809305fe0eec1ba83bf011e0aa400a828905020a3414580d303da0c340928131012a04bc63e40958c420252098c1ed18e204be0398295076a0c240718228812b08e46358c63190231d401c82d9012904960d18305046e016a078c0930776023c06980f1185207b408ec28b051205a2074c23901d22de2078c08f01260efc1dd802303ce2fa45bd8239179903a616c805a81a7023c0d9809300460eec1df804f01760dd417f828105120c3409980d305c6055a069c21f0642382c193818d00ea189c16785188177350409886ba8127024c09280930176008c0f680f101d2054c1d783b30866172c069809081d303a404980bb03da079c011804b023a10c42128091038a0aa41418285018600541dc80e101ce078c311807702c20be4653411d81760552078c0bb01e20ea40aa40f1817605540a98093017607b40118433012207fc069c2a9050a034a074c0930176089a069c3b9050606aa049c18f0046024c078804b01a603a2078c153012204742198c0a81d3024c05d80230096024421881888127071404982a9002a00440a984cf003202ec0118281050a0a1c04780c3079e0ee4070808d084a3ccc2c981e3028e1454289824a81270aa404980450096036c05d8015011e0f3c1dc84250756030c141828501c2078c0d48077030a0f62049c0bb055203a40498425031103a605d818f055207fc01381b905820a6404783cf077203a484c4093825e008c0788075037606dc04983e683770e641ca418f831e023a0dbc0f100ea06dc2f98ee30e1642541d940f1806603c417a831b21120cfc16585690b8e10bc1bf41b78e1e0d6a0c7c2a9001e054c05d8023036e0f3a097c12f0046013c0a9818f036f10cc1308090831f02ec1548189879e023a097c04f02a602ec011808f02aa10cc212809103fe030c1408285050e0aa407080150772188c2c981df218a078c0e68f33025e0234289824b1a81055615483ce82a717e40dd40c58c460e9205dc2d7005a008c05d843108660312078c6e9074502ee04780bb009600b423380230726030c070862300ee00ec3f6884b0d56195c06240bb805a008c1bf85f901760316048834f04b9) (ReplayFast.packedGroup 6 0x512000c0010072023c06182a9000e00bc142803b01f2160c07f83c70046005400780e1001a024404e80410e2a0bb2006c039011e030c154802f000200ec07c8015009e11ec0f2802d06d20f540068355069e01d406d8367054d0036061800d000e00bc0008591011e0aa401c803b078e0da407c8015009e11ec0f283d50b0603fc1788069005a043400781f706d60d541a7807501b61c3c1264069863a0e340858267033d013e0618039011e0aa4006802f000200ec1e3804f033a042a027c02301860384003800f01d1010602e84f303c203ba01dc015019a0e4c070848d107a1e0c03b86230fda00ea01cc001005e0a14006800f004600e41bf83af0bf217f410a8091020e083201cc001005e0a14003800d0552030c047800f004600e40868591002a03840898041028601740448f6d012241d410a8581079a078405280ee8083005408980e1063a03a201cc02f050a0034154808f001e008c072811108ba302c159400185520054047800f00021234243847b091e1b441cb83428003000438a800f005e0a14147808f0072010403380db02a2013c003800d0186008c2ca80e103da079c0a181cf071e1bc41e54067a05a07b2027c039005e0a1414782a9002a003c2fc85f30096127406d403985521d6c000c02f050a0a3c003800f0046367c6dc8df91bc208846e78e0d0f8e39640008df50e2237ec08f8039006a35e469a825119d90106007802a807f367c6dc82351be900be01782a9002a023c007803f001e023c0178041044e00aa020c00f0082001c0618023009d01860f6802a809f00140a680e0808300bc1548015011e003c01fc48d08f6123c0df8342805f00fc00382a9002a030c047800f00460184070804f04f6061c0208d99005e03a2020c023001e030c003803f01c203a40308007009e09bc151837701b6030c00780e10552005401f802304f6061c047802f1a1237bc6e48df1066a0ccc3e38dd50696396402081f31a5d00be2f9831d02423fb403d8185137a00ba027c0c3001e038401f8591000e0aa4047806900d6013c6808233046a00140338d0880d70aa46708233046a0014674806783160c740908fed0e2239fc03d404f80d2030c007803f000e0034047802301e6001401581e100f60224086831d01c21644154801500ce013a034c0c3001e038401f8591000e00341548015011e008c67f8cdf01e6001401581e100f602240868069009d019e0358c4b00cd01ae11a8c0d00cd01a660180678e0e017a030c08f001e00fc016835500b6049c015405580be016c044404f909e367c6dc8df913fa3fb411a86b700fa37ba01fc00705520054047800f091a06fc01f804f0546005c00a847b06ee0df41c180db03d60894179404f801e0aa400a808f091a06fc00681ff04c209c4141826f009e387c10e83ed0225013e01f82a9002a023c246800f037e005a01fc00f05520054047848d037e11ec2c8800703ca044c1b48583078e0b44104803f04c60714138828304de036c22383610aba03d41c682f1033d00fe104801508f60a8c07b80db06f20dc417985b503d5001e00383e0802f12340d88112800f0a2c00782a9002a023c003848d037e0a0414481fd001a030c7e580170b86173430a861b045a1864027829d016e0b941a3856314b202a40b583810225005e14482810516003c1548015011e001c24681bf08f607f400680c3002e00fc02785f303de11a41a3879f05e6082414e85b5045607aa027c29b043500fe24681fd056200a414e845506d2044a00bc34103fa018405b82e5071a406c14e8171062629641a3400785020a240fe800d05520054061808f001e001c13d8017048201841ef83d3063a0e3402580db08060d0414e83470abe013c80d803f00a9013e08b82048097376c1988dcb1b921a746e6401787c2003c002800704f60a04144800d01860d04025801706d202e4134802d009e2ecc15c802e809f0a2414083410806001c13d81fd001a0aa400781ef0236002c0ee824f00d601a43678fb10a32050415240178516003c0038005009606fc14082891f96100c13d81fd001a023c0538017108a132416a804f03de195404f4017800e0a0400680c3011e170c605802d002e08bc04282bc8097030c08a808e800f0a04145800d0186023c0078023012217e4003837f08c20f7c051400780460a0404885f905120a2c0fe800d0552030c047800f0096019c42284c909b603c403880db01a6001a078c28105120a2c047806100d608ac07a821b01e2036c201824480cf008c04885f903fa003c1ce842907aa034c07a80f101b60d040c1813300ce08b40ee86cf049a057a033c29d00cd034e05b81950055012e145800f037e008c14080910bf207f400680c3011e012c21c842907aa028c03082e5071a094c06985590ab6403486b40d3816e01840fe80d3045e07740b8903281a718640cf802a815307f41298403053a0a7c054818102d60812051c3d505020a2414581fd05520054061808f01ea0014078842301b607e4070802d00e60d5402d836e8097003c0118281012217e400680c3108a028c02580e081470034011828101220a240fe82a900c200b418780718bf2211426484031f960a747fc404b89a20a04144828b011e03d400280f100e2108c12d835900e6095c3e3878d02fe0522006c2a9002a030c047800f0046)) (q (ReplayFast.packedGroup 6 0x30c14680e1008e002c021808d0189010e0088019006a14cc35a802f033a086a005c277003200d4008858300860a4c14680c301c2011c1ee827b0a0e185c09e800b071a0a5c00980a8801702e405f802f002200c41fd83690015011e00886b507ba00bc047816f033a01b406282b08087006401a83dd017e0ca402180e0806b0064013802d008e0d3c01a40478032009c02380b9017e03dc04a80870581009e1ee85830022009c0474047851600641ee827b04ee00bc00880c30526038408282ec80330b5c137827b04ee02fc0178011011e030c070804307ee018402381e7009a0064067828d007d00661e9816d005e0044047901100ce0e0c0258151051a0a4c019814307a20e342aa8018809b023c016802f00220fa406c9010808f004404780bf0186038402183f70055010e0618011011e101c075803b091a0234756403b8022014a017c7150072004404783c90022024a013c12704a9008602780888037004400d808e802f023c24680110b2a025c02180c105d61a5c100806900820fdc2b0856500aa03fc08680170e8a086405183810742110a00dc1ed007900660088565052e09ec2214015821a0f0a008c03b0022030c0708437086a02ac05f80b908ce023c1378277005a00542c881c307ba14cc0178019003600840fe8027099e05ac891814e8037030c00880bf011e00540e18467086a00ec137827709260f7405c80ab086e00b4017801901de0d3c04c40199fee03843118077005a02ac00c801b008e0334056806501fa1e2442986ab0e621c54387826a808f3fdc070862300ee00b405580470042088c11d87c110961aac39887150e1e32fa023c0e101560f7c010c62300ee040c3c287890fce214c010402f81c2188c03b84670b5a040c07987850f1202341ef87e710a60174010c6a90cee0a8c1ae8386802b0b5c01080c3002202fc0478015011a01bc07080ab08ce188c07490c50cee083c35440158042004413b826f0076030c21b8427086a02fc05c808f002a0f041e98081073e00bc0fe82890176009c0f684cf02d60c3409b80d317f20462017c39f01020c1c037802d01c202ac233802f009a011c0818bd1061a064c01381730f021e1409b882b01a63e1c0de8343210614fa026c08108b100be02681ed020600d43c2802e809b0a4408180d70f0a06f401782eb20210086008827704de00ec06180e1086e109c21a80bf0172003c047804d002a0f041e9805f00420c7c06480f1029607b401a8051056d03c611f83d302ba052c0f6870906d90326144861504420c0c117816f017607b45fc821f17ee0fca05dc28905160a3408e80f0804300841d3828900520c0c110405fa022155c38a870f07a60e9c15882ad0a0e1bc4070849f0c060c8406481391a4e02ea026c02d01c201dc16b862301d203cc80880e703da03d201dc011018610dc007808f082209dc01d81c303ce017c6a48d811ade17a47a782cd0099017e01d829b0022023c0e181e70186038413b826f05ae02fc00790110aae1bc438a80f9048202245e8805e81f3038405d83a7051a0a2c144802903aa0c3201dc0110186038401682d7086e023c311807700f600ec24981e7190a03d663e870b0cc100ee03d80e100ee188c07480f30b5a00ea079c077214a1c44270402f865a00ba06dc69b0969019e03380da81e31a6c09240e98d360ee2072c69b03e101fe196869b00fd034e34d8264818303ec06d40bd85b6036a00ac317002902de15d80da81631a6c05840b38632036a054c69b0259029e23480da814b042406d40a383ae036a050d0b501b5002e00580da813f1a6c1f2409d865a09ca04cc7c501b5025e81680da812b3c0c06d4087a0d2036a042c44b01b501f634d8f9480e31a6c324406b97f6036a034cfcb01b501560da80da80871cac06d4041868e036a01bc34901b500d61bb80da806716545c2401180220ec401983e3012100ce008821701a100be016882b1f0e122a008c033005e003c04784110552030c0708035051e0a141458293008212741868037054a10141c2872704f20c6c165801900221c5419380890175010601a8285051e0aa4019802f001e10443ad80379ade33746b38d59006e0cc404c8040806b0aa401780350eb600cc007841107c235bc66e8cfd065a071401b80971ab2010627180b2806b00cc06180e107c20de415780fb038a1cac834849d068e0ce4146813f089a1b3415f8075046e1c541958199017500ce01682bd005e0144047402f8186023c62d801501c2070c03b80350b0616440078411007201042d685a9024e2e4c8528c61005e021c0c281cf02f2074430a8c6902b602f40198c8e80830054070862300ee14c42d9803b8e2a31f201cc0a1005900d60e18583011e00d4061803900f500d601d803500820ca42c88c5b07aa169c027802d0cae005424981c30b06119c04780e10c461aac42488510c0a1ffc009804308e61474190808d10be1e441918300809f006c0604043805a0bcc1918246808300ec13c8035099a133c0cc832700b60c8416381228077023c2c881c30b06003c224855d006a030c29984090a7a10140fa82f100be02340218095012100e60ce8ff6806b070c04780c300f500ce04b803501661ddc3ba8e590826130c10885b90bd209646568271193900be7cd8184801b00cc16683250e0e1c5c02a40078046) (ReplayFast.packedGroup 5 0x58c0b2832f06ba192c1b1829b0dea097400585188053000c011802b00a6029407387bd013a00a406382288053000c11280510941000e02d80c301c2012c027800303ce06740d0832100ae137410d83fb005204a40a140038096013c030800300a6018c29f80a501ce1ef402e40638096013c00180530612030c070816506ae30e416486f10141018602d804b009e06bc190864d0056000402b8081010605cc29f90530b6a06b4164825d0179016e06180e100be012c027802b00a6164c000831f060e1c54388870917ee32146c280730612016c0cd82dd1a39017e01c81e680bb0b24112864c80af0004029800f02220eb202ac0db05ad0006000815480a70b5c00080e480a301fc16b404f81620b5a026c51105ad012e00086d080931a2c16b40478002027c16b40438d5a0b5a01fc37b05ad00f607182d6807743d416b403585ae000403e403180e20b5a017c2d700024012013c65b05ad0096000834c8047123c16b40218c460b5a00fc6ab05ad006e00081e8803300040e940178002090a008c00105ae00440898039024e039c00082d7091a121c23381e9007200440938113022200b413f801f0485004616b8001090e119c247848d02261b440888255005a15441a782a10109000e0f380030079002e2af85610081001e1a780b48003004400580070036005c00886b5033a006400d80170a660b5c005802f00220fec0fb80350086000401183a1050e0244061828d01b6038401880bc8033006c00b80110d6a0b5c017808f003203141c540198036004400c8017802e009c00dc0170042006a011c2910001008600b82d70022023c011802500c20e6c010402385ae4044378802300160044000863b0ea1008e34b8021802e0b5c008808f07ee018200bc2d7005e00440478597007e011c01180010526030c143828d052203840b4801720221bc407380970d260fdc018800300c600aa00bc0470046002c00082870122030c0708291051a00fc16b802f00220c540f085ab009200ec01081f7028600c400b80da8043011c01f82d700220c5406180e103c201241d085ab0046002c000828701220f541d88293052205a42cb8021011d0126017808f00f60312023c011001618ec07b80a6807f002c01f8011000d00fe0058011005a00fc00082e70c7609c41a780b2807f00bc008808f05ae030c14680e107d200fc01d805707ed010e0178011009100d60178011021a032a012c747202100660ce86b48017004413b827b04de00641ee80350d6a002c061800101c2009414b80470512010a023c0f70081010e0178011033a0bb2005c291011e004400c803505261ad41ee80bf005e))) (q (q (ReplayFast.packedGroup 4 0x40088019002600a400f88530fd60e1c1ae884b0f8221443c3802d057a03dc011832501c201cc7c08009047608f408180cd0446080c055825d01220a8c01a80d500a9008e01682bd064a008a014c02d008e009c13f80168047004401682bd01ee008c2b285630cae007c42987eb04ba0e1c1ae8040804700640708073002203dc12e85650ac600dc02082e106ba02441c380ab0a950066012801101ee00b4013801f1092181400184a1064608a41aa80b500e9000e009800180be000c011802b00a600040888029003205b407681c103b6159402c401980520c8400c8003007a005c0018019007a022c011802b000200a41e9805302220134412804311f600cc15a803f000500ce2678032808719dc34b911d05a500ce02688310fd605ac01982fb070d006600180230056000401483d300a604442c9801901ba013441887eb0f12010c0378083010202bc08080ab019a094c41083bd070e0d741af84c104ba028c32540438006006401fc04d10562134011802b000200a41e980530222003c1d3861f0086009c01640298186000c011802b01c200a401f803d003211b41da403f8002014c088800300961a5c027803f0092033419784650ac640fa027c22901ee05d2025c0030096128406f83b48097000402981110b26000c0118049018e) (ReplayFast.packedGroup 3 0x4c00e831b05a500160708073000e0344000801306360b4c002801d0a1e147c09d846f0601001600380010026038406880090c3e0c6c169816700220d741b2864b000a003c5bf83010a3e0fd4066806b012a16b42a2400581c2034418d8073002200140008531000e004c16980d106ba02142d783650c96097405b800b068a059c00480210c3e00447ed800d08de0114180809b0a3e025406683f4800f034401680010a62002430f827f000e00ec1a7801706ba021c06180e100420c6c0f584c100f205da00bc02d01a21c7c17b807304f9001e13f8007002d006621687330e3a029a004c02d057a002407b80b48013)) (q (ReplayFast.packedGroup 2 0xb4004800100420bdc15e40018002004400480050006128401280270076081c298861f00f2044410d8015008a001c6278df706aa003403a40078bf200c40178390800b0344192802d069e038401680010026001c00d857b008e034400286d50dd20c0428f800b016a0b4c17d91310c9600643ca400b8002) (ReplayFast.packedGroup 0 0x8f0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25636 : (runProg 6 (evenMask 217) (s25636,get4 s25636 0) p25636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h88 h92 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4985,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1888,Z6320,Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z7850 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,Z3988,Z176,Z176⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z5137 u78 78),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2062,(R Z6776 u16 16),Z2062,Z2062⟩,Z2795⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4224,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u92 Z1387 92),(R Z5435 u22 22),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2228 107),Z7089,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4713 u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1617,Z5976,Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R (R Z7394 u16 16) u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z933,(R Z5060 u78 78),Z933,Z933⟩,⟨Z1965,Z6442,Z1965,Z1965⟩,Z2641⟩,⟨⟨(R u65 Z226 65),(R Z4064 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1194 87),(R Z5167 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,Z6813,Z2084,Z2084⟩,Z2846⟩,⟨⟨Z397,(R Z4356 u22 22),Z397,Z397⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5591,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u43 Z2247 43),Z7197,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u92 Z610 92),(R Z4756 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1770,Z6086,Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),Z7479,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),(R Z5083 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1990,Z6634,Z1990,Z1990⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4130 u22 22) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1299,(R Z5189 u78 78),Z1299,Z1299⟩,⟨Z2101,(R Z6877 u64 64),Z2101,Z2101⟩,(R u88 Z2885 88)⟩,⟨⟨Z475,Z4494,Z475,Z475⟩,⟨(R Z1513 u94 94),(R Z5685 u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),(R Z7302 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3238⟩,⟨⟨(R Z746 u16 16),(R Z4812 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),Z6190,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),(R Z7560 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R Z5118 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2046,(R Z6730 u64 64),Z2046,Z2046⟩,(R Z2759 u22 22)⟩,⟨⟨(R u87 Z336 87),(R Z4170 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u92 Z1335 92),Z5267,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2202,Z6953,Z2202,Z2202⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z511 u78 78),Z4602,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1575 32),(R Z5826 u126 126),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2324 109),(R Z7371 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩,⟨⟨Z810,(R Z4913 u78 78),Z810,Z810⟩,⟨Z1867,(R Z6266 u16 16),Z1867,Z1867⟩,⟨(R u49 Z2525 49),(R Z7807 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z904 u22 22),(R Z5000 u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u109 Z1924 109),Z6350,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2579 49)⟩,⟨⟨Z188,Z4008,Z188,Z188⟩,⟨(R u88 (R u87 Z1179 87) 88),(R Z5143 u78 78),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2066,Z6785,Z2066,Z2066⟩,(R u87 Z2820 87)⟩,⟨⟨(R u88 Z382 88),(R Z4246 u126 126),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u92 Z1391 92),(R (R Z5462 u22 22) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2233 107),Z7158,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4730 u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1678,Z6005,Z1678,Z1678⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7403,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3399⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R Z962 u23 23),(R Z5065 u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1975,Z6604,Z1975,Z1975⟩,(R Z2652 u60 60)⟩,⟨⟨Z244,Z4080,Z244,Z244⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z5172 u78 78),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2088,(R Z6862 u64 64),Z2088,Z2088⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z406,Z4428,Z406,Z406⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5606 u126 126),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u107 Z2270 107),(R Z7247 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z631 45),(R Z4762 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1775,(R Z6108 u16 16),Z1775,Z1775⟩,⟨Z2479,Z7483,Z2479,Z2479⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1027 88),(R (R Z5090 u22 22) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1994,(R Z6650 u64 64),Z1994,Z1994⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z298 u78 78),(R Z4142 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1305,Z5207,Z1305,Z1305⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6893,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z485,Z4520,Z485,Z485⟩,⟨(R Z1517 u94 94),(R Z5700 u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),(R (R Z7306 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3258⟩,⟨⟨Z751,(R Z4857 u126 126),Z751,Z751⟩,⟨Z1837,Z6218,Z1837,Z1837⟩,⟨(R u113 Z2509 113),Z7618,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1083 87),(R Z5122 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R Z6747 u64 64),Z2050,Z2050⟩,Z2779⟩,⟨⟨Z344,(R (R Z4181 u78 78) u126 126),Z344,Z344⟩,⟨Z1342,(R Z5301 u126 126),Z1342,Z1342⟩,⟨Z2206,Z7022,Z2206,Z2206⟩,(R u124 Z2988 124)⟩,⟨⟨(R u43 Z531 43),Z4620,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u32 Z1582 32),(R Z5855 u126 126),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2328 109),(R Z7377 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325⟩,⟨⟨(R Z825 u78 78),(R Z4917 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1875,(R Z6274 u16 16),Z1875,Z1875⟩,⟨(R u49 Z2529 49),Z7819,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z908 u22 22),(R Z5034 u126 126),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1943,(R Z6398 u64 64),Z1943,Z1943⟩,(R u113 Z2603 113)⟩,⟨⟨Z192,Z4036,Z192,Z192⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5158 u78 78),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2076,Z6793,Z2076,Z2076⟩,(R u87 Z2828 87)⟩,⟨⟨(R u88 Z387 88),Z4272,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1400,(R (R Z5479 u22 22) u126 126),Z1400,Z1400⟩,⟨(R u107 Z2237 107),(R Z7169 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u92 Z597 92),(R Z4736 u22 22),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6012,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7418,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R Z5069 u78 78),Z989,Z989⟩,⟨Z1981,Z6614,Z1981,Z1981⟩,(R u124 Z2668 124)⟩,⟨⟨(R Z268 u22 22),Z4102,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1254,(R Z5177 u78 78),Z1254,Z1254⟩,⟨Z2092,Z6869,Z2092,Z2092⟩,Z2872⟩,⟨⟨(R u65 Z437 65),(R Z4462 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1468 30),(R Z5641 u126 126),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7279,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u109 Z659 109),(R Z4767 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1780,Z6128,Z1780,Z1780⟩,⟨Z2483,Z7541,Z2483,Z2483⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u88 Z1032 88) 92),(R (R Z5095 u22 22) u78 78),(R u92 (R u88 Z1032 88) 92),(R u92 (R u88 Z1032 88) 92)⟩,⟨Z2012,(R Z6686 u64 64),Z2012,Z2012⟩,(R u113 Z2720 113)⟩,⟨⟨Z315,(R Z4156 u78 78),Z315,Z315⟩,⟨(R u30 Z1313 30),Z5235,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2155,(R Z6917 u16 16),Z2155,Z2155⟩,(R u113 Z2937 113)⟩,⟨⟨Z500,(R Z4545 u126 126),Z500,Z500⟩,⟨(R u30 Z1529 30),(R Z5730 u126 126),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2315 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩,⟨⟨Z756,(R Z4896 u126 126),Z756,Z756⟩,⟨Z1856,(R Z6238 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2513 113),(R Z7629 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3557⟩⟩,⟨⟨⟨Z153,Z3884,Z153,Z153⟩,⟨(R u88 Z1125 88),(R Z5127 u78 78),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2054,(R Z6764 u16 16),Z2054,Z2054⟩,(R Z2784 u126 126)⟩,⟨⟨Z353,(R Z4188 u78 78),Z353,Z353⟩,⟨(R u92 Z1349 92),(R (R Z5325 u22 22) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2218 43),Z7047,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R u107 Z548 107),(R Z4644 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1609 87),(R Z5868 u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2332 45),(R Z7383 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3341⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4924,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1879,(R Z6284 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2549 113),Z7834,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z5052 u126 126),Z929,Z929⟩,⟨Z1959,Z6426,Z1959,Z1959⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z200 1),(R Z4044 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),(R (R Z5163 u78 78) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,Z6803,Z2080,Z2080⟩,Z2834⟩,⟨⟨Z392,Z4312,Z392,Z392⟩,⟨(R u92 Z1442 92),(R (R Z5497 u22 22) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2241 107),(R Z7185 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u92 Z605 92),(R Z4751 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1755,(R Z6038 u16 16),Z1755,Z1755⟩,⟨Z2435,Z7474,Z2435,Z2435⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5075 u78 78),Z1005,Z1005⟩,⟨Z1986,Z6624,Z1986,Z1986⟩,Z2681⟩,⟨⟨Z283,Z4120,Z283,Z283⟩,⟨Z1286,(R Z5183 u78 78),Z1286,Z1286⟩,⟨Z2097,(R Z6873 u64 64),Z2097,Z2097⟩,Z2880⟩,⟨⟨Z455,Z4472,Z455,Z455⟩,⟨Z1504,(R Z5661 u126 126),Z1504,Z1504⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7291 u64 64),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z665 u78 78),Z4795,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1789 43),(R Z6170 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),(R Z7556 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5100 u22 22) u78 78) u126 126),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2021,(R Z6710 u64 64),Z2021,Z2021⟩,Z2746⟩,⟨⟨(R u87 Z329 87),(R Z4165 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u30 Z1324 30),Z5253,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2178,(R Z6927 u16 16),Z2178,Z2178⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z507 u78 78),Z4552,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1538 30),(R Z5748 u126 126),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u109 Z2320 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3307 124)⟩,⟨⟨Z774,(R (R Z4906 u22 22) u78 78),Z774,Z774⟩,⟨Z1862,(R Z6250 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2520 113),(R Z7802 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3578⟩⟩,⟨⟨⟨Z161,Z3976,Z161,Z161⟩,⟨(R u88 Z1134 88),(R Z5132 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2058,(R Z6772 u16 16),Z2058,Z2058⟩,Z2789⟩,⟨⟨Z366,Z4206,Z366,Z366⟩,⟨Z1371,Z5372,Z1371,Z1371⟩,⟨(R u43 Z2224 43),(R Z7064 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z557 107),(R Z4688 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1613 87),Z5962,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2336 45),(R (R Z7387 u16 16) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4950 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1884,(R (R Z6292 u16 16) u64 64),Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z7841 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R Z4989 u126 126),Z883,Z883⟩,⟨Z1889,Z6326,Z1889,Z1889⟩,⟨Z2574,(R Z7851 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z182,(R Z3992 u22 22),Z182,Z182⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5139 u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2063,(R Z6777 u16 16),Z2063,Z2063⟩,Z2815⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4232,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u92 Z1388 92),(R (R Z5441 u22 22) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2229 107),Z7101,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z587 u16 16),(R Z4715 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),Z5978,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2357 109),(R (R Z7396 u16 16) u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R Z5061 u78 78),Z936,Z936⟩,⟨Z1967,(R Z6446 u64 64),Z1967,Z1967⟩,Z2647⟩,⟨⟨(R u65 Z227 65),Z4072,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1200 87),(R Z5168 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2085,Z6833,Z2085,Z2085⟩,Z2852⟩,⟨⟨(R u88 Z398 88),(R (R Z4362 u22 22) u126 126),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u92 Z1453 92),Z5592,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u43 Z2249 43),Z7200,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3119 45)⟩,⟨⟨Z613,(R Z4757 u78 78),Z613,Z613⟩,⟨Z1771,Z6094,Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),Z7480,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1023 92),(R (R Z5086 u78 78) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1991,Z6638,Z1991,Z1991⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z295 u78 78),(R (R Z4132 u22 22) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1301,(R (R Z5192 u78 78) u126 126),Z1301,Z1301⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u88 Z2886 88)⟩,⟨⟨Z478,(R Z4506 u126 126),Z478,Z478⟩,⟨(R Z1514 u94 94),(R Z5691 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),(R Z7303 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3239⟩,⟨⟨(R Z747 u16 16),Z4826,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),Z6202,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R Z7563 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R Z5119 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2047,(R Z6732 u16 16),Z2047,Z2047⟩,Z2764⟩,⟨⟨(R u87 Z340 87),(R Z4172 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u92 Z1336 92),(R Z5283 u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2203,Z6965,Z2203,Z2203⟩,(R u124 Z2976 124)⟩,⟨⟨Z512,Z4608,Z512,Z512⟩,⟨(R u32 Z1576 32),(R Z5830 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2325 109),(R Z7373 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩,⟨⟨Z812,(R Z4914 u78 78),Z812,Z812⟩,⟨Z1869,(R Z6268 u16 16),Z1869,Z1869⟩,⟨(R u49 Z2526 49),(R Z7811 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z905 u22 22),Z5007,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u109 Z1925 109),Z6372,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2588 49)⟩,⟨⟨Z189,Z4016,Z189,Z189⟩,⟨(R u88 (R u87 Z1180 87) 88),(R Z5144 u78 78),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2067,Z6787,Z2067,Z2067⟩,Z2821⟩,⟨⟨Z384,(R Z4247 u126 126),Z384,Z384⟩,⟨(R u92 Z1393 92),(R Z5463 u22 22),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2234 107),Z7159,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3089 124)⟩,⟨⟨Z593,(R Z4732 u126 126),Z593,Z593⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6006,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7405,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z979 87),(R Z5066 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1976,Z6606,Z1976,Z1976⟩,(R u124 Z2659 124)⟩,⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5173 u78 78),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2089,Z6863,Z2089,Z2089⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4440,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5623 u126 126),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7271 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z633 45),(R Z4763 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1776,Z6112,Z1776,Z1776⟩,⟨Z2480,(R Z7485 u64 64),Z2480,Z2480⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),(R (R Z5091 u22 22) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1995,Z6654,Z1995,Z1995⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z299 u78 78),(R Z4144 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1306,(R Z5211 u22 22),Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6898,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z488,Z4524,Z488,Z488⟩,⟨(R u32 (R u30 Z1520 30) 32),(R Z5703 u126 126),(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨(R u45 Z2312 45),(R Z7314 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z752,(R Z4881 u126 126),Z752,Z752⟩,⟨Z1849,(R Z6230 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2510 113),Z7619,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,(R Z5123 u78 78),Z1093,Z1093⟩,⟨Z2051,(R Z6748 u16 16),Z2051,Z2051⟩,(R Z2781 u126 126)⟩,⟨⟨(R u87 Z345 87),(R (R Z4182 u78 78) u126 126),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1343,(R Z5305 u126 126),Z1343,Z1343⟩,⟨(R u43 Z2212 43),Z7024,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u107 Z542 107),Z4624,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1584,(R Z5858 u126 126),Z1584,Z1584⟩,⟨Z2329,(R Z7379 u16 16),Z2329,Z2329⟩,Z3326⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z4919 u78 78) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1876,(R Z6276 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R Z7822 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z920,(R Z5040 u126 126),Z920,Z920⟩,⟨Z1953,Z6406,Z1953,Z1953⟩,(R u113 Z2604 113)⟩,⟨⟨Z193,(R Z4041 u126 126),Z193,Z193⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5159 u78 78),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2077,Z6798,Z2077,Z2077⟩,(R u87 Z2831 87)⟩,⟨⟨Z388,Z4280,Z388,Z388⟩,⟨Z1401,(R (R Z5486 u22 22) u126 126),Z1401,Z1401⟩,⟨(R u107 Z2238 107),(R Z7173 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u92 Z599 92),Z4738,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1731,(R Z6026 u64 64),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7442,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R (R Z5071 u78 78) u126 126),Z992,Z992⟩,⟨Z1982,Z6616,Z1982,Z1982⟩,(R u124 Z2671 124)⟩,⟨⟨(R Z272 u22 22),Z4108,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1276,(R Z5179 u78 78),Z1276,Z1276⟩,⟨Z2093,Z6870,Z2093,Z2093⟩,Z2874⟩,⟨⟨(R u65 Z440 65),(R Z4463 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1471 30),(R Z5645 u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2275 107),Z7280,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z660 109),Z4771,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1781,Z6140,Z1781,Z1781⟩,⟨Z2484,Z7552,Z2484,Z2484⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,⟨(R u92 (R u88 Z1033 88) 92),(R (R Z5096 u22 22) u78 78),(R u92 (R u88 Z1033 88) 92),(R u92 (R u88 Z1033 88) 92)⟩,⟨Z2017,Z6694,Z2017,Z2017⟩,(R u113 Z2726 113)⟩,⟨⟨Z318,(R Z4160 u78 78),Z318,Z318⟩,⟨(R u30 Z1314 30),(R Z5245 u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2175,(R Z6918 u16 16),Z2175,Z2175⟩,Z2942⟩,⟨⟨Z501,(R Z4546 u126 126),Z501,Z501⟩,⟨(R u32 (R u30 Z1531 30) 32),(R Z5736 u126 126),(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨(R u109 Z2316 109),(R Z7321 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z758,(R Z4903 u126 126),Z758,Z758⟩,⟨Z1858,(R Z6240 u16 16),Z1858,Z1858⟩,⟨(R u113 Z2515 113),(R Z7711 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1127,(R Z5129 u78 78),Z1127,Z1127⟩,⟨Z2055,(R Z6765 u16 16),Z2055,Z2055⟩,(R Z2785 u126 126)⟩,⟨⟨Z354,Z4190,Z354,Z354⟩,⟨Z1353,Z5345,Z1353,Z1353⟩,⟨(R u43 Z2221 43),(R Z7060 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u107 Z551 107),Z4648,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1610,(R Z5871 u126 126),Z1610,Z1610⟩,⟨(R u45 Z2333 45),(R Z7384 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4925,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1880,(R Z6286 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z7835,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z930,(R Z5056 u126 126),Z930,Z930⟩,⟨Z1962,Z6430,Z1962,Z1962⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),(R Z5164 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,(R Z6805 u64 64),Z2081,Z2081⟩,Z2840⟩,⟨⟨(R u88 Z393 88),(R Z4324 u22 22),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5501 u22 22) u126 126),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u43 Z2243 43),(R Z7186 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u92 Z607 92),(R Z4752 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1756,(R Z6040 u16 16),Z1756,Z1756⟩,⟨(R Z2456 u64 64),Z7475,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z5076 u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1987,(R Z6625 u64 64),Z1987,Z1987⟩,(R u49 Z2682 49)⟩,⟨⟨Z286,(R Z4122 u78 78),Z286,Z286⟩,⟨Z1287,(R (R Z5185 u78 78) u126 126),Z1287,Z1287⟩,⟨Z2098,Z6874,Z2098,Z2098⟩,(R u88 Z2881 88)⟩,⟨⟨Z459,Z4480,Z459,Z459⟩,⟨Z1505,Z5662,Z1505,Z1505⟩,⟨(R u45 Z2299 45),(R Z7292 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u30 Z688 30),(R Z4801 u22 22),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u43 Z1802 43),(R Z6172 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2492 49),Z7557,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1067 u22 22),(R (R Z5101 u22 22) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2022,(R Z6715 u16 16),Z2022,Z2022⟩,Z2748⟩,⟨⟨(R u87 Z332 87),(R Z4166 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u30 Z1325 30),(R Z5256 u126 126),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2196,(R Z6928 u16 16),Z2196,Z2196⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z508 u78 78),Z4592,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 (R Z1544 u22 22) 30),(R Z5752 u126 126),(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u109 Z2321 109),(R Z7345 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨Z775,(R Z4908 u78 78),Z775,Z775⟩,⟨Z1863,(R Z6252 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2521 113),Z7803,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3598⟩⟩,⟨⟨⟨Z164,(R Z3978 u78 78),Z164,Z164⟩,⟨(R u88 Z1137 88),(R Z5133 u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2059,(R Z6773 u16 16),Z2059,Z2059⟩,Z2790⟩,⟨⟨(R Z375 u16 16),Z4208,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1383 u28 28),(R Z5395 u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2225 43),(R Z7066 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z558 107),Z4692,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1614,(R Z5966 u16 16),Z1614,Z1614⟩,⟨(R u45 Z2337 45),(R Z7389 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3380⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4959 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R Z7842 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3672,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z4991,Z898,Z898⟩,⟨(R u45 Z1892 45),Z6332,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R Z7852 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z185,Z4000,Z185,Z185⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5140 u78 78),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2064,(R (R Z6778 u16 16) u64 64),Z2064,Z2064⟩,(R u87 Z2817 87)⟩,⟨⟨Z380,Z4240,Z380,Z380⟩,⟨(R u92 Z1389 92),(R Z5446 u22 22),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2230 107),Z7146,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4716 u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1621 u96 96),Z6000,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2360 109),(R (R Z7397 u16 16) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z958 u23 23),(R Z5062 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1970,Z6502,Z1970,Z1970⟩,(R Z2650 u60 60)⟩,⟨⟨(R u65 Z231 65),Z4076,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5170 u78 78) u126 126),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2086,Z6857,Z2086,Z2086⟩,(R Z2861 u64 64)⟩,⟨⟨(R u88 Z399 88),(R (R Z4364 u22 22) u126 126),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5596 u126 126),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u43 Z2251 43),(R Z7201 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3121 45)⟩,⟨⟨Z618,(R Z4759 u78 78),Z618,Z618⟩,⟨Z1772,Z6104,Z1772,Z1772⟩,⟨Z2475,Z7481,Z2475,Z2475⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1024 92),(R Z5087 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1992,Z6642,Z1992,Z1992⟩,(R u113 Z2708 113)⟩,⟨⟨Z296,(R Z4138 u78 78),Z296,Z296⟩,⟨Z1302,Z5197,Z1302,Z1302⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6883 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2887⟩,⟨⟨Z480,(R Z4508 u126 126),Z480,Z480⟩,⟨(R Z1515 u94 94),(R Z5696 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),(R Z7304 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3242⟩,⟨⟨(R Z748 u16 16),(R Z4836 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),Z6204,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),(R Z7587 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1077,(R Z5120 u78 78),Z1077,Z1077⟩,⟨Z2048,Z6740,Z2048,Z2048⟩,Z2770⟩,⟨⟨(R u87 Z342 87),(R Z4174 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u92 Z1337 92),(R Z5290 u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2204,Z7010,Z2204,Z2204⟩,(R u124 Z2986 124)⟩,⟨⟨(R u43 Z519 43),(R Z4614 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u32 Z1578 32),(R Z5837 u126 126),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2326 109),(R Z7374 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩,⟨⟨Z821,(R Z4915 u78 78),Z821,Z821⟩,⟨Z1870,(R Z6270 u16 16),Z1870,Z1870⟩,⟨(R u49 Z2527 49),(R Z7814 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u22 22),(R Z5010 u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u109 Z1931 109),Z6378,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2591 49)⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5146 u78 78) u126 126),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2068,Z6790,Z2068,Z2068⟩,(R u87 Z2822 87)⟩,⟨⟨(R u88 Z385 88),(R Z4248 u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u92 Z1394 92),(R Z5473 u22 22),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2235 107),Z7160,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u92 Z594 92),(R Z4733 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6007,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7408,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z981 87),(R Z5067 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1979,Z6610,Z1979,Z1979⟩,(R u124 Z2662 124)⟩,⟨⟨Z251,Z4092,Z251,Z251⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z5174 u78 78),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z2090,Z6865,Z2090,Z2090⟩,Z2869⟩,⟨⟨(R u1 Z423 1),Z4456,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1466,(R Z5630 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R Z7277 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z634 45),(R Z4764 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1778,Z6116,Z1778,Z1778⟩,⟨Z2481,(R Z7488 u64 64),Z2481,Z2481⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1030 92),(R (R Z5093 u22 22) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2006,Z6656,Z2006,Z2006⟩,(R u113 Z2718 113)⟩,⟨⟨Z300,(R Z4146 u78 78),Z300,Z300⟩,⟨Z1307,(R (R Z5220 u22 22) u126 126),Z1307,Z1307⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6910,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z489,Z4532,Z489,Z489⟩,⟨(R u32 (R u30 Z1522 30) 32),(R Z5707 u126 126),(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,⟨(R u109 Z2313 109),(R Z7315 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩,⟨⟨Z753,(R Z4887 u126 126),Z753,Z753⟩,⟨Z1850,(R Z6234 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2511 113),Z7620,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u88 Z1122 88),(R (R Z5125 u78 78) u126 126),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2052,Z6758,Z2052,Z2052⟩,(R Z2782 u126 126)⟩,⟨⟨(R u87 Z346 87),(R (R Z4183 u78 78) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u92 Z1347 92),(R Z5308 u126 126),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2213 43),(R Z7026 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z545 107),Z4628,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1585,(R Z5862 u126 126),Z1585,Z1585⟩,⟨(R u45 Z2330 45),(R Z7380 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4920 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1877,(R Z6278 u16 16),Z1877,Z1877⟩,⟨(R u49 Z2531 49),(R Z7829 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5045 u126 126),Z926,Z926⟩,⟨Z1955,Z6418,Z1955,Z1955⟩,(R u113 Z2605 113)⟩,⟨⟨Z194,(R Z4042 u126 126),Z194,Z194⟩,⟨(R u87 Z1185 87),(R Z5160 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2078,Z6800,Z2078,Z2078⟩,(R u87 Z2832 87)⟩,⟨⟨Z390,Z4292,Z390,Z390⟩,⟨Z1412,(R (R Z5492 u22 22) u126 126),Z1412,Z1412⟩,⟨(R u107 Z2239 107),(R Z7181 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z602,Z4739,Z602,Z602⟩,⟨Z1742,Z6032,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,(R Z5072 u78 78),Z993,Z993⟩,⟨Z1984,Z6618,Z1984,Z1984⟩,(R u124 Z2674 124)⟩,⟨⟨Z276,(R Z4114 u126 126),Z276,Z276⟩,⟨Z1279,(R (R Z5181 u78 78) u126 126),Z1279,Z1279⟩,⟨Z2094,Z6871,Z2094,Z2094⟩,(R u88 Z2875 88)⟩,⟨⟨(R u65 Z446 65),(R Z4464 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1474 30),(R Z5648 u126 126),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7282 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3211⟩,⟨⟨(R u109 Z663 109),(R Z4782 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1782,Z6142,Z1782,Z1782⟩,⟨Z2486,Z7553,Z2486,Z2486⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5097 u22 22) u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2018,(R Z6698 u64 64),Z2018,Z2018⟩,Z2731⟩,⟨⟨(R Z321 u23 23),(R Z4162 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨Z2176,(R Z6924 u16 16),Z2176,Z2176⟩,Z2946⟩,⟨⟨Z505,(R Z4547 u126 126),Z505,Z505⟩,⟨(R u32 (R u30 Z1532 30) 32),(R Z5741 u126 126),(R u32 (R u30 Z1532 30) 32),(R u32 (R u30 Z1532 30) 32)⟩,⟨(R u109 Z2317 109),(R Z7324 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z772,(R Z4904 u78 78),Z772,Z772⟩,⟨Z1859,(R Z6242 u16 16),Z1859,Z1859⟩,⟨(R u113 Z2516 113),Z7718,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3572⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1128,(R Z5130 u78 78),Z1128,Z1128⟩,⟨Z2056,(R Z6766 u16 16),Z2056,Z2056⟩,(R Z2786 u126 126)⟩,⟨⟨Z357,(R Z4196 u22 22),Z357,Z357⟩,⟨(R Z1358 u94 94),(R Z5350 u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2222 43),(R Z7061 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R u107 Z554 107),(R Z4668 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1611,Z5953,Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R Z7385 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4926,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1881,(R Z6288 u16 16),Z1881,Z1881⟩,⟨(R u113 Z2552 113),(R Z7836 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z5057 u78 78),Z931,Z931⟩,⟨Z1963,Z6434,Z1963,Z1963⟩,Z2626⟩,⟨⟨(R u65 Z221 65),(R Z4052 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1191 87),(R Z5165 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,Z6811,Z2082,Z2082⟩,Z2841⟩,⟨⟨(R u88 Z395 88),(R Z4340 u22 22),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u92 Z1447 92),(R (R Z5504 u22 22) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2244 43),(R (R Z7187 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3105⟩,⟨⟨(R u92 Z608 92),(R (R Z4753 u22 22) u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1768,Z6050,Z1768,Z1768⟩,⟨(R Z2457 u16 16),Z7476,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z5077 u78 78),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1988,(R Z6628 u64 64),Z1988,Z1988⟩,(R u49 Z2688 49)⟩,⟨⟨Z289,(R Z4124 u78 78),Z289,Z289⟩,⟨Z1292,(R Z5186 u78 78),Z1292,Z1292⟩,⟨Z2099,Z6875,Z2099,Z2099⟩,(R u88 Z2882 88)⟩,⟨⟨Z471,Z4484,Z471,Z471⟩,⟨Z1509,(R Z5678 u126 126),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R Z7293 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z4809 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),Z6174,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2493 49),Z7558,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R Z5115 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2043,Z6723,Z2043,Z2043⟩,(R Z2756 u22 22)⟩,⟨⟨(R u87 Z334 87),(R Z4167 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1326 30),Z5257,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2197,(R (R Z6931 u16 16) u64 64),Z2197,Z2197⟩,Z2971⟩,⟨⟨Z509,Z4596,Z509,Z509⟩,⟨Z1572,(R Z5809 u126 126),Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z7347 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨Z776,(R Z4909 u78 78),Z776,Z776⟩,⟨Z1864,(R Z6262 u16 16),Z1864,Z1864⟩,⟨Z2522,Z7804,Z2522,Z2522⟩,Z3601⟩⟩,⟨⟨⟨Z165,(R Z3980 u78 78),Z165,Z165⟩,⟨Z1140,(R Z5134 u78 78),Z1140,Z1140⟩,⟨Z2060,(R Z6774 u16 16),Z2060,Z2060⟩,Z2792⟩,⟨⟨(R Z376 u24 24),Z4212,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1384 u28 28),(R Z5417 u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2226 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z559,(R Z4702 u126 126),Z559,Z559⟩,⟨(R u87 Z1615 87),(R Z5968 u16 16),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2338 45),(R (R Z7391 u16 16) u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3384⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4964 u22 22) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1886,Z6298,Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z7845 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z899,Z4995,Z899,Z899⟩,⟨(R u109 Z1918 109),(R Z6346 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2576 49)⟩,⟨⟨Z187,Z4004,Z187,Z187⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z5142 u78 78),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2065,Z6780,Z2065,Z2065⟩,Z2818⟩,⟨⟨Z381,(R Z4245 u126 126),Z381,Z381⟩,⟨(R u92 Z1390 92),(R (R Z5452 u22 22) u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2232 107),(R Z7151 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4720,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R u32 (R (R (R Z1650 u16 16) u24 24) u28 28) 32) u64 64),Z6002,(R (R u32 (R (R (R Z1650 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1650 u16 16) u24 24) u28 28) 32) u64 64)⟩,⟨(R (R Z2381 u78 78) u126 126),Z7398,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u23 23),(R Z5064 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1973,Z6602,Z1973,Z1973⟩,Z2651⟩,⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5171 u78 78),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2087,Z6858,Z2087,Z2087⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z401,(R Z4368 u22 22),Z401,Z401⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5600,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2269 107),Z7246,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z622 45),(R Z4761 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,(R Z6106 u16 16),Z1774,Z1774⟩,⟨Z2478,(R Z7482 u64 64),Z2478,Z2478⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u88 Z1026 88) 92),(R (R Z5089 u22 22) u78 78),(R u92 (R u88 Z1026 88) 92),(R u92 (R u88 Z1026 88) 92)⟩,⟨Z1993,Z6646,Z1993,Z1993⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z297 u78 78),(R Z4140 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,(R Z5206 u126 126),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6888,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2893⟩,⟨⟨Z484,Z4512,Z484,Z484⟩,⟨(R Z1516 u94 94),Z5697,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7305 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3246⟩,⟨⟨(R Z749 u16 16),(R Z4847 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,Z6206,Z1833,Z1833⟩,⟨(R u113 Z2508 113),(R Z7611 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1082 87),(R Z5121 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,Z6742,Z2049,Z2049⟩,Z2776⟩,⟨⟨(R u87 Z343 87),(R Z4176 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1341,(R Z5296 u126 126),Z1341,Z1341⟩,⟨Z2205,(R Z7021 u64 64),Z2205,Z2205⟩,(R u124 Z2987 124)⟩,⟨⟨(R u43 Z522 43),(R Z4616 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u32 Z1579 32),(R Z5852 u126 126),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2327 109),(R (R Z7376 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3322⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z4916 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1874,(R Z6272 u16 16),Z1874,Z1874⟩,⟨(R u49 Z2528 49),(R Z7816 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5027 u126 126),Z907,Z907⟩,⟨Z1939,Z6384,Z1939,Z1939⟩,(R u113 Z2602 113)⟩,⟨⟨Z191,Z4030,Z191,Z191⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5147 u78 78),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2069,(R Z6792 u64 64),Z2069,Z2069⟩,(R u87 Z2823 87)⟩,⟨⟨Z386,Z4252,Z386,Z386⟩,⟨(R u92 Z1395 92),(R Z5475 u22 22),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2236 107),(R Z7162 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨Z596,Z4734,Z596,Z596⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6008,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7410 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R Z5068 u78 78),Z986,Z986⟩,⟨Z1980,Z6612,Z1980,Z1980⟩,(R u124 Z2665 124)⟩,⟨⟨Z262,Z4100,Z262,Z262⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5176 u78 78) u126 126),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2091,Z6867,Z2091,Z2091⟩,(R u88 Z2870 88)⟩,⟨⟨(R u65 Z434 65),(R Z4461 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1467 30),(R Z5636 u126 126),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2273 107),Z7278,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z4766 u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1779,Z6118,Z1779,Z1779⟩,⟨Z2482,Z7496,Z2482,Z2482⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z5094 u22 22) u78 78),Z1031,Z1031⟩,⟨Z2009,Z6658,Z2009,Z2009⟩,(R u113 Z2719 113)⟩,⟨⟨Z309,(R Z4148 u78 78),Z309,Z309⟩,⟨(R u30 Z1312 30),(R Z5221 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6911,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z495,Z4540,Z495,Z495⟩,⟨(R u32 (R u30 Z1523 30) 32),(R Z5723 u126 126),(R u32 (R u30 Z1523 30) 32),(R u32 (R u30 Z1523 30) 32)⟩,⟨(R u109 Z2314 109),(R Z7317 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3262⟩,⟨⟨Z755,(R Z4892 u126 126),Z755,Z755⟩,⟨Z1853,(R Z6236 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2512 113),(R Z7622 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u88 Z1124 88),(R Z5126 u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2053,Z6759,Z2053,Z2053⟩,Z2783⟩,⟨⟨Z348,(R (R Z4184 u78 78) u126 126),Z348,Z348⟩,⟨(R u92 Z1348 92),(R Z5312 u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2214 43),(R Z7037 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u107 Z547 107),Z4636,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,(R Z5864 u126 126),Z1591,Z1591⟩,⟨(R u45 Z2331 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨(R Z828 u96 96),(R Z4922 u22 22),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1878,(R Z6280 u16 16),Z1878,Z1878⟩,⟨(R u49 Z2532 49),Z7833,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z927,(R Z5049 u126 126),Z927,Z927⟩,⟨Z1956,Z6422,Z1956,Z1956⟩,(R u113 Z2613 113)⟩,⟨⟨(R u1 Z195 1),(R Z4043 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z5161 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,Z6802,Z2079,Z2079⟩,(R u87 Z2833 87)⟩,⟨⟨(R u88 Z391 88),(R Z4308 u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1441 92),(R Z5493 u22 22),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2240 107),(R Z7182 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u92 Z603 92),(R Z4749 u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1754,Z6034,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7463,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,(R (R Z5073 u22 22) u78 78),Z999,Z999⟩,⟨Z1985,Z6622,Z1985,Z1985⟩,Z2677⟩,⟨⟨Z277,(R Z4116 u126 126),Z277,Z277⟩,⟨Z1281,(R Z5182 u78 78),Z1281,Z1281⟩,⟨Z2095,Z6872,Z2095,Z2095⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z449 65),Z4468,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1475 30),(R Z5652 u126 126),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2277 107),Z7285,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z664 109),Z4792,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1784,Z6164,Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z7554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3845,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z5098 u22 22) u78 78),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2020,(R Z6705 u64 64),Z2020,Z2020⟩,Z2734⟩,⟨⟨(R Z323 u23 23),(R Z4164 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1317,Z5252,Z1317,Z1317⟩,⟨Z2177,(R Z6926 u16 16),Z2177,Z2177⟩,Z2965⟩,⟨⟨(R Z506 u78 78),(R Z4548 u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 (R u30 Z1535 30) 32),(R Z5745 u126 126),(R u32 (R u30 Z1535 30) 32),(R u32 (R u30 Z1535 30) 32)⟩,⟨(R u109 Z2319 109),(R Z7326 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3298⟩,⟨⟨Z773,(R Z4905 u78 78),Z773,Z773⟩,⟨Z1860,(R Z6244 u16 16),Z1860,Z1860⟩,⟨(R u113 Z2518 113),(R Z7732 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,⟨(R u88 Z1133 88),(R Z5131 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2057,(R Z6771 u16 16),Z2057,Z2057⟩,Z2787⟩,⟨⟨Z360,Z4204,Z360,Z360⟩,⟨Z1360,(R Z5361 u126 126),Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R Z7062 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z556 107),Z4680,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),Z5960,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2335 45),(R Z7386 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4935 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R (R Z6290 u16 16) u64 64),Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R Z7839 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5058 u22 22) u78 78),Z932,Z932⟩,⟨Z1964,Z6438,Z1964,Z1964⟩,Z2628⟩,⟨⟨(R u65 Z225 65),Z4056,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1192 87),(R Z5166 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2083,Z6812,Z2083,Z2083⟩,Z2843⟩,⟨⟨(R u88 Z396 88),(R Z4348 u22 22),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R (R Z5508 u22 22) u126 126),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u43 Z2246 43),Z7191,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z609,(R Z4755 u78 78),Z609,Z609⟩,⟨Z1769,Z6074,Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7478 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u88 Z1020 88) 92),(R Z5079 u78 78),(R u92 (R u88 Z1020 88) 92),(R u92 (R u88 Z1020 88) 92)⟩,⟨Z1989,Z6630,Z1989,Z1989⟩,(R u49 Z2692 49)⟩,⟨⟨Z292,(R Z4128 u78 78),Z292,Z292⟩,⟨Z1293,(R (R Z5188 u78 78) u126 126),Z1293,Z1293⟩,⟨Z2100,Z6876,Z2100,Z2100⟩,(R u88 Z2884 88)⟩,⟨⟨Z472,Z4492,Z472,Z472⟩,⟨Z1510,Z5680,Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R Z7301 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3237⟩,⟨⟨Z724,(R (R Z4811 u22 22) u126 126),Z724,Z724⟩,⟨(R u107 Z1818 107),Z6182,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2495 49),Z7559,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R Z5116 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,(R Z2757 u22 22)⟩,⟨⟨Z335,(R Z4168 u78 78),Z335,Z335⟩,⟨Z1327,(R Z5266 u126 126),Z1327,Z1327⟩,⟨Z2201,Z6940,Z2201,Z2201⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z510 u78 78),Z4600,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 Z1573 32),(R Z5816 u126 126),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2323 109),(R (R Z7352 u16 16) u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨Z808,(R Z4910 u78 78),Z808,Z808⟩,⟨Z1866,(R Z6264 u16 16),Z1866,Z1866⟩,⟨(R u49 Z2523 49),Z7805,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3602⟩⟩,⟨⟨⟨Z174,Z3984,Z174,Z174⟩,⟨(R Z1146 u94 94),(R (R Z5136 u78 78) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2061,(R Z6775 u16 16),Z2061,Z2061⟩,Z2793⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4220,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1385 u28 28),(R Z5432 u22 22),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2227 107),Z7076,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z565,(R Z4704 u126 126),Z565,Z565⟩,⟨(R u87 Z1616 87),Z5972,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2339 45),(R Z7393 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4984,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,Z6306,Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z7848 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25636 ok25636)
