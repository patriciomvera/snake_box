import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s16684 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 909818394999078950) (lf 1122313) (lf 1122313)) (node (lf 1564833) (lf 1062958370958917658) (lf 1564833) (lf 1564833)) (lf 139654084772014) (lf 9372026932528314974224)) (node (node (lf 30238650343447) (lf 639588115719241740) (lf 30238650343447) (lf 30238650343447)) (lf 52232104534031) (lf 140204713140459) (lf 7822230222052832739358)) (node (node (lf 160531650773029) (lf 738668409717555214) (lf 160531650773029) (lf 160531650773029)) (lf 1794139) (lf 3359007) (lf 9372080995515052818484)) (node (node (lf 64324987297813) (lf 909835981346619412) (lf 64324987297813) (lf 64324987297813)) (lf 1990885) (lf 3514795) (lf 141296773808142))) (node (node (node (lf 221199) (lf 141304022384682) (lf 221199) (lf 221199)) (node (lf 178126521434181) (lf 7305793448880598712356) (lf 178126521434181) (lf 178126521434181)) (lf 68727597867093) (lf 6420178592157042720796)) (node (node (lf 2080612379) (lf 1098955282677186572) (lf 2080612379) (lf 2080612379)) (lf 14027448525) (lf 139105067245805) (lf 9371783745845017919518)) (node (node (lf 26940786663433) (lf 7305793436785970806798) (lf 26940786663433) (lf 26940786663433)) (lf 6241869901) (lf 3391797) (lf 8855419042361449857082)) (node (node (lf 12416622761) (lf 134148203429910) (lf 12416622761) (lf 12416622761)) (lf 16711983273) (lf 3408249) (lf 1157560353694859278))) (node (node (node (lf 112711552966797) (lf 1126029660020228204) (lf 112711552966797) (lf 112711552966797)) (node (lf 40136939708425) (lf 909834881834975274) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 8043564128240474112028)) (node (node (lf 85837127663781805736280084) (lf 8707773006888699510796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 120960776315076) (lf 1056881) (lf 9372080983420424912926)) (node (node (lf 846773498580074636) (lf 1125977980356149262) (lf 846773498580074636) (lf 846773498580074636)) (lf 6376087583) (lf 3293509) (lf 9372081014206750490710)) (node (node (lf 8389107771) (lf 108857154650134) (lf 8389107771) (lf 8389107771)) (lf 16846250187) (lf 3359103) (lf 141300800765974))) (node (node (node (lf 44531361882121) (lf 909801896485797896) (lf 44531361882121) (lf 44531361882121)) (node (lf 59928551710733) (lf 891820483862380612) (lf 59928551710733) (lf 59928551710733)) (lf 1144050661371822262) (lf 8043708243428550230044)) (node (node (lf 86441664369572614550798350) (lf 1107963581577740302) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 122060287959238) (lf 3490065) (lf 9298276000423524368428)) (node (node (lf 7583703085) (lf 135247849275412) (lf 7583703085) (lf 7583703085)) (lf 761937) (lf 3342675) (lf 725157614727577612)) (node (node (lf 4228243487) (lf 882796790993436698) (lf 4228243487) (lf 4228243487)) (lf 139104127590605) (lf 9297870661063897497616) (lf 129753177489434)))) (node (node (node (node (lf 1188989885655154697) (lf 141300398063658) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1548449) (lf 1098989367538040858) (lf 1548449) (lf 1548449)) (lf 1657395039200706608) (lf 8043483061248158040088)) (node (node (lf 1252047977422454807) (lf 9076437672385918910476) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 113813078204559) (lf 9298289549712696230074) (lf 8043600158137004769310)) (node (node (lf 125905692598437) (lf 9224110705267177717774) (lf 125905692598437) (lf 125905692598437)) (lf 67626072694859) (lf 3326245) (lf 9371864823832450269238)) (node (node (lf 1499191) (lf 1062960569982205972) (lf 1499191) (lf 1499191)) (lf 2007269) (lf 3285391) (lf 88520215838734))) (node (node (node (lf 614427) (lf 1157554859760517188) (lf 614427) (lf 614427)) (node (lf 125358017413317) (lf 7453376408669798318116) (lf 125358017413317) (lf 125358017413317)) (lf 1675407238955171892) (lf 7526983236581629083676)) (node (node (lf 6107144219) (lf 738667310205927436) (lf 6107144219) (lf 6107144219)) (lf 14027432081) (lf 9445872510601273245884) (lf 8043708244528061857822)) (node (node (lf 11342766217) (lf 891790797048430606) (lf 11342766217) (lf 11342766217)) (lf 6241820701) (lf 3350935) (lf 9372026955618059157562)) (node (node (lf 16711622809) (lf 909817289648668694) (lf 16711622809) (lf 16711622809)) (lf 16174882985) (lf 3506553) (lf 141300398063636))) (node (node (node (lf 918828892453732493) (lf 8707502788712033533960) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 14027399367) (lf 909835981346619434) (lf 14027399367) (lf 14027399367)) (lf 66528440148023) (lf 9371765730346996776988)) (node (node (lf 120957017759884) (lf 738668406630416398) (lf 120957017759884) (lf 120957017759884)) (lf 1098999269854716100) (lf 2105585) (lf 9371765739143089799212)) (node (node (lf 1062952877763625100) (lf 90162369576980) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8523603999) (lf 3424585) (lf 9372081028500401651824)) (node (node (lf 8389107757) (lf 1126008766681628694) (lf 8389107757) (lf 8389107757)) (lf 62129722466349) (lf 3506559) (lf 141303753916438))) (node (node (node (lf 82209907429036952849072140) (lf 7231871349203642138632) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100344827939109294114897932) (lf 9002920942854914785348) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13872528070710259286072) (lf 9298140883638609985564)) (node (node (lf 999903581619609742) (lf 882783596853805070) (lf 999903581619609742) (lf 999903581619609742)) (lf 1777753) (lf 3293461) (lf 9297996778346138517550)) (node (node (lf 11879702701) (lf 1098968476816801812) (lf 11879702701) (lf 11879702701)) (lf 1827025) (lf 3424599) (lf 88520081489932)) (node (node (lf 12819292335) (lf 108856349114394) (lf 12819292335) (lf 12819292335)) (lf 9298240007368016167116) (lf 8043555114444149587984) (lf 141304022384666)))) (node (node (node (node (lf 109961364504713) (lf 141300800765994) (lf 109961364504713) (lf 109961364504713)) (node (lf 2105529) (lf 7231871364596804927524) (lf 2105529) (lf 2105529)) (lf 1974509) (lf 9297870665461944008728)) (node (node (lf 13745439023113) (lf 76967558955020) (lf 13745439023113) (lf 13745439023113)) (lf 8191291231262545068174) (lf 68727732019293) (lf 7527109338470707314718)) (node (node (lf 1368103) (lf 8707610878401625505806) (lf 1368103) (lf 1368103)) (lf 104576584825608357357895706) (lf 3522857) (lf 9372080996614564446262)) (node (node (lf 3825655833) (lf 90162369609750) (lf 3825655833) (lf 3825655833)) (lf 15906676933) (lf 3482023) (lf 1157533965415399438))) (node (node (node (lf 5167620109) (lf 1157554859894734918) (lf 5167620109) (lf 5167620109)) (node (lf 5302198343) (lf 8707773020082839044132) (lf 5302198343) (lf 5302198343)) (lf 139104933028053) (lf 8043492070646436053020)) (node (node (lf 50031738740763) (lf 891789696731267084) (lf 50031738740763) (lf 50031738740763)) (lf 1744981) (lf 14093889002893308837950) (lf 8043744273325080887326)) (node (node (lf 1417261) (lf 9224263827654508593166) (lf 1417261) (lf 1417261)) (lf 14832853205) (lf 3473729) (lf 9298140910026889052236)) (node (node (lf 67624193450027) (lf 882796790993436694) (lf 67624193450027) (lf 67624193450027)) (lf 131956697792680) (lf 3244411) (lf 134151224066068))) (node (node (node (lf 43432789811215) (lf 891787497707831304) (lf 43432789811215) (lf 43432789811215)) (node (lf 1663051) (lf 1107994367903711274) (lf 1663051) (lf 1663051)) (lf 136905775538391) (lf 8043618171436002656284)) (node (node (lf 17044242358287) (lf 1062927584632930318) (lf 17044242358287) (lf 17044242358287)) (lf 65426781003847) (lf 3449251) (lf 9371864818334892130348)) (node (node (lf 11142112670088899641358) (lf 134148203397140) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14967038159) (lf 3490125) (lf 1157502079175065608)) (node (node (lf 12685058205) (lf 747687700647411738) (lf 12685058205) (lf 12685058205)) (lf 132507057873101) (lf 5829873768000938803216) (lf 10804871194))) (node (node (node (lf 7674638256168252850312) (lf 7453367386077380771848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 130305886871693) (lf 9002920943954426413126) (lf 130305886871693) (lf 130305886871693)) (lf 9445854497302812229816) (lf 6862945487022662680606)) (node (node (lf 270365) (lf 1062927584632979470) (lf 270365) (lf 270365)) (lf 8120901705) (lf 3424537) (lf 7822239241346715402292)) (node (node (lf 1532087) (lf 108856349114388) (lf 1532087) (lf 1532087)) (lf 2105565) (lf 3473755) (lf 88520081621004)) (node (node (lf 516157) (lf 134148203560986) (lf 516157) (lf 516157)) (lf 17114734827) (lf 8043618164838932889616) (lf 1157533966891794468)))) (node (node (node (node (lf 122893) (lf 141303082745898) (lf 122893) (lf 122893)) (node (lf 9445588753034933305504) (lf 909817289648717860) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16846348531) (lf 9372026936926361485336)) (node (node (lf 84628054252200188107194376) (lf 882782497342177292) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5436448785) (lf 114852675792889672658419772) (lf 8043618172535514284062)) (node (node (lf 12215189671) (lf 909805195020812302) (lf 12215189671) (lf 12215189671)) (lf 1126021967399051466) (lf 3457325) (lf 8043708259921224646714)) (node (node (lf 8120639529) (lf 108856348983318) (lf 8120639529) (lf 8120639529)) (lf 15369543845) (lf 3277173) (lf 141296774299662))) (node (node (node (lf 42334217707533) (lf 111061479604298) (lf 42334217707533) (lf 42334217707533)) (node (lf 14362935495) (lf 909818389160345638) (lf 14362935495) (lf 14362935495)) (lf 139104664461493) (lf 9371657643955939688476)) (node (node (lf 33537051025429) (lf 7305793435686459179020) (lf 33537051025429) (lf 33537051025429)) (lf 64327135043605) (lf 2105473) (lf 9371927861033094037534)) (node (node (lf 59926403915789) (lf 9076707889463073259534) (lf 59926403915789) (lf 59926403915789)) (lf 1826911) (lf 3178821) (lf 9298122900026426048596)) (node (node (lf 137451705696443) (lf 5503270934) (lf 137451705696443) (lf 137451705696443)) (lf 16846266603) (lf 3441021) (lf 10804871190))) (node (node (node (lf 113261375783055) (lf 738665108095582216) (lf 113261375783055) (lf 113261375783055)) (node (lf 128657491853515) (lf 134148203888682) (lf 128657491853515) (lf 128657491853515)) (lf 136905775308983) (lf 9371783744745506291740)) (node (node (lf 52228882915343) (lf 891790796242731022) (lf 52228882915343) (lf 52228882915343)) (lf 65426780905495) (lf 3211529) (lf 9298122878036193493036)) (node (node (lf 3288719377) (lf 108856348983316) (lf 3288719377) (lf 3288719377)) (lf 778333) (lf 3195219) (lf 141296371646472)) (node (node (lf 4228341807) (lf 909817289648668698) (lf 4228341807) (lf 4228341807)) (lf 132507057823917) (lf 8043483056850111528976) (lf 111061479538714))) (node (node (node (lf 46732801155093) (lf 9002902895471056437256) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707854109071898132620) (lf 9224480031222948347974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727731871803) (lf 6862972508620426952734)) (node (node (lf 1319069) (lf 738668407033200654) (lf 1319069) (lf 1319069)) (lf 14564384969) (lf 3391773) (lf 7822347327737772490804)) (node (node (lf 1482805) (lf 135247849406484) (lf 1482805) (lf 1482805)) (lf 2105553) (lf 3408225) (lf 141296640081932)) (node (node (lf 466993) (lf 107757643005978) (lf 466993) (lf 466993)) (lf 17114685647) (lf 9298113855443775946768) (lf 1157560355171254308))))) (node (node (node (node (node (lf 22541666230281) (lf 1157536166049300518) (lf 22541666230281) (lf 22541666230281)) (node (lf 2105535) (lf 1098987168514752538) (lf 2105535) (lf 2105535)) (lf 131957100495022) (lf 9372080975723843518480)) (node (node (lf 47830836387863) (lf 7305550241306580729868) (lf 47830836387863) (lf 47830836387863)) (lf 12322848423588720590862) (lf 9372081034555501134042) (lf 8043591150937750011934)) (node (node (lf 160532187643941) (lf 8707601871202370748430) (lf 160532187643941) (lf 160532187643941)) (lf 67626206978075) (lf 3178789) (lf 7822257256844736544822)) (node (node (lf 93091568025198314593222676) (lf 108857154650132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1990891) (lf 3539297) (lf 88520215707662))) (node (node (node (lf 352271) (lf 1157533969039278148) (lf 352271) (lf 352271)) (node (lf 178126521466949) (lf 7453367401470543560740) (lf 178126521466949) (lf 178126521466949)) (lf 68727597867061) (lf 6641539521041959993372)) (node (node (lf 32437673631771) (lf 738667307521572876) (lf 32437673631771) (lf 32437673631771)) (lf 14027448521) (lf 9445872513900345131196) (lf 8043681222930297585694)) (node (node (lf 10920724719606218145800) (lf 7453367389375915655182) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8389369947) (lf 3424565) (lf 9150566947541339553850)) (node (node (lf 12416622745) (lf 135247849275414) (lf 12416622745) (lf 12416622745)) (lf 15369576617) (lf 3424633) (lf 1157562552718147598))) (node (node (node (lf 94568470151309) (lf 1157562559697469558) (lf 94568470151309) (lf 94568470151309)) (node (lf 12101460473106039078920) (lf 107757643005994) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 8523817079) (lf 6862999529118679597084)) (node (node (lf 85837127663781805736280076) (lf 9002920912068589207564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 134155184308437) (lf 2105599) (lf 9371765736944066543656)) (node (node (lf 1062952877965025444) (lf 9003074035555431710734) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 8523604055) (lf 3342661) (lf 9298239996915272777818)) (node (node (lf 4094074909) (lf 1062958370958917654) (lf 4094074909) (lf 4094074909)) (lf 1941613) (lf 3383707) (lf 129753177489430))) (node (node (node (lf 44533509398537) (lf 74772293828616) (lf 44533509398537) (lf 44533509398537)) (node (lf 59928551661581) (lf 8707755023276515573828) (lf 59928551661581) (lf 59928551661581)) (lf 1117028513516011702) (lf 8043744272225569259548)) (node (node (lf 104464343359630) (lf 738668406630465550) (lf 104464343359630) (lf 104464343359630)) (lf 135254830153943) (lf 3522833) (lf 9372062976718496792620)) (node (node (lf 3288670225) (lf 882795691481792532) (lf 3288670225) (lf 3288670225)) (lf 106390194915959185433296928) (lf 3391829) (lf 88520081440780)) (node (node (lf 8523341871) (lf 909818389160312858) (lf 8523341871) (lf 8523341871)) (lf 139104127590573) (lf 6862963493724590800912) (lf 134151224066074)))) (node (node (node (node (lf 110512261177481) (lf 108862456250410) (lf 110512261177481) (lf 110512261177481)) (node (lf 2105533) (lf 1107996566926999578) (lf 2105533) (lf 2105533)) (lf 13577380161132188794928) (lf 6862900447727854010392)) (node (node (lf 1252047979033067543) (lf 76967558938636) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 14966972619) (lf 9372076526007534436538) (lf 9297978755151535980574)) (node (node (lf 125906229502117) (lf 747675606287958030) (lf 125906229502117) (lf 125906229502117)) (lf 50033349713947) (lf 3424553) (lf 9371900852629469298742)) (node (node (lf 11437512784544570728470) (lf 1098989367538040852) (lf 11437512784544570728470) (lf 11437512784544570728470)) (lf 1876165) (lf 3408241) (lf 141296773971982))) (node (node (node (lf 614443) (lf 909835987185123398) (lf 614443) (lf 614443)) (node (lf 125358554284229) (lf 891802891676336164) (lf 125358554284229) (lf 125358554284229)) (lf 139104664576213) (lf 7600770212876601507868)) (node (node (lf 50031738724379) (lf 747674506776330252) (lf 50031738724379) (lf 50031738724379)) (lf 185823237144659) (lf 14093889002893577470014) (lf 9298086841542593069086)) (node (node (lf 11342749833) (lf 8707754993589701623822) (lf 11342749833) (lf 11342749833)) (lf 8389369933) (lf 3375425) (lf 9371864833728054919240)) (node (node (lf 1531963) (lf 90165456699414) (lf 1531963) (lf 1531963)) (lf 16711753897) (lf 3539321) (lf 111061479538708))) (node (node (node (lf 112161730035853) (lf 9002650693891923230728) (lf 112161730035853) (lf 112161730035853)) (node (lf 13490512009) (lf 108857154650154) (lf 13490512009) (lf 13490512009)) (lf 8523800663) (lf 7600896313666168111132)) (node (node (lf 120958896832669) (lf 891790796242714638) (lf 120958896832669) (lf 120958896832669)) (lf 1761367) (lf 3318163) (lf 8043618180232095678508)) (node (node (lf 8707709976289488437388) (lf 108856348950548) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14967070935) (lf 3457353) (lf 9372081032898448162936)) (node (node (lf 8389107741) (lf 111056177938454) (lf 8389107741) (lf 8389107741)) (lf 68726792233005) (lf 3539327) (lf 137449758998550))) (node (node (node (lf 82209907429036952849072136) (lf 909801896485928968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 114912724082829) (lf 9076897070334237114436) (lf 114912724082829) (lf 114912724082829)) (lf 13872528070710125068344) (lf 9371927859933582409756)) (node (node (lf 999903581619609742) (lf 891790796242763790) (lf 999903581619609742) (lf 999903581619609742)) (lf 5973401625) (lf 3326229) (lf 9371783754641110941742)) (node (node (lf 12550856885) (lf 882796790993436692) (lf 12550856885) (lf 12550856885)) (lf 2105567) (lf 3539287) (lf 141296639623180)) (node (node (lf 12819292319) (lf 111055640805402) (lf 12819292319) (lf 12819292319)) (lf 9298240007368016167084) (lf 9297933711458680799248) (lf 1157516374705487908)))) (node (node (node (node (lf 109962438246537) (lf 10805198890) (lf 109962438246537) (lf 109962438246537)) (node (lf 1450145) (lf 747687703600218148) (lf 1450145) (lf 1450145)) (lf 16577896691) (lf 9371765728147973521432)) (node (node (lf 31337759301653) (lf 909804095509020684) (lf 31337759301653) (lf 31337759301653)) (lf 5436465169) (lf 68727732019261) (lf 7600896314765679738910)) (node (node (lf 100617059377319) (lf 9002758783581515202574) (lf 100617059377319) (lf 100617059377319)) (lf 1126021967399051466) (lf 3162411) (lf 8043681238323460374586)) (node (node (lf 3825639449) (lf 91262015455254) (lf 3825639449) (lf 3825639449)) (lf 15906676901) (lf 3506545) (lf 909815644944941070))) (node (node (node (lf 5167751181) (lf 1157559257941311558) (lf 5167751181) (lf 5167751181)) (node (lf 5839069255) (lf 9002920925262728740900) (lf 5839069255) (lf 5839069255)) (lf 139104933028021) (lf 8855148809891132719132)) (node (node (lf 6107389979) (lf 76971317215244) (lf 6107389979) (lf 6107389979)) (lf 64327135158341) (lf 17114816759) (lf 8855419026968287068190)) (node (node (lf 24741897609229) (lf 909805195557945358) (lf 24741897609229) (lf 24741897609229)) (lf 14832853197) (lf 3506497) (lf 9372026965513663807564)) (node (node (lf 67624193450011) (lf 909818389160312854) (lf 67624193450011) (lf 67624193450011)) (lf 136355549610152) (lf 3375485) (lf 141303619682324))) (node (node (node (lf 43433863553039) (lf 909801896485748744) (lf 43433863553039) (lf 43433863553039)) (node (lf 120410416455883) (lf 111056177938474) (lf 120410416455883) (lf 120410416455883)) (lf 136905775538359) (lf 8855274910680699322396)) (node (node (lf 34636696870935) (lf 1098956382188765198) (lf 34636696870935) (lf 34636696870935)) (lf 47834326425623) (lf 3482023) (lf 7896161321232462676012)) (node (node (lf 11879702671) (lf 90162369609748) (lf 11879702671) (lf 11879702671)) (lf 17114587351) (lf 3539277) (lf 141296371138568)) (node (node (lf 16980091061) (lf 90162772344858) (lf 16980091061) (lf 16980091061)) (lf 132507057873069) (lf 6346382602065745772560) (lf 17247322138))) (node (node (node (lf 7674638256168252833928) (lf 9002893888271801679880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130305886822541) (lf 1098987168514850886) (lf 130305886822541) (lf 130305886822541)) (lf 2056315) (lf 8043537107742221467678)) (node (node (lf 270361) (lf 1098956382188814350) (lf 270361) (lf 270361)) (lf 5973286937) (lf 3490073) (lf 9371765743541136310324)) (node (node (lf 1990839) (lf 111055640805396) (lf 1990839) (lf 1990839)) (lf 1810593) (lf 3539291) (lf 141296639754252)) (node (node (lf 516153) (lf 135247849406490) (lf 516153) (lf 516153)) (lf 17114734799) (lf 9297996761853464100880) (lf 1157536165915082788)))) (node (node (node (node (lf 221197) (lf 134151224066090) (lf 221197) (lf 221197)) (node (lf 1613893) (lf 90165456748580) (lf 1613893) (lf 1613893)) (lf 2023667) (lf 9372080980121890029592)) (node (node (lf 118759605141657) (lf 891789696731136012) (lf 118759605141657) (lf 118759605141657)) (lf 7583965257) (lf 114852675792889672658288700) (lf 8855274911780210950174)) (node (node (lf 12215238823) (lf 78070828843022) (lf 12215238823) (lf 12215238823)) (lf 137453719216330) (lf 3506477) (lf 7896161328929044070458)) (node (node (lf 8120639513) (lf 111055640674326) (lf 8120639513) (lf 8120639513)) (lf 974919) (lf 3309941) (lf 1157554856136638478))) (node (node (node (lf 42334217805837) (lf 141303082745938) (lf 42334217805837) (lf 42334217805837)) (node (lf 14362984647) (lf 91264968376358) (lf 14362984647) (lf 14362984647)) (lf 9298276040563618513108) (lf 8043537106642709839900)) (node (node (lf 51129237069845) (lf 7453376395475658784780) (lf 51129237069845) (lf 51129237069845)) (lf 102762974726248130400632852) (lf 1056895) (lf 9298239963929923944478)) (node (node (lf 90673421238059478307651596) (lf 1062927584633438222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6376087639) (lf 3195205) (lf 9372026969911710318676)) (node (node (lf 4094124085) (lf 134148203560982) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 3473789) (lf 17247322134))) (node (node (node (lf 927837191354318991) (lf 74769609474056) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 128657491869899) (lf 135247849734186) (lf 128657491869899) (lf 128657491869899)) (lf 135805995245751) (lf 8043681221830785957916)) (node (node (lf 52231030431771) (lf 909805195020648462) (lf 52231030431771) (lf 52231030431771)) (lf 103367511432038939215151126) (lf 3408145) (lf 9371909854331165917228)) (node (node (lf 7583703087) (lf 111055640674324) (lf 7583703087) (lf 7583703087)) (lf 778329) (lf 3227987) (lf 1157554855733985288)) (node (node (lf 4228341791) (lf 90165456699418) (lf 4228341791) (lf 4228341791)) (lf 139104396091597) (lf 9297861653864642740240) (lf 141300800765978))) (node (node (node (lf 1243039678521868309) (lf 909801897023062024) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8707854109071898083468) (lf 1098989367538106442) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69827243499579) (lf 8043564129339985739806)) (node (node (lf 1319065) (lf 7231862345302922264590) (lf 1319065) (lf 1319065)) (lf 14564384921) (lf 3440925) (lf 7896161325630509187124)) (node (node (lf 64325255864357) (lf 891820483057057812) (lf 64325255864357) (lf 64325255864357)) (lf 1712289) (lf 3440993) (lf 1157554856002420748)) (node (node (lf 96718788214909369626001440) (lf 1098986069003108378) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114685615) (lf 8043744265628499492880) (lf 91270269976614))))) (node (node (node (node (node (lf 40133852274697) (lf 1157562554328760358) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548473) (lf 111056177938458) (lf 1548473) (lf 1548473)) (lf 139654084542638) (lf 5829873772398985314328)) (node (node (lf 47832447000599) (lf 7453124193896525578252) (lf 47832447000599) (lf 47832447000599)) (lf 14027448519) (lf 9372081034555501134010) (lf 8855247890182446678046)) (node (node (lf 160532187676709) (lf 9002749776382260445198) (lf 160532187676709) (lf 160532187676709)) (lf 52232909840411) (lf 3260709) (lf 8043618185729653817398)) (node (node (lf 16443154597) (lf 1098987168514752532) (lf 16443154597) (lf 16443154597)) (lf 16242262244) (lf 3244397) (lf 738678859104550926))) (node (node (node (lf 614415) (lf 909834887673495620) (lf 614415) (lf 614415)) (node (lf 117111747322053) (lf 9002893903664964468772) (lf 117111747322053) (lf 117111747322053)) (lf 66528305913909) (lf 6862900449926877265948)) (node (node (lf 50029859676187) (lf 7305649320498383061004) (lf 50029859676187) (lf 50029859676187)) (lf 14027448465) (lf 9445872513900345000124) (lf 8043699237328807100446)) (node (node (lf 10920724719606218129416) (lf 9076680867865308987406) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 6241869853) (lf 3359031) (lf 9298140900131284402234)) (node (node (lf 16711622837) (lf 747687700647411734) (lf 16711622837) (lf 16711622837)) (lf 16712081609) (lf 3449251) (lf 17247158292))) (node (node (node (lf 112160656195725) (lf 8707493781512778776584) (lf 112160656195725) (lf 112160656195725)) (node (lf 119310502125765) (lf 1098986069003108394) (lf 119310502125765) (lf 119310502125765)) (lf 69827109511255) (lf 6863008536317934354460)) (node (node (lf 85837127663781805736230924) (lf 78066802130958) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 134154915848388) (lf 2105597) (lf 8043618178033072422952)) (node (node (lf 1062946280693858444) (lf 9076861011850404134926) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6376054815) (lf 3162439) (lf 9372026973210245202010)) (node (node (lf 8389107765) (lf 1098987168514752534) (lf 8389107765) (lf 8389107765)) (lf 68727060930637) (lf 3441023) (lf 141303082745878))) (node (node (node (lf 82208726765350394861289480) (lf 1062924286098096136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 100344237589254090412032012) (lf 9002902928456405270596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2039929) (lf 8855419025868775440412)) (node (node (lf 122056529404046) (lf 747675606019424270) (lf 122056529404046) (lf 122056529404046)) (lf 135254427492550) (lf 3178773) (lf 9372080991117006307372)) (node (node (lf 7583703081) (lf 891802890870751252) (lf 7583703081) (lf 7583703081)) (lf 1827037) (lf 3539285) (lf 141296639574028)) (node (node (lf 8523341855) (lf 91264968343578) (lf 8523341855) (lf 8523341855)) (lf 130307497500845) (lf 7527046280379342618640) (lf 135250735710234)))) (node (node (node (node (lf 110512261243017) (lf 141300532297770) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515697) (lf 129749620506650) (lf 1515697) (lf 1515697)) (lf 1657395039200477232) (lf 8043492068447412797464)) (node (node (lf 1252047979033116695) (lf 76968632680460) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 13893197967) (lf 2072701) (lf 9371765731446508404766)) (node (node (lf 125355869667493) (lf 7453232281387094294542) (lf 125355869667493) (lf 125355869667493)) (lf 67626072694811) (lf 3457321) (lf 9372026953419035902006)) (node (node (lf 16577388711) (lf 1099008059235991572) (lf 16577388711) (lf 16577388711)) (lf 1876133) (lf 3441009) (lf 882794047180668942))) (node (node (node (lf 1155085) (lf 1157536168196784198) (lf 1155085) (lf 1155085)) (node (lf 125358554316997) (lf 9002902910864219226148) (lf 125358554316997) (lf 125358554316997)) (lf 139104664576181) (lf 7822131141761518780444)) (node (node (lf 3959676955) (lf 8707610877302113878028) (lf 3959676955) (lf 3959676955)) (lf 185823505580115) (lf 115457138711704186634616894) (lf 7896161313535881281566)) (node (node (lf 6789194545579406164104) (lf 9002902898769591320590) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6241755165) (lf 3408193) (lf 9372026963314640552008)) (node (node (lf 67624059232283) (lf 1098968476816801814) (lf 67624059232283) (lf 67624059232283)) (lf 136355549839560) (lf 3187075) (lf 17247649812))) (node (node (node (lf 918828892453732493) (lf 9076437670186895654920) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 13490495625) (lf 1062958370958917674) (lf 13490495625) (lf 13490495625)) (lf 7986667575) (lf 7822257242551085383708)) (node (node (lf 990895282853224588) (lf 909805195020632078) (lf 990895282853224588) (lf 990895282853224588)) (lf 48934106587207) (lf 3350935) (lf 7822338316140471222316)) (node (node (lf 1433647) (lf 111055640641556) (lf 1433647) (lf 1433647)) (lf 14967070927) (lf 3391821) (lf 88520082333708)) (node (node (lf 16980091067) (lf 1098989367538040854) (lf 16980091067) (lf 16980091067)) (lf 1639371844329504812) (lf 6346364587667236257808) (lf 90162369667098))) (node (node (node (lf 82209907429036952849055752) (lf 74772293959688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 130305886871749) (lf 909835981883523142) (lf 130305886871749) (lf 130305886871749)) (lf 16712130805) (lf 9372026939125384740892)) (node (node (lf 1318945) (lf 909805195020681230) (lf 1318945) (lf 1318945)) (lf 8120901717) (lf 3211543) (lf 9372026949020989390894)) (node (node (lf 1499317) (lf 1098969576328445972) (lf 1499317) (lf 1499317)) (lf 1826977) (lf 3359067) (lf 1157515273583230988)) (node (node (lf 17114325175) (lf 5503270938) (lf 17114325175) (lf 17114325175)) (lf 9298240007368015970476) (lf 9371765723749927010320) (lf 90170758348836)))) (node (node (node (node (lf 109962438312073) (lf 17247649834) (lf 109962438312073) (lf 109962438312073)) (node (lf 2105521) (lf 882795691481841700) (lf 2105521) (lf 2105521)) (lf 16846332147) (lf 8043618169236979400728)) (node (node (lf 84628054252200188107210772) (lf 738667307118837772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 5436448841) (lf 68727329366109) (lf 7822257243650597011486)) (node (node (lf 100067236446375) (lf 882783596853936142) (lf 100067236446375) (lf 100067236446375)) (lf 122060556427466) (lf 3244331) (lf 8043699252721969889338)) (node (node (lf 8120639541) (lf 2818785302) (lf 8120639541) (lf 8120639541)) (lf 16443547845) (lf 3539313) (lf 1157536164438687758))) (node (node (node (lf 24740957921293) (lf 1157560357452955718) (lf 24740957921293) (lf 24740957921293)) (node (lf 1468220762757857351) (lf 1107975676206137380) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905641074869) (lf 9150296715071022415900)) (node (node (lf 1286173) (lf 1098955282677317644) (lf 1286173) (lf 1286173)) (lf 46734814781461) (lf 17114783967) (lf 9150566932148176764958)) (node (node (lf 59926403964965) (lf 8707773007988211138574) (lf 59926403964965) (lf 59926403964965)) (lf 14832804045) (lf 3522881) (lf 9372062994310682837068)) (node (node (lf 67623924883483) (lf 108856349114390) (lf 67623924883483) (lf 67623924883483)) (lf 1117024664285675688) (lf 3391869) (lf 137449758998548))) (node (node (node (lf 95668115996815) (lf 74768535699464) (lf 95668115996815) (lf 95668115996815)) (node (lf 129207314784459) (lf 1107996566926999594) (lf 129207314784459) (lf 129207314784459)) (lf 140204444672215) (lf 9150422815860589019164)) (node (node (lf 52228882915351) (lf 738668406630432782) (lf 52228882915351) (lf 52228882915351)) (lf 65426781003799) (lf 3514795) (lf 8043744281021662281772)) (node (node (lf 11745419407) (lf 2818785300) (lf 11745419407) (lf 11745419407)) (lf 14966972575) (lf 3539279) (lf 88519813054472)) (node (node (lf 12684992669) (lf 882795691481792538) (lf 12684992669) (lf 12684992669)) (lf 139104127639757) (lf 6641530507245635469328) (lf 107762944606234))) (node (node (node (lf 29139004497941) (lf 7453376393276635529224) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707854109071898132676) (lf 1107994367903809606) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69827377979483) (lf 6862963501421172195358)) (node (node (lf 270353) (lf 1107963581577773070) (lf 270353) (lf 270353)) (lf 8120901657) (lf 3522841) (lf 8043618184630142189620)) (node (node (lf 1990843) (lf 5503270932) (lf 1990843) (lf 1990843)) (lf 2105561) (lf 3318163) (lf 909815644810723340)) (node (node (lf 516145) (lf 891820483057057818) (lf 516145) (lf 516145)) (lf 17114734767) (lf 9371783738148436525072) (lf 90170758676516)))) (node (node (node (node (lf 352269) (lf 141303619682346) (lf 352269) (lf 352269)) (node (lf 46734412161093) (lf 1062939679261016100) (lf 46734412161093) (lf 46734412161093)) (lf 2056435) (lf 6198817663272125448220)) (node (node (lf 972878685320454280) (lf 76971317084172) (lf 972878685320454280) (lf 972878685320454280)) (lf 5436416017) (lf 114852675792889672121417788) (lf 9150422816960100646942)) (node (node (lf 1384489) (lf 1098956382188945422) (lf 1384489) (lf 1384489)) (lf 137453853434058) (lf 3522861) (lf 8043735281518988918842)) (node (node (lf 12416639157) (lf 5503139862) (lf 12416639157) (lf 12416639157)) (lf 974887) (lf 3252619) (lf 1098966829294845966))) (node (node (node (lf 95118293082253) (lf 1157559260491448428) (lf 95118293082253) (lf 95118293082253)) (node (lf 1646665) (lf 9002893904764476096550) (lf 1646665) (lf 1646665)) (lf 9298276040563618513076) (lf 7822194192156302082076)) (node (node (lf 33537051025421) (lf 891789697536802828) (lf 33537051025421) (lf 33537051025421)) (lf 102762974726248130400518164) (lf 1056893) (lf 9372026940224896368670)) (node (node (lf 90673421238059478307602444) (lf 1098956382189273102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6376087631) (lf 3227973) (lf 9372081013107238862932)) (node (node (lf 4094124077) (lf 909834881834975254) (lf 4094124077) (lf 4094124077)) (lf 2056427) (lf 3506557) (lf 141300398063638))) (node (node (node (lf 113261375897743) (lf 882780298318921736) (lf 113261375897743) (lf 113261375897743)) (node (lf 1679437) (lf 1099008059235991594) (lf 1679437) (lf 1679437)) (lf 140204310192311) (lf 8043699236229295472668)) (node (node (lf 34636696838159) (lf 1062927584632946702) (lf 34636696838159) (lf 34636696838159)) (lf 135804250415303) (lf 3440913) (lf 9298140892434703007788)) (node (node (lf 3288703017) (lf 5503139860) (lf 3288703017) (lf 3288703017)) (lf 778321) (lf 3277139) (lf 1157559253780561928)) (node (node (lf 8523341883) (lf 1098968476816801818) (lf 8523341883) (lf 8523341883)) (lf 139104396091565) (lf 6862900443329807499280) (lf 10805198874))) (node (node (node (lf 1243039680132481045) (lf 8707773004689676255240) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1695823) (lf 9003074068540780544074) (lf 1695823) (lf 1695823)) (lf 1702428837122097210) (lf 9297942726354516951070)) (node (node (lf 1319057) (lf 7305649321597894688782) (lf 1319057) (lf 1319057)) (lf 14564368585) (lf 3473693) (lf 9298113875234985246772)) (node (node (lf 64325255864341) (lf 909834881834975252) (lf 64325255864341) (lf 64325255864341)) (lf 9445732885817342951584) (lf 3473761) (lf 1125988426924900364)) (node (node (lf 1564861) (lf 909835981346619418) (lf 1564861) (lf 1564861)) (lf 17114456239) (lf 9298140877041540218896) (lf 141298384584742))))) (node (node (node (node (node (lf 1188972293469110281) (lf 107762944606250) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1548465) (lf 1062960569982205978) (lf 1548465) (lf 1548465)) (lf 139653681889454) (lf 6862891440528599253016)) (node (node (lf 47832447049751) (lf 639588118403596300) (lf 47832447049751) (lf 47832447049751)) (lf 13893198023) (lf 9372081034554964132026) (lf 6863008537417445982238)) (node (node (lf 99517413531813) (lf 9076536752677232869390) (lf 99517413531813) (lf 99517413531813)) (lf 67626341195803) (lf 3309861) (lf 9371846809433940754486)) (node (node (lf 1098981675520925860) (lf 111056177938452) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1941733) (lf 3309933) (lf 1157515273717448718))) (node (node (node (lf 352283) (lf 1157536168062566468) (lf 352283) (lf 352283)) (node (lf 125907840344261) (lf 9076680879959936892964) (lf 125907840344261) (lf 125907840344261)) (lf 1675405039931916340) (lf 7379409283991684235292)) (node (node (lf 3959660571) (lf 7453223273088327909388) (lf 3959660571) (lf 3959660571)) (lf 14027432137) (lf 9445872513899808129212) (lf 9371864810638310735902)) (node (node (lf 11342766245) (lf 7453376396575170412558) (lf 11342766245) (lf 11342766245)) (lf 8389369941) (lf 3522875) (lf 9371927876426256826426)) (node (node (lf 12416524441) (lf 891802890870751254) (lf 12416524441) (lf 12416524441)) (lf 16712081577) (lf 3473785) (lf 10804740116))) (node (node (node (lf 112161729937549) (lf 639585915219591176) (lf 112161729937549) (lf 112161729937549)) (node (lf 13490512069) (lf 1107993268392067114) (lf 13490512069) (lf 13490512069)) (lf 8121147479) (lf 8043600157037493141532)) (node (node (lf 121508719730829) (lf 78067070566414) (lf 121508719730829) (lf 121508719730829)) (lf 134155184283844) (lf 2105593) (lf 9372026945722454507560)) (node (node (lf 1062952877965025420) (lf 1745010708) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 6375989279) (lf 3211591) (lf 9372063014101892137072)) (node (node (lf 4094009373) (lf 1107994367903711254) (lf 4094009373) (lf 4094009373)) (lf 68727060930605) (lf 3473791) (lf 134151224066070))) (node (node (node (lf 82209907356971112272592904) (lf 7453223270889304653832) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 100344827939109294114947084) (lf 909834882371895364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 113643749955258445950812216) (lf 9150566931048665137180)) (node (node (lf 122058542678175) (lf 78068144357390) (lf 122058542678175) (lf 122058542678175)) (lf 135254830145734) (lf 3277077) (lf 8043618181331607306286)) (node (node (lf 7583703057) (lf 909817289648668692) (lf 7583703057) (lf 7583703057)) (lf 1827033) (lf 3359063) (lf 141296639590412)) (node (node (lf 12819325087) (lf 107756703268890) (lf 12819325087) (lf 12819325087)) (lf 139104127393965) (lf 7895981161854204739600) (lf 137449758998554)))) (node (node (node (node (lf 92369178460297) (lf 111061479538730) (lf 92369178460297) (lf 92369178460297)) (node (lf 1515681) (lf 134148203888666) (lf 1515681) (lf 1515681)) (lf 13577380161132188794928) (lf 8855148807692109463576)) (node (node (lf 1253401) (lf 1098955282677137420) (lf 1253401) (lf 1253401)) (lf 13893165199) (lf 68727732084845) (lf 7379535385880762466334)) (node (node (lf 125356406538405) (lf 747675608972312590) (lf 125356406538405) (lf 125356406538405)) (lf 67626072629275) (lf 3506473) (lf 9372062982216054931510)) (node (node (lf 1107989974287311014) (lf 1108019656671526932) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16443613413) (lf 3457393) (lf 1157532865903755278))) (node (node (node (lf 3020136461) (lf 141300532396102) (lf 3020136461) (lf 3020136461)) (node (lf 1630279) (lf 909817290185850916) (lf 1630279) (lf 1630279)) (lf 134706483601589) (lf 7895918118056491204636)) (node (node (lf 6107160603) (lf 882782497342308364) (lf 6107160603) (lf 6107160603)) (lf 185823505596499) (lf 14093889002893577273406) (lf 8043735266125826129950)) (node (node (lf 1342104577880981547) (lf 9076689875064563744782) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8389369885) (lf 3440961) (lf 9371900864724097204300)) (node (node (lf 34638576050203) (lf 1107975676205760534) (lf 34638576050203) (lf 34638576050203)) (lf 136355549839528) (lf 3219847) (lf 141303082745876))) (node (node (node (lf 1171471) (lf 74768535683080) (lf 1171471) (lf 1171471)) (node (lf 7969930299079227113608) (lf 1098987168514752554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140204444672243) (lf 7896044218846057807900)) (node (node (lf 1302559) (lf 78070828662798) (lf 1302559) (lf 1302559)) (lf 52232641470535) (lf 3416479) (lf 7896125292435443646508)) (node (node (lf 25841409253391) (lf 129749620015124) (lf 25841409253391) (lf 25841409253391)) (lf 14967070879) (lf 3457357) (lf 137449759055994)) (node (node (lf 12685058221) (lf 1107996566926999574) (lf 12685058221) (lf 12685058221)) (lf 1639378441399271468) (lf 9297843639466133225488) (lf 90168610816026))) (node (node (node (lf 79724190736521) (lf 7305793433487435923464) (lf 79724190736521) (lf 79724190736521)) (node (lf 112713566560397) (lf 8707773038774536716358) (lf 112713566560397) (lf 112713566560397)) (lf 16712130777) (lf 9372080982320913285148)) (node (node (lf 270367) (lf 78070828711950) (lf 270367) (lf 270367)) (lf 5973385241) (lf 3408153) (lf 9372080992216517935150)) (node (node (lf 1990837) (lf 107756703268884) (lf 1990837) (lf 1990837)) (lf 1810649) (lf 3440987) (lf 1157516373094875148)) (node (node (lf 12819226783) (lf 129749620178970) (lf 12819226783) (lf 12819226783)) (lf 9298240007367613317292) (lf 7379535378184181071888) (lf 141298250367012)))) (node (node (node (node (lf 900812294652559497) (lf 129753177489450) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 2105505) (lf 891802890870800420) (lf 2105505) (lf 2105505)) (lf 2007283) (lf 9371864807339775852568)) (node (node (lf 84628054252200188107210760) (lf 747674506507796492) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7583965261) (lf 114852675792889672658419804) (lf 7896044219945569435678)) (node (node (lf 11678318759) (lf 891790796242894862) (lf 11678318759) (lf 11678318759)) (lf 137453853442267) (lf 3391789) (lf 9298077849736501100602)) (node (node (lf 3825541145) (lf 107756703137814) (lf 3825541145) (lf 3825541145)) (lf 16443547813) (lf 3178869) (lf 88520216166414))) (node (node (node (lf 42333143965709) (lf 1157562556476244038) (lf 42333143965709) (lf 42333143965709)) (node (lf 13826064583) (lf 882796790993469478) (lf 13826064583) (lf 13826064583)) (lf 139104664461525) (lf 9297870667660967264284)) (node (node (lf 15944730714125) (lf 1107962482066276364) (lf 15944730714125) (lf 15944730714125)) (lf 64327135158293) (lf 9445881521099733975230) (lf 9298140884738121613342)) (node (node (lf 59926403964941) (lf 9002920913168100835342) (lf 59926403964941) (lf 59926403964941)) (lf 14832738461) (lf 3547567) (lf 9372081008709192351820)) (node (node (lf 11585104751533025091610) (lf 111055640805398) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1941739) (lf 3416479) (lf 141298384551958))) (node (node (node (lf 113260302041231) (lf 909801896485765128) (lf 113260302041231) (lf 113260302041231)) (node (lf 128656686547147) (lf 1126010965704917034) (lf 128656686547147) (lf 128656686547147)) (lf 140204444672183) (lf 9297996768450533867548)) (node (node (lf 34636696870927) (lf 78068144324622) (lf 34636696870927) (lf 34636696870927)) (lf 65427317907479) (lf 3547567) (lf 8855401020266358947884)) (node (node (lf 855780697969049742) (lf 107756703137812) (lf 855780697969049742) (lf 855780697969049742)) (lf 17114587295) (lf 3162451) (lf 88519813185544)) (node (node (lf 4228341815) (lf 891802890870751258) (lf 4228341815) (lf 4228341815)) (lf 130307900154029) (lf 6862891436130552741904) (lf 108862456250394))) (node (node (node (lf 46731190542357) (lf 891787498513547272) (lf 46731190542357) (lf 46731190542357)) (node (lf 8117504253868195217548) (lf 9003074066341757288518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827377979451) (lf 8043555122140730982430)) (node (node (lf 1319071) (lf 6125057700878335901710) (lf 1319071) (lf 1319071)) (lf 14564384981) (lf 3375389) (lf 9371864822732938641460)) (node (node (lf 133053390700724) (lf 134148203560980) (lf 133053390700724) (lf 133053390700724)) (lf 1777825) (lf 3375457) (lf 88520081948684)) (node (node (lf 499761) (lf 909834881834975258) (lf 499761) (lf 499761)) (lf 16174932143) (lf 9371864802941729341456) (lf 1157554857613033508)))) (node (node (node (node (lf 614413) (lf 141303753916458) (lf 614413) (lf 614413)) (node (lf 178125984563269) (lf 1107975676205809700) (lf 178125984563269) (lf 178125984563269)) (lf 2007157) (lf 6346391615862070296604)) (node (node (lf 972878685320454280) (lf 1062926485121351692) (lf 972878685320454280) (lf 972878685320454280)) (lf 7583965201) (lf 114852675792886373586534460) (lf 9297996769550045495326)) (node (node (lf 22542605918217) (lf 1107963581577904142) (lf 22542605918217) (lf 22542605918217)) (lf 6241869909) (lf 3359023) (lf 8043744288718243676218)) (node (node (lf 16711622839) (lf 129749620047894) (lf 16711622839) (lf 16711622839)) (lf 581671) (lf 3375481) (lf 1157559254183215118))) (node (node (node (lf 112711552868493) (lf 1157560360003092588) (lf 112711552868493) (lf 112711552868493)) (node (lf 44535120453701) (lf 891820483057057834) (lf 44535120453701) (lf 44535120453701)) (lf 9298276040562678857908) (lf 6715398554930970476572)) (node (node (lf 51129237069837) (lf 9076689873965052117004) (lf 51129237069837) (lf 51129237069837)) (lf 1098999269854716100) (lf 1056889) (lf 9298275992726942973982)) (node (node (lf 130303739076749) (lf 1107963581578231822) (lf 130303739076749) (lf 130303739076749)) (lf 8523604059) (lf 3260741) (lf 9372026971011221946454)) (node (node (lf 4094124061) (lf 909835981346619414) (lf 4094124061) (lf 4094124061)) (lf 1925323) (lf 3539325) (lf 141300532297750))) (node (node (node (lf 1187857) (lf 891787497707880456) (lf 1187857) (lf 1187857)) (node (lf 59928551710789) (lf 7453376426261984362564) (lf 59928551710789) (lf 59928551710789)) (lf 1144050661371822294) (lf 9371864809538799108124)) (node (node (lf 86441664369572614550798358) (lf 1098956382188781582) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1108007568621101254) (lf 3457297) (lf 9372026947921477763116)) (node (node (lf 3288702993) (lf 134148203429908) (lf 3288702993) (lf 3288702993)) (lf 761945) (lf 3293523) (lf 1125988426656464904)) (node (node (lf 4228309023) (lf 91262283989018) (lf 4228309023) (lf 4228309023)) (lf 132507057627309) (lf 8043492064049366286352) (lf 17247649818))) (node (node (node (lf 1243039680132513813) (lf 9002920909869565952008) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 52232104534087) (lf 140204713140467) (lf 6862999530218191224862)) (node (node (lf 1351717) (lf 7453223274187839537166) (lf 1351717) (lf 1351717)) (lf 16711884953) (lf 3490077) (lf 9372026952319524274228)) (node (node (lf 64325524299797) (lf 1107993268392067092) (lf 64325524299797) (lf 64325524299797)) (lf 1925349) (lf 3490145) (lf 1157562552583929868)) (node (node (lf 1564857) (lf 108857154650138) (lf 1564857) (lf 1564857)) (lf 139654084772046) (lf 9371927853336512643088) (lf 1157532867514368038))))))
set_option maxRecDepth 524288 in
private def p16684 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c3c2628711007a1b241e384b902c2103c2c584cf0a2e00fc55b883d08461bcc0e48211041604f41dac0ff030d00f6261803f098e1c3c19384c50e220844105803d08461bcc0c384c9098e042c08383b48657086c16440e989ae144201ec4c3098e1c3c10e8613033600fc264870d064e1c1c178829b156e131438884b906f20dc441e846b078a169c38484d30a9603a4121803d043609ea074c4c3043a184c19387070002001455785ec807f13242638327065500f601684c309921c34263870f064e1c1c178829b0972066c23585a309a200fc07984dd0c9200f42f6816700d900fe01684c309921c34263870f064e1c1c17884c50e2212e455a80e9078a17b401f8708843b0dd410b8211013501061938523098a130c38884c70e1e1c2c21084c90e1a0c9c3838ab706f20dc4108820b043a1c2413d802d081220f41e386c9007e01042f686490d1a06640ca8abb0d85102626484c706570e241d6421d878a08744144327956e130c263870f09921c342628711064e1c241e2832b0e16108441e838915810cae21f821b0986132438683270e120a5c2628711078a0cac263870f097208441058409005a09a42a6854f099e134c2c585bb081e07dc0b08165093e1b24361841f08462aee3798aa7820e061a204c4c3064e1c24204800106f2085c10a8073154e17b221fc37506e20b02193c4c9098e0dd41b88327087e08941d78389057d10fe26184c90e1a0c9c3618409000213143888375042e084455d83c70d922abc2f68003087d2aee26284c30e22131c387870b08422adc41e838915890c9e1938ab7157620f41d18abf158b131c2628ac1882e10ea55fc37506e22afa55dc4c3098e1c3c262871106ea0dc420f84210e161d7611282c8864f10240008ab70986132438684c50e220de41ba8371078e1d743648aaf0bda0c9c13d802d00821924346870b15762b240744abb8812000426184c70e1e0dd410b821105ea10fa074c4c509861c440e5832f09921c3414f816701ea131c38784b9042e03a2346c4c509861c440e5832f09921c3414f816701ea131c38784b9042e108417680e988d616842d184cf09a213e426e857b018601a41b180d9009e03a434643278986132438684c50e220f1c364875d08120004263870f09720dd41b882170422082c10d82250e161084176832708d616842678563057a027c309807715752a9e26184c90e1a131438883c5156e1dec01b8aa70c9110261ba83710eba102456282c08ebb130c263870f06ea085c108819b159e10fe04f86128813130c263870f0e160bb42628711084213243868409078a1c241e386c9156e12e410a820b08d6168c26884dd158e2abc3ae85ed0712059c21f8ac10296041c1d74ac78986131c387870b05da13143888421097211ac2d184d109ba13243868409078a1c241e386c9156e0de41b88ac71582093413d4ac1805a00fc2f680f51581102655b84c3098e1c3c264870d098a1c4425c875b158e10242c684d10b462b3c566870b08420bb42354acd8986131c3878ab70eb62b3c12584c90e1a2b1c204858d09a2142c4188acd05ea184c00686c3073e048a567c19903361b0c0068612959b2adc3ad824d098613243868ac70812163426885a3098e1c3c25c837506e22b2e2358ac9883e0b22204c4c309921c3425c8408958f05940b386c3001617b2562cab70986132438684c50e22089438483c5049a1d6a561c16715830a7c0364ab7870e0edc26184c70e1e1324262837506e20fa455b82ed05e21c2c3838abf844a0b0255ec167053e103a55cc1c5093d2ade26484c5076e0fa41f584c306e2085c1058ab715722aee324804101992ae61e184c3098e1c3c264870d098a1c4425c8375042e084419781cb093e2ad42da81f90332066c26786c30c26162c04f840f001a0a6c3834ab78986131c38784c50e220dd41b8841f08420b0c3854ab583960cbc235849f15671684558c5b70b692abe1bc8217042a00fc0394aad898e13241d74aab8a0e15062ba854089eb135c27a4aa990321dec09987f6954f0dc410b820b01992a961de848695470e5c53fc41714fd2a8626484c5076e0fa254fc181020903a6101836b01d10d361c6810c86630d8c25685c10aed0bf607c80ca848b0e34087422d85460d34198824506fa094c17e822c953b089419a827686630cc4199822c953714b40fd4245854609141be4a91952207ea54cc41308c109161228290952f135c2c14a9589a2168a549c5b70a2d15fe2db856289ab13542bf83628a370cac1e5813d04d2146c2a8c5810aa12a4629585c18b861702276c5af09d9148e1c5822a813b03ec04e8375043113ee062818309f6169429147fd870e0e123fdc7fb0ffa0862284c2af0a1213b2547c38b07092a3620e8384813b03ec04e40e381ee079c0714a8b883a0ef41c244b1897612c2544c5b709f12a1e260840d0b6307ec2c785910a61159e2db858a8ab7156c2ce85b08abf170c2b344cb855a157c21484cb0b35044608884c90986085410183bd07fe10040ab828d0fb71f6c013802910211f6e3e9802b0fb514262d78558899b1334284426d899213141364a858a72155a272c5ad09c92a0e2ba855e8abb16242ae426d84da0fa2540c0b700fd140e2d6850294ff131c2628185087914e62d6853880b301bc02c45478b5e151a28ac59d0a29) (q (ReplayFast.packedGroup 6 0x1804309841f08461bfc0e48511006a1b7c0838245098613240ca84cf0a36099439d41c98992130c28d873b06f2085410b80cb00e618042a684c50e920cbc1ba83710422149404f82c90c32086c112800d006e0a640e482688c2713242618195099e146c39d85b509f213143a481cb065e12e424f83c30c26099429241c983921d4408380030d8d149626184c9042e08441ba809f0c3201d437f8379042a032c03986010e5a09142928107006a1b7a309c4c309920de410a8217019601cc30084c50e920cbc07883710a2200dc026827b044a1cb426184c906f2085410b80cb00e618041ba8211013e1d4c00286188a37130c2648379042a085c06580730c0216d42b184f9098a1d240e5832f01e2131c3a384b906e21084176849f0786146c28882bd006e086c13d804c8a3713242618375042e084403b851a8a4b130c2648379042a085c06580730c020dd41088751000a146e04f861884cb163c26184c906f2085410b80cb00e618040ca84cf0a9a13e4262874903960cbc078837106d6146c10d8225001a00dc14c80c30ede099408882510efe0c64292451b86ea0dc455182c8832b131426184c90e92072c07880cb098e1d1c25c837906ea0dc410b821509de16840ca86ff043a186417a819b012e0254000807700e61cec3008003000a1b1c396861301fe041c36f80351596057c10d8225001a0a6428d4613897208441058187083e11aa0cac4ef098613242638747032a14b610e861887db12e42354195832a03c417a80750129032e26284c309921d242638747005a087430c80f305ea066c1f686ff019603ac29645f781e60cbc03a851081971324261821d0c3214bc35e80830e7e032c1ba836b05c6010626384c3031a01021f6c0cb0b1e17b426184c9043a18640b685f7007a184c1f6450d8b22143226dc0f309b5184e26384c315310fb626184c709921d1c1ba836b0f920b8c1f644f18b4a13c2297c36b042e080c073452d8cda0cbc03a851109a202520a7c52f03f5032e26184c9043a18640a784c50e92131c3a38371042e082c2fb86ff084614b43d98075019619b2296c21d029e130c26486190bee131c262852d071210f2296c4c909860dd41b582110406104c0c782e30a5917de26484c306d6085c101816d007a039c04086bc8bdb084410581868acf0e2c1d6414f8ace1edc3dd814f0f02130c264828f046e0ffc1db83bf048e1f043e2837906e21ef413a825f0019053e26484c3042a080c027814f02ae1bb22b3c7b7073e1efa2a5c0f3013201b427885a509b914b639f808500791496187874489e7170c292440f8b0213ca0adc15b081d14861db83ea8a2f13242618155080114460e580c48a03108c55c403f8992131c01f44df89e216942bd44d389a6137a27dc5c30a01138e1db840089b7026426880c4856320c441d82d1107d05860b081c98992131426181c905621d2226bc0730c011126170845e87db112439f434d898e1314261874b08921d02158c3c90dc90a6e26484c5042a082c0a083ec8393132426181c8848b132426383b283930f141e586de82131324263837906ea093c1d6400d801a10fc26184c90e66131439b8109078e1b440b0c20b042a050a084c43f001a1fdc26384c50212144441e8389082e10f421d81790562058408e81c51052093411441c58446060e555810282c310fc0068511107a0e24556410b8992131c09483ae821310fc3ad84c3042a084410582030f8a027430b80910f5d037626b84e2809b085400684c3087e131439b84c90e66082c0a586d1078e2aa2006c00d069a013400684c70992042a026c245001b013401680ff0986131c262873709921ccc25c800d0e560a6c06e86d102120eb206ec161078e072409e840f0ace145a006c04d005a03fc26184c50e6e132439981830002002c2fb80f502ce0a7c03684db099e145c00686f7020e1b441e381c9027900362618183001a185c00585f7098e1cd42628737084603720c1c4c3098e1cd4262873706ea0dc40c1841f08420b0c3974183809a00b407f84c709861cd4262873706ea085c10880eb0cbe012c19781cb020e1bdc0ca818300ea152a0c1c0f109f503ae10b83710416032a06ec4c306e2085c10580dd00ea032c32f40dd898e130c39a82f5032a131439b81c509921ccc14f816701ea013401680ff09720dac10b82030306148426784db09de14b4034809503f6013c06e80eb0d4d16de1bc8217042a002c039404d89860e3426384c906e2085c10580cd0cbe01341d7454b813e185a026c4c30a961bdc21f84c50e6e13243998379042e0854083812b0da201cc02685f68b1f0e3426484c7024e0eba2a5c43f098e130c39a84c50e6e108c2a58aa31079152e105843f042a130c2648733098a1cdc1e381470da1042e08583ae8a47087c55581008a23131c2618735098a1cdc108820b083e108c0c386f689a313e42db84ee887f0e1c55043ef89a6163a1f6c3ef06fe0fb2026c0b502620f1c01a804d0ef50c9e26484c7075e00341d642f18992131c1d640418836118201fc387075900f626484c7098a130c25c837506e21c44386870f064e1c1c14d82f1008200fc01e86c902c20f1c207858d09a2152421f832b8656090a21fc43f005a130c10e8613064e1c1c1bc8217042a000400280730bd910fe26184c90e1a0c9c383829b098e) (ReplayFast.packedGroup 6 0x15ec1b1440d8af20d8a204c57706c507ee29981fa81df14c40fd40df81de037a070c0ef01c101ae07a806a813f03ec04f409d81ea02721f6c4c1157901c607e8070819303e406440e781ee039a04dc0fb013509b61dd826c869b13142544327898e11c2072c0f701c90c5626184b685f7131425342f1898a1292176c4c509450b5e2d2850a858307ec1b18a970a690af629581fa854f07ec29b8534821701bc02341098216042214dc5c30a3d0a5e1cd884284cb11ec23c8000849b1314006871708ea1c52122c6cb08ee1b72112c05100a619ea10ec0f100ee065c04c4217885610dc1c241c9854e0ccc1be41a5898210320ccc4c5034a10cc238416183961272062c0f1038e00d406240eb83360bd41b184df0129027e17d809a8003131426180eb0cde027c00084c509860dd41b882c90e7a058403b821d0c35058626284c300020dd404f837105921cf43d981610f51027e1128001098a130c263874b042e0dd410881990f66093404f861b03921cf4212870102da14bc38887a501021b02112c4c50986085c1ba82110332093404f861b03921cf403b80eb0cdd0726000826483330e2c17841958992131c1238566831f0664092416185661eb20adc26f0089044e03b832909b503362c084e0813b059c14f806880030e2420f84c50986131c3a584c90972085c1b8820b013a10240ad80cd0cde058430d819b05ea11ac2d185a509ba163400085b7075d000607880010076131426184b9042a082c301800f02ce0a7c55e812b022601b20b0c09d07120c9a0adc09d07121314261815b064e186a0adc02d013a000420f84c50986131c3a5803b097203cc0cd82f508d6168c2d284dd02b62b0c301415b898e027420483890992002c1d74113806a0f0c0a586e4813b02742048247098a0dd41c484c706e2105c160843a813b102426284c3098e1d2c20f821704220dd404f861b033612e417a846b0b4616942c68389007613241bc836b0406093c1708a7f082e10ec1128737052e065404e8711031e0ebc08986ef02b60f0c0b04195898e130c22f416b8826032e1c48384813b1314261834d013a1d02060c58109fd027604287c880e7105c1c2404d809a19ac32c80b10c71013602686a1014a1c9a026c0ab01461ae201ec4c909860ffa01dc20b01960dc410b84c3099200ec066866c8077032c26184c906f2085c10a82110416080c0ca803b00e602743008619007a003401b875101221d9201ec4c3098e13243a382150406082c108803b013a18641bc8217019601cc300803d098a1d2402680c10842108c39d86ff153a1cb412280050ea200d455386de81830de4065803d06e209e41e184c3098e13243a382150406082c108803b013a18640cd82f5098a1d2425c8ab4809b0de4065803d06e209e41e184c3098e13243a382150406082c10881950076027430c819b05ea085c0398601098a1d240e5832f01e212e41ba836b083e127c2da84cf0af21684233844105c61cfc16a82d70ef21d640308362807700f40ca84c5098613243a481cb065e032c263874709720de41ba837106d60004060873b043a186417a819b057a107c01d804d153a09e41e1849f0b6a133c2d0846708820b8c39f82d505b208e4417403b81e2131426184c90e920cbc0e5816b0392030c0658215041600ec36f81470196097415e8aa305350af626184c90002030439d826586ea0dc416141c98986132400080c10e760dd41b881c9083e0b0a0e4c4f9099e168426184c9043a1864263874705ea066c1f6416b807a1324261837106d6085c101816a818300f426184c906e20dac10b8203018205ae07386bd014a0c543a240c18986131c2648747098a1d240e5832f06ea085c108826505da03c40cd807701321344060403d832a032c26484c509860dac10b820301ce1af40e48745014a0d043b5821d0c32020401e82bd00ea1bfc22d87e9078205ac243445b898a130c264874908f205ac39442bd8986131c264874703360bd4262874903960cbc07880cb09720de410b8215018213e426784ef0af202641b1800100c2135a0e4c4c309920dd410b821104ca130c264820306d6065410b80e70d7a13141ba83710106020439f803d03920c5c17183c108b61212132c09b0c31072626184c904060dac0ca821701ce1af42628749098e1d1c25c837506e20bd40cd808301021cfc01e82e3062e110423981c9084605ac37f41c983960cbc24d8ab308cd065626284c309921d241978195099e08440e484b9098e1d1c2da82650786140437f820b0396127c20f818684cb149413284c30992032c10582150392052c36f813702721fba132c4c3099207240ca84cf0b6a13143a481cb065e131c3a384b90a02127c37f841f0bd907260e483931542132426184c50e92131c3a381cb032a133c2da832f097207241e1849f08421cec20f826506ea0dc43ae41c984ca06542678563098a130c2648749065e032c263874706f20dc40e4827b0436089439d842105da146c15e41c9832a133c1ba83710a220724160452581961d9a0e4c1c9049a0992288c00d0b6a131426184c90e92072c19784c70e8e12e439d842105da127c292856309f20cbc078851104c60af2292c4c90986146e03b852c84cb072409582448393065426784f9098a130c2648749065e03c406584c70e8e0de410b821500e6))) (q (q (ReplayFast.packedGroup 6 0x8ec1a5803e86a714ac24d433182aa046a17fc3350015087e120821e807f0be401f426586aa0d5c203422d896e1582105c20b0445085612e822284172a1415641ed90560e7c40041d5830a05da0e9c06f021601140ea82fc83930cbc5588a891526127406181b5027505a61a981ed08ba0c52084c2ff013503d617d80cb877a011e065834c808310b40e98385077a0bea000c00102d100fe00081c8807b0004116400b86fa00063ed800b07820004546400b8fb6000426484c706620e641c1852d007a09f41e482650016203440a803f055e15641d68547047a08d201fc00b073220541c187db0a5a203416987ba801701043ed83990706132426184010a5e00f4146852d066200fc262837506d60854105858f0286105c20d82df0016008c3c8879f0f421e6424782d10db1002e1058215007e1f6c1cc83830992130c200852f0b1e050c01e828d0002131c1d683af001614b408480f504de011a020c7db07320e0c296803f1062106c02043c987320e0c3ed803d051a00fc1e4881900461e6a1e4c7db07320e0c29683c9101a0e6c20d881e87930e641c184c9098610040a68001098e0ebc08e83c9026a04bc289850302010f2626487db07320e0c26184010a5e163c01e828d00461e1a1bcc00d0d6d002e1bc821500150f16052865687331f6c0008395877e0e121b8c6e90dd611d4373418383060882198c331106e1f6c1df852c866320843ed839f100a0efc28b80230f450afe1a481e50661093615984d6848b170425742118cba1a9405187148407187c33b80ab0ce9044603780108077030c04e84d309f9003639280a30cd10006000800d06fe132426183ff00761e5414785170a6900ee000800d00462042006c02b007600fc000837906e20dac105820302221f4c410831903720c3c006838b04e90036262800d0e6211dc126403b807e206400084c9098a0dc41b582150416080c12f803b10120e641ca8143103a0444410848f063206e43e9830f0e860f24122411186fe0854108820b040604443e987fb0a2e00843c542b1952a1092000c54907020dfc000852d101a11241cd881e80030dfc2968000852f140c08240018702131c2618001089220d414b82b10896111c37142b1807e20c409a838d0fe10a5e1b583750702000422482df007e20c429b837107160e241c68823057e20cc3f882b3026a1b4a000c381089200fc02080010702112409a839b071a1fe2000c36b06ea0e041bf844905be000429b84c909860ffc146829705a20ac214bc4c306fe13241ff8381098a1b5c36d8445078a1b3c12984830daa11d414b4445807e01061cd883e800313142648041098e1b84000838106fe130c1ba836b08920b7c36c844507fe0a34158c0230f4101061c6837f0992130c1c5838908020dc41ba82bf0a6e0e0401f84c506d60104414883d0566112416f82b10e71112626384c306ea0dac224404186fe14bc09a804107361fe22a4c03f042a082c1c681428a6f0dfc26184c907fe0a343cc8023102900ee01d83c50001148634b8687010a182a1f5c4750d410e8e13782568723003c1d1801083f3050c021419588320b8a07acaa901ea1fbc09b876c81eb04d409c8772807f03d411e803e81eb13242628215041603d41c88195076e0fac1f482730282163c0fc852100562032290c2150422082c101839f00561fea0fcc21501ea065410584c9098a0e441db83eb07d209cc0a0858f03f214d221fc181020503d626484c7098a0de41ba8387075e0eb408e80f50212093c09583b715420fac12e8131087e148c3f5839f0fe110fe0848823073e1ffa07ac43f04ba07e407a88270056202207ac4c709920e1c1d780f50b1e047426285370262148229bc1f90a6e148c01587f28a6f148c3f74535905a0e7c4014157871e0e1207ac0f50992130c10a820302ae0edc14783fe8a670edc1c245318a720882297c4c9098608541018157051a0ffa0fcc1f9077614b626484c3050e0ffa005c00b00e114ae558840c89c70e7c3fd41f983f20eec26484c7098a0de41ba821504160e1c1d683eb07d20ebc127827102560502136c2d309b107e61c8826c81eb132426184e280d703d4215842509a613c403581f9013114a63c6878f06f90ec611e83b08a4f023c00a452595622a6a10cc071008d05a60e781690431147e3bc8777043114763ef87dd0431146e12f84d88a330acc2144511952212ba285c2ab047a0b2c11c4501824e045a142c25f0445067e0cf832684930a14124823689ff01140b481d5028513e61de80cb882a032a277c135020913ae1f781a489d311fc1c244e784be0ad411144e182aa045a26fc28f046d136615a84d785561346542822288d7102c1f7842a81d703cc075411385de044a10ec2ef0439058625e816088d312fc23540f1897e11a2061c0f1018512b625d84ac895f12ec25744ab897612aa032c0f500c9019e07a806688cf12fc2334499897a1262036c0f500d901a607a8068813303cc04c409581e6025204bc0f3012d126e25e849a893f12f424f4497897a125a24ec4bd0939102e260840a899f14dc29344b98a6e147225bc52909d512a62ba84e8894f16442a744a58b221462251c5a50ad1121e2d28548890b170c2b644718b12166222fc58909cd116e2ce8584887716bc26c44378b5a165a1b1c58306c510ae2be8362884b) (ReplayFast.packedGroup 6 0x25a141c4330699067e07b80a301fa177c0df83770332067c1b886b7083e126c14185ba85b70ddc1b6820108ae13240cf429b80ce0d32141c3ef05cd054624d86b681eb001414e80a78132025e05b806c80a3029c02840858006058c224809880a303e4028806b0cd1020622184ac80d70dcc10480f480cf0db4100848102d61322028c0f701f218c40ed80fd0bb20ac424681c100ce199c0cd82f500d62a94028815902ce19041fa866480a31234552819b097a03e407e85d901ee18c407682a7057a15542ca829b09622a1c33283f307ea1984320834700a20a0c1cf815080d703e407b806306da0804420806b062a013407b80f90c620d2425e80fd0bb203b4040866502ce0a7c15382c10b561254234408181ee03e43188349097a03f42ec80ed095e17142e485cb152a0a9c2348159092a190426a83f705261982035c4bd01f203f42ec806301ee03b422080f10b3e16ac2e082a702b2059c320866507ea12ac0264067891a0ac40338aa500c603e407e85d900d61d7c00280030cb60eac31d406b81fa03ec03583ab001d01ae07e80fb0021019e246837706da083c1008067062a0c9c1de84150911019e07b80f90c620ac403184570c8e020425987ca80c70db407c820108e6019c18a806b08ae11540318097036a0ac404280a30cc6191c04387b8810b03dc34486b1010a1ee204bc0f706e6082423982fb0d321c9438f8705010e1f0c247846d0f8d018e239836d04020c54220837304120bec07b80ed01f60c0c1868307035a11741e284bd00c6029424885210d2e0bac21284a305b5018e25e80f701fa03b407c86250bae191432780810322077c17582db0f8615ac2af849309ea0af42048063012d06b607b80f909e501ae0338373041211cc17d80f701f201ac0d684f3816202ac23c8636835b11cc1b68201062a110407e80f909e606b424880a50bae0a7c149865307e6192a0d6c1ad08b914be07e80f70bba059c34d44f381ee03e434e80a50ca90f1607b80f90789124607e80f70bba0a7c149869b07e61a4a22ec0f701f203ec30380a50c1506b6183830301da06920c5c09d016e0252035c47306da0804033831508820dcc10482fb01ee03e403581ad036612440c583458cce028c35a418b8562110407e80ed01f212fc0cd82f501e2167c2d385ab09e60fbc153852f034a14c40518347068a03542ec86610cc6062c0ac83fd08ba18fa298c0fd01ee177c17381590d660fd433d452f81fa03dc25880a30bbe0b9c14986b307e61aa2258c0fd01f2176417382930cca0fcc3304491836a0dcc104847305f603dc07c83710cd2124440b437181460cbc35b42b181ee03e407d860d014618220d2c4bf03360bd415880f080d703f407b80ed01f203ec34c85f10e4a194430a8723097a0cbc0cd82f501e2169c2d483ef05ce1c841f98719068e0a4c26a406786e6082423982fb01fa03dc07680f901f6013425d852d07fe1a642f887250ca218541a4832f034a059c0b181590e421b141b883a707520fdc39187130e320bd4002829d00a210ac03584d3016e019a0d2c0f90ca20dcc104847305f61c9419781cb01ee1a641a481e501f6185407e85f1097603b40d282a70b9612c4297872108861c8c1d28713053a0bcc160452f81da0a9c2ca80fd05ce17c20d2c0f70d320d2407d861501fa17c425d80ed032e066c3628723074e1c8414f83ab034a1c4c2c982f309a914b607b80f908f611dc1bc43ff81ee03e423a83c5878a1a7a130c7d90ed209843f043a189660ef40c6841b08c204641d0838483f3084c10480f901fa07e21aac8fd073e23da0ffc237047608f416583fe83fb14b44b482b51449079e1aa80e703fa07fc0f581e7030e05da296c2b3056e258a27cc34b05c1132627c8314854708e4151823a82af104c0ab440788320ee42454235880e08d2250c3b9082a1284244447d856a088429f855d04ab0ad4156413382662a04082845f0a0907b6156855b08f901ce039825501fa03dc02b8055051e05540f6444b86f60dcc13a804484ab112c039c25500e6094c07e80f9099109561468072808b03f407c804480e701cc07e80f904aa147c264c045075901ce264838900e5132626480fd01ee015c1d6c52d0759132612b825d099203f407b80f90602056c02b852906d6206c011879c8a530ddc1b6837b06e614a401188068a5b007400c87888a570dec1b98a8f070a0e1c13d451f81fa03dc02b451781fa03dc14480568a27123c15c81810851138e08f85228993131407e80f701f213243cb8813003a138c10782090426080428f44fd8fae09043aa44e3808a094c02b44c98042008c3e8444b8896131e01580250f11112e40780230f2507b60f6844a803f119c00f44c58986203c01387d8898700a4241c02b0fa1119e015801d0ee9007e3b8801f101d112e107820904260804271880a83db00ac0f6444989e2053a222c28d00ad10b601587ec880f14c42a2440580ee01d40c143ad8ec2008c3b8419d88c20fc41d641498342067408c4145828a081c0a442e782ce0a7c0d242e585ce0d9c17244038336119a1ffc2ab150a08821e4c28904ad05a611d8403080a0ef40b443af877e0e661468256822b0fd408a438385a60aaa1bec2b904420dd603e81e9896e150a000c11903d20674000436b8566082a1abcaa5091610541a6403f846e)) (q (ReplayFast.packedGroup 6 0x145422d812f079e0f34033809d01ba15ca01dc00d01f2034c3aa87e101fa084c104805b028e056c3ea802d0fa20ddc1bd80230f06145c3eb84fd049e087c32d853d08b60f3c1e6832f007606fc38940d38426082402d8143019703f407d812b001d016e00687d1017a016a05fc28d0a3d02f607e80f9008501ae011878280c703f407b806280cf0c8c23c831080b700743b4401780d6005a029c00d0fa2010601587d8802f005c0204047808e11e423b86b8808f0fac34c404181ee00343f387e1008e123c3f18041078e0db410482130402014c03386990cea19e423a805b0d41019e1b680f70412084c100847908ee19dc33d86b900b70c541fd805a80a703dc00687e70fc2011c24787e300820f1c1b680fd0412084c10080bd08f211dc2ef86770d72014c18a80670d5102f607b800d0fce1f84023848f0fc601041e3836d01fa082410982010d32177433a847500a61a84349831500cf0fe402dc413070a0e5c0a1404781ee00343f3837304120bec02080470d6e1a7c23d81bf0d82016c03381b10fa1019e07b80fd017a178202dc0fb01ee18440c8819b0d160b6c35f4053829a03f407b827d00cd010600680f701fa08241b9804105f61f9c02980bf0d6e1a7c2f0847b0d820fd41f9805b00ce19f205fc0f706e6082402082fb001a1f9c02987e106da080424787e301961a6423a80bf0d41032e1b680f7040211e423b86b9017f0c541f8816a80a71a6c35984790d7501060288053008e003407b820906e603ec05f805b0c1e1aec020834c80b703dc1f9806b0d55014e023800d017e014413e80fd01ee034c1fa805b0f06032c2f080530cf9032e10483730195019e02d806681a70dcc10480f70d760d3407d860f0083010434280750f4d02fe246801680c7053402a404781f203dc006804700c618da033c0530f05018e1b9820905f60ef41a680f901ee03ec3028041042e188c31680790f4d011e07b80f90c621894006848d08f21f9c00bc3bd083a1222006c0fd01ee03e4031800d008e02c405585d1002e18cc0b3829f017e034c02681dd00cd034e05f80f9001a011c05880fd01ee02ac2e880170c660a7c26080ed04120dcc06982e70b261354191831f0c6e18b417d834d0902085a069c0f901ee03ec30282eb05ea18bc1818634817f03e40068047015602c407b820906e602fc0e081bb0c6e188c1a680418872010205fc047001a02c405580f701f20cfc026833d0c560ff431081d901f6181419d862f060618d40cd80fd0ba2005c31980bd853e059c0768a86802f003402380ab016203dc07c8017067e0cf402683f30c55005e0068047016202ac05f80bd01ee03e4035863703820c8c25e80fd0ba203ec302806306ee083c07684d5084a16f428784870936107c0698627000a090c10d80d50c6a0e9c19380170ebe12cc55240d5883e03dc07c837706e61084164862c81a7107c07b80f900d618dc07e85d101f618141078209074a0ea431a861d0846000c0b1818f076a188a05fc0f701f603e430282f305ea189c1d28634817b011c07b800d016202ac07c806b0c6e070425e80fd0ba203ec302806301da0d74149829d0c56189c1f983f7074a0134310863503ba05640cd8510814f13d406e80a6817712cc1bb836d05bd02e614f829d0d360e943474047801a03dc07c804701521892033c4af09d6171a028c20906e60ef41ab4047815e003607b80f900a21a640338721001a07940f0804d07ea1b9a006c0f900a2194407b869900ce1c84035800d03960cbc07d8615024a1c8c17a819b008e03f42f8806301da02e40268349095e17242e584d5054e0a4c0ac871907ee1b9a05cc0fd0be203dc34c80ed07ea0fcc373871902b20d1c14982c080cf03ec0288615024a1c8c17a819b008e03e432880fd0be203dc34c80ed04120dcc1098167053e034c00682fb069a019c05d81c3038e02e405e86f50d96152c00186c5020e050a033c0f70d3203e40f28067009902ee06a829f02ce0b040fd80bb017e0334207809d01a2025206ac16701a9034e0b382f50336072c06980d581b6036406a81fb019a103c0c540d383960cbc14f816705ea066c160836301ae034c06e809d016e03aa092c04700a203ec30a80f90ca203f42f880f70d32018c1bb820f01da08241b98283024a065c0c881930d8a1c1437a83a705b61c84026829f0692052c1a68327075600342208713065e0bcc15f414b81f6185407c865101ee1a64076841f086a10cc38e800d06520bbc1a9404780a203dc34c806301f208241b984bb097a1d3c026800d0902011a092c05108d20a0c22480fb0c2a03e432880fd0be203dc34c806301da08241b9821303f62a6c0a780cd081e03d455882d70e26115c3628003043a1c7422a834d001a0e941978161024a1c8407f829f078e01b4365802d0295115e02884690506112422b446981ee1a6407c81e503be013416d8704850703e4028865101ee1a6410483730386072c37a82830019115e07d861501f2194407e85f101da07ec07a83ab0e2503d620780cd05e603d222ac41f08620034197849a889303f42f8816302ce1b141d38720882b03dc0cb83ab0ce505461bb820f01ee172c2df84ad08820c9c20f843102a10c0e1bb836d041e080422a84c9064d075e07b80f903ae0774344809785b60132042c19702c6000c0fd8085019a) (ReplayFast.packedGroup 6 0x3f42ee8325001a0f0c07c8671000600dc20f838f0942018400b804d078a0ffc0e5849f0b7213c410e8695086a19fc03a87b4806f00ec0318065015603ec07b80a50c1603f42ee800302c61a7400683c306ee083c07c8327017201a4036802d006a00dc101869107ce0f5c29583c5089e114c2288419008e14843e5406981ee03f42ee8377017203ec305800302c60dcc26e80cd09e2121c2c9821d08161a5434d83a50d1e0bcc19540658076018c032806781ee03e4057862480cb018c059803a80c703e40318651007603dc056863080c700ec00683c301fa03dc03b82b10146177c033807900c607cc0d981d701760bd403480cb06e205842dc85bb09e2134c0428099016e00840324085807601dc05180f701fa177c158806700f2018c0f9800d078606cc0348371019605842de80f50d4616ec1f780030ce60ea41f680d680d300ec03b82b10146019c03c806303ae02ec17a80f701f2077402681d90cf606bc07e85df037e00341e180ed07ea035c14f808504060f9c3528037065a03042c980cd0aa21354034826705020ff435440c181fa03dc1f685de810b0a7c01a813b1526162c205407981fa03dc01d80770146177c00680f9098212f406b86b707b60f743528049006e1d32033c0fd01ee00ec03b80a30bbe05640b3867b01ae0fd407e80f7007601dc05185df02ce035c00680f902be080c1ef86a5006e0f741b880cb07b20f4c15883c3041e0824552804702c21df42de813f018217dc1c28683082e061a031c0f7007601dc05181bf056203b407c820906e6018c1ad835f05d60bbc17a82f30d621abc05d86a30606105402682a702a211cc296843105e1018e07b803b00ee028c158800d078603e403381910336064c34480bb0d060b6c026807901960dc429681610b7a02141a186b108b2018c0cf80d6810b03f407b803b00ee028c2ef80ed09aa0a7c03180d680f300341bb820906e60664219840705e1019e07e80f7007601dc05185df037e0ac400683c301da03e407782a7153607ec25284a707de16fc54480f500f2021406a80c505820dc4196821107b6019c06b40c5807601dc05180f701fa177c0df800d07860d6420580d7018a032c24e804707e60fd411286a8818b03f407b803b00ee028c2ef81bf056200341e180f907ba0f6c10186a5006a04f4062840504d103560768077037e2a6c03c80ef07de134c07e80f70076028c2ef800d078603e40348035006e080c10883df00a2035a03cc0fd01ee00ec03b80a30bbe06fc00683c301f20a6414f821101ae0f6c1ef80cb040600d40e44077807603dc050869880c30db410080d50629005e07b80f90076003425080d900c20294069804d067e12ec07e85dd064a117420f80ed086210cc34a867f05de01dc0c9801680c300ec06c845d001a128420f83c301fa03dc07680f90bae18940698341009a12ec06d843108661934321831f05de064c03c80178f6a0c3c18687ab05760eec00b85650afe1d8c27a840d00c2026206dc0f701f218940f28341078a0ffc19180db092d036600684a1083e00ec1e180f701f202ac05880d3009a11ec19f81dd01b218dc0e0849901b709142d940d981ee03ec07c8605086210cc316862300f21ed206bc0f701f2199405186b281ab104c29940d386da080418a83b702ad02ee01d80bb0e45032e01d80f701f20de205dc0f701f20d1204ec03b01ee03e43828687014a1912035c3fd00d5020e1dc83e109d101ae1c383b908221ff4035847f07d100ee01d87d080d70edc208840080cf059c14f85b100a1018e208800c80b70edc3fe4053851a096a028c167081501060b3829f08d500ee00e800d0ed213141dd801784e20962006c0f900c6003409880fd0085003610482130082050c01d800d01fa0dcc00b82fb0fce0144029805b08f211d42fa405b8be611ec301405380a200343f3837304120bec1b68201062a106c01d800d01f21f841bb80fd06e603ec02987e3091e176c2e787a7058601dc2fc4053841e08241098201072e0e141df87d906121472028c00d0fce0dcc10482fb00761f8407e85f10bfa11dc24785ff0fc6105c1cb818503aa0b6c21e4017802e014402983c104b600ec07e800d041e0824109820109660a1c3f287d7017617ec168851c802f010403182090426050c01d800d002e1f441bb80fd01f20dec262802302b61e0c3ea8517019613f412785ee802f005c1a084730082018c1048213028600b401d800d06e6019c3ec83c106ae016c19281bf01860c4424284f680b7076c1a0847300d6016c07e80f904120dcc191829b0bb501ae07e80f904120dcc0e081bb0bb617540c2834c80cf0034241404180c600b401d800d01f2005c1bb836d01fa03ec2e685e30bd2174c0ed834100820c940df80c309ee13ec06f80830bce014425982e280c700ec00687d10fc203f4104837b06e6084c3b48147026e018c13c82610bc9018e07c800d0076084c10481470fc21f443b4813701fa178c2f4804108e6174c0df8325002e0d040ed825100b70c442b984cf036d010607e820906e60bec3f384790bd500ee006803b09861f6412e83bf04b100ee07c800d0fc21f4407e803b026204dc0218768807700343e8804101f200343f087d1002e03f4104821300b6051c016815b0faa034c3aa803b068201ac128804f00c6145c3eb821f0a7a)))) (q (q (q (ReplayFast.packedGroup 6 0xfdc01a83b281270e1c1c08181012602cc05c80b1010e236205dc53900ee088a043c18d02ee1bc407180870d0102e649582d311b902ce05988d905aa24ba059c39b05a62382058c0a705a6133454f813511ad024e0c0838704a20dfc26c82ab0df609742ab82e504b2139429c843700ee110427c807f00fa0884213892b11ba0ba41968093047e03c413384a70b4d02ae041837f0f0a013405540af82520052055c8fd120224141c389030736241c1c0818d074205dc48488e303560c3424781ec814f15842a180a5855608cc110408584820882033c085073a243448782ab0aae14e41428066810b24e449f82ab0aae14e414283871289011e0238084814700ac48b409d926600ac48d4099926e00ac48e4085810a025e015802911cd021648c802711d9020e47f802b11f10206125823880f30b1c1b782c480ef0604281843700eb2a7c1e5851880db0e7c489406b91b6097c46e406980d2246a033c38712210146120811f0305011e0288047073e019a034c1351275019e1bf8797009a24a2032c8cf057224f2028c047073e0142031c25704b60974180820a80a30144030c2b3056a234a028c041122e009c475403b860200ea026c28704ae00fe01f825a808f242c01388e480830a1c0ff403b84ba096201cc07f153e02d4098804a806f03cc0d2400585ea001201ac1a90211005e0d3809a801b0c741b2831a800b066c078400381ee03e400683c30076018c00180ab016200d40268041000a0d641ae833d0c56005c31b81c1093a16ec1f780f901fa03dc2e883f300a218ca00bc0f701f200ec01a804d00c6000c05880ab001a0104002830506ba0d6400b80fb0c0a066c07e85d1097e0f0c0768037077211fc04183850c520f8c10180490072099c2a98771035e011a01bc20906e600da020c20906e611cc0d6803781a60bc2002c0f701f200ec01a804d002e018c00180ab01f602c430282f501fa174425f800d078603b401b81f103b2188403080050c6e12742de84d5053e0fd43194005801a005c25f803b00c6000c05580b101ee03ec07c860505ea00dc0f88035009a018403284b9035e07d407e85d1078603b4002842b07de019c31480690082080a034c0390275019e00283c301ee03e4033406181ee03e4104837306460c8418f86370c5218b41ea8083042e0bc201bc0f701f200ec00b8063000602ac07d80b10c0a0bd407e85d1097e00341e180370b2a018410181bd02be01941b08323064218dc314806787b6102c31940658b7e0f0c07b80ed01f20d8c24e80050c6d018607c80fd01ee1744076806106c60a6414f862907be18ca030c0f701f2018201bc0170076018c00180ab01ee03ec07c80b10c0a066c07e85d1097e00340768047040600dc030c323064218dc1f38628806f00ec07c80f700c6000c05880ed002e12fc05580fd0ba203ec302819b008e080c17a800d078600dc31b804187ba01043194047837a057c1534037802e00ec0318003015603dc07d80f9016218140cd82f501fa174425f800d078603b40e0849d054e16f40b3815f09aa18cc101829907be18a201ac0170076018c00180ab01ee03ec07c80b10c0a066c17a80fd0ba212fc00683c301da11ec19f81dd006a18dc19181c1093a16f42df84d5054e0a6414f815f0c5218cc1ef8202806b000c0ee8063067e11ec00b803b015603dc07d80f9016218140cd80fd0ba212fc00680ed006a0c8431483db07ce18cc1018167037a144201ac00d0076018c00180ab016200140ee833f08f6005c07b80fb01f2181417a84bf01da10242e08080800b03e407e80f70ba20a6414f862907b618ca001c017097e018c01d800d078603f407b80ed01f2117417a819b006e107c1c784a100ce029419285dd00c2013419f8003000a0a74034804709aa07dc0af85bd093e080c1ee83c48007018c07b80f90076003401b838f0942019c0528061009a0cfc07e85dd064a107c00b845d05ea12fc0768003053213542d4806a8007018c01d8067014a03dc07c800d006e0e3c2508061009a0cfc07e85dd064a005c22e819b05ea12fc1e186910006011c1ef83d10406071c01a84db00ea19fc0898385085e1a52023c0f701fa1774076869b0a5e0a7c032400381ee1a3c07e85dd05ea12fc00180470ce1019e01d806700c501ae2218402806f018c01d80af01ee03f42ee803b001a03e401b852f02be0564101867907be1a4414c83f500d900de03180f701f2189419280fd0bba005c01d845d033612fc00683c301da00dc026806b00da0a6414f82930d221a6c34983df07b60fdc10183c50cf2071c24e81e30a4901b601d806301ee03e4026806b067e1894192801708ba0bd425f800d078603b4104837309aa16f40b083c505e20ee420e848a80d708241b9847305e20ffa023c0f701fa177407683a9008d01a6002829d00cb029c1b1403780c603dc07c8625064a03f42ee80170076117417a84bf001a0f0c07680370822011e020869a806f00ec031800d01ee0d741e180370816104434d403781ee0cf4349830701f2189419283c304120dcc2c58ab102c20f14178808300d5005e031803b001a0f0c07e80f701da03e407d8065014a0c9405585dd0c161a7400b83ab074e1a3c05c869b0a5e0bcc26083ed0b2603d426a8191067e025c04e401780c600ec03280a501ee02ac34e80fb0c16) (ReplayFast.packedGroup 6 0xaf2021c2d301660e2c021405992ce26a44ec8a3305a6024415b82ab0ab2155c27684e50112028403d401380b20d941b4836703a6004c113838704e9004e037801280e30e24038806b002e020e04180c701b2036c014899c81b7036c014895c81b70e2c1c380910052283450789f904be030206cca7b130e272c0c0809101b20e2c53340d984820df2063c87b0052218a00bc38103ce01ac1c3801680e30e1c1c480708167090415a823480e301c413e806b0702079c00b838b012602cc06380d7932e00a44de40c78482031c4a680d58052251a063c2b5046a0b441cf80c701a700a4066c02b1329031e4e7806d136502ce05980c7019625f401489568197024405a40c794d2031601489fa816b0adc0c08383045a01f2059c2d3048208d415982b5131600a44af40938126215c04dc02910a9024e049887100522172049c2d301262194427851b10c1024e049802910a5024e15a802910fe024c43e4071871201c4035838b1446010e01489d4802f0e2c02140138222005c0094071870e01ac1c081e7043607f413e804300e20262021c06f00aa02cc150827506de0cdc0a980430286081404d8390816701bc27f810a80e3090411a839f07360b4c038409990ce00a442c406b86fe01ac04c80b51306270414683a304b6095c53080b304ba21dc04880c1071229ca060c181057201f405cc1e9044502d604c806b051a0e241bf825b0166095c12e80b5017225d4013895c817302e452c89b910da0ae40c0809106ea087a05cc0b9004e283a05cc2b90302088c2a184b7004e01f44318091133902d61c589f9004e290a04cc389013102ce0378059069e015a055c18d08c5028e08e84e0813f0adc12c8301055a155c27285030073060401c409987160e1c04c806b06fe027c5318a6512f60adc146825b06020ab42ab8503153e04d451f409f8132027c4c282b300ed027e15a8076813301ac04c838b013e0e7c1cd896b00da25fa04fc37f051a096c180838b073e0e6c05182b7055a155c2728503013d028e51e806d14d5027e0c08a9f087e01fc03e8131023a02d42708043136201bc048886880cb06340324099873e0e6c146806305660ad44c7806d12d9024e1c180878176155a035c06b1456020e1cf839b142601b451a405980de0164041805680d70e24035408383de039a040c2b500c501ae0358a2d12ca0adc1c58a2100ef0a34031c37f00c501ae1c5806b073e0e6c508806d144d01ae1c581fd073e0e6c03883830aae14e40354071934a26bc036c18d066101ae1bf822304ba0e62034c923005223a201ac389005a01a41c588e9004e2452005c03500d2002c0a4818700d60204043406b8292061c04f808702520052033c50b0441002e0348035070e002a025c25b04ae0d2c19983168017002c1518081010e061c10680710286010c05982fc801701840bc81f900ee020c005820503a2073c043809f009601ac00a400b843601840fc8077030e08340d081a302860054005836506d209d4055400b8596019c0fc82dd049201c400580b300850056125801480d300d4034806c810f07440e78087040e07440e78071008501a60308387012605e403488fd124e24ac04c828480d3024c034893d126e250c46980a311bd01a604980b9013a05e403488db0056235a034c39b07020e0c01b85570a0e166c29c8103084e0884034811d08ca08f40c68461022a0eca05cc90111fe240c46488d50147097c13640938292061c0b6820703a2073c08c804b008604a4135807080db024c05c806d073e243a036c2b300d9024e1c3803501260d5406080c50146249a062c1790189024e0498913073e24b2049c03506aa05e406080c5012624aa062c39f006e2444485850709dd0306487839f125100d60308034817324b415989288167031c19b80ab82860862043c04b0552010a032c12902310186030806480d7097408e81c480d325141428938808f0e6c48f4035808e00d403580ab127a233c0438933070e24ec1428543099a01a454f40878f2e01de1bf804c80d70104035893711a601dc1c3894280ef0a1429f855d04aa0c2c479406b808202ac10d8079070e01dc059806b11ba231411181c5017614fc08e855708e2046405c842680ef0e1c1c080c1030201dc2a1853f096e157403e82ab01220b2c16a80870102213203bc1810446088411e823905960aac2ab84e500ee01f409485268183233446882850a7e1574156830b118d02e60c688e1088e0aaa03bc4e5030201f403b8091109102ce0c088c4806b011c055821b006a24a41cd893f070e24f41c088cf00f2060449d893d074206344a08177091e1bf40e682ec8163088c052c53f0aba0e0a049c093044602662a184cd020a04d448b409386fe097412c8301055a132c2ab83cb052d00de2a08a83014900d602380ab043601e401a8387006e233446588d1050a14fc2ae8383118900de04c8181070e0e0401b89271256236412f84d9010e02ca01bc181070e029c2668a9f026200dc05880b8806f029c25b807f016a01f41cd84d9055609741968557009214e421b8221084e08c414a80370df20ce41528290806b011c055837f0126232c46282d30556155c29c82230442097411e824104ae00d44234093843601e41bf8093125a237c16984d9055609742ab82570a72088411e8241109600d60948117002a)) (q (ReplayFast.packedGroup 6 0xe34008802b0022097c02c84e70052150c2668009000a27a4019838913e2030421f808f0122047400a885a80230e3402c82b50012005c030803b03fe13341c4828f11fe004449b4061800a27f4009801b117500ce50c802913a5005e0048023004200944f54009871a0f0c10d837f002e0022008c41f153e004409a800b1101002602c82b50786086c0028009083e01e40308013028a019c4eb8a17114a02dc13181370065019e15a800506fe00dc2838a9f002204d44584061800a008401189e88013016415a806100c60a34002800880c3013c0028389140600844964059871a016201fc37f007d001e1bf82b300c21ec4003405980b200a4015895480b30164033895b004e25ca033c3c304360dfc00b4059800a25c4013895880af0a3c0ff4043805627a201fc517000d00ee2b0854300cd00de2a08a83044600ec1564017850e013412b837306f607e413d4009871224b2003c3c9051200fa002c38d000a001c014802b00ad001e0048005002e08bc00d8387000e230200bc00900fd00160048005002e010c4d44017802e00a400b800513b6254c169838b0a36275200bc005001228bc16989d912ce08bc1c58a2309b2098c00388a6800b0e2c004801701ae034c01b8009045e00144e5894d0566060403a800711250016502895b0566060405d85570736016405382ad0556166c25b82cf0a2610a4213807d092a00141884037806e00a4035403780120e244e64017802e00240178029012500be520802713ed005e00b825f005e02540148031805627b2017c02f005200da017c25f05a600a401584d912a9005e0048017005e0264529402f856600c4017808712e502660138a0480630acc01780270aae02ec4ad40178132005c01840078042001a04ac2d30499005e1698009045e005c26c82630042025204cc00900e10256009838911850016002856e812700ac4f3408b81160e4c1cb8a7c811728c41c78a3281130e341c489ac810b0e344d44005952a0012041c387133d02061c38389131901fe1c38a0680f7262c1c7898880eb098c05c8a80806300240184071871229ea018c3891411005e1c4898a801300c4004801700ea00740384075806200240374071871a22a2037c38d143500c60188009002e0074013889c80d70e244d04031806200241c58a42806f0e245074031806e01ac00480310a0e01ba018c4a90a82006c4ae8181006101be1c3801b141a00444ae4031857201fc018822280d7002400b88b2806f0e2401b801b13e100de00b838911690026035838b0012005c00e803680d70e2c004801700d6006c4f34037804e2262019c63d0d9a0cdc06440098012007400b80090066009c4484033801200740048017071a0e1c1c480750706155c0138075113e222c45080bb112900be1598382801300cc01b838d070e0e2400482b5014e12dc266806f00e226ec0c08a9f005e01fa037c033006e0e341c3838900120ad405384cd010200644dd8083002304e454f400992a200444a780590b0e141c159839f04a2098c26b8223059a0b3c119853b0876006c00c836b010a04e41e783cd020a040424a848f02ca05ec18885730ae203a427a83ef024602541738008806f0e6c1cf801700de0e244468075116a029c01b8181096e13342cd807f00fa10a4213810502060cbc0e58005033605742d085a7151214340618123048202a423e403386fe0b4c04583870712024c12e826304ae01c403d80370a0e00640198089153e2972049c3890072135a045c2d3073e005c0378387071201d4031838304fa155c11a823d0482223445a80b50176023c42280af1159022614688d0810b0a344644083851a235201cc2b5007101ee15a82b3131901d615a82b3111d01c61c3838d143901be1c688a280d70e2c4574059856600da01cc2b312ed005e1c68039002e008c01089ec80af0e1c4f7405184e2027a00bc38d002e00e61178012806b27840138a36802f005c010838b0046279a00bc38d045e004c00b80230042274a00bc22f00260dfc00b80350712027c011802113e100d61178013004600844aa4017845e004c12e8389002e0ad401080230162265200bc0170042251a00bc2d309ae0acc010895e80230acc031400f8022003c11e811d0a45004e01a80070712004c035838b00a2015c00b803900b200a44ac4059805227d45018999012203041c3825f140100e6437887910a2217c037830b04aa155c27285030a72085401c4057945200a44eb405194da00a44ff4017930221d44df8a7114be02440c082b7018201f422f84a9070e14142cd807514dd004e03580130712005a003c03500d601c400980070712020a003c03500d601c40098389000e015c02c80d500ae026c1c580291342265c0c082b7048201440c180a31325016603d8085071600a44ab805912bd0216014884e80f701ec1c5805f0196031203dc38b070e024a037c2b5056e21ca02bc0571336009c4db405780ae214c4c58059071625f202cc2410566016202bc0570196017c1c58a6880bf090415a8059814a088202bc861004e21aa003c09900b2001c021c0291321001e169800712a60c2c15785570a720e2c0fe808512c5001e1698091008609fc01489dd0f9e1f3415b82ab0ab2155c21d84ed09ca0224045807d019e077c0c4817d02fe015c070833100be13ec4e880070242) (ReplayFast.packedGroup 6 0xeac0094015807e0054018818d066201ba018c031007e0e6c01b40158086005401f4043873e00c601f8043006200fc12384df00dd00c601f8093001600c201fc03f00aa0634028400788da104c0c680ab00be001c024403f941600fc001804e80a30154198805080ab013c4f1839f000627f2027ca05001627da01fc39b13f900860318a74802708ac0358228800f0be417040058716004c02a802100260154003800513ea009401989f6805f009c4fa40138026001c04980290027001c009803f005d004e003800500260e345104013800e00144fa80ff000e00140278013003622e202ac00711d2001449080330052248a029c1eb01cd01261bf819c80830e7c020402d8056249a001c2470005007e016801f14b1000e1c58239000608da022c39b14b500f6524803b805227a201cc26f075d00b602b8a43056e25ba00fc0391489005e002838480070d4411482a100060192000c0030001003e01e8003898a000c07c80fd0089000e00f800306f60dcc039800f04f60eb41dd8052801f000c0078016803f0dcc1bd800304ea01b402d401781fa03dc00b84450a51000e0018055078201cc12c4003803e03f407c800300760124233401f805a007a01dc0fd01f200ec3b8405580e601c2007c00f017901160ad80bf075900ee024800380062a2c1c6803a80070db41048373040206e418c8002807700ec1098209008a050201dc00f0412084c0a1814104e6005e412802b100d003e10d820906f60dcc109800f028e09dc1f2801704a6000c10482010075005e1048213001e051c1eb837306f6086c00b8276807700ec0dc400f801e04fc02a40718006082410081b880ab015400587970046204a02ac21b017e112a007c00f0412084c0a1827100e1003e00780fd01ee131c0aa805480db0db41b9841d062605d4001400f86e60dec10d825104ee09d41ef83e5027e09742168131041e08241098201001e04b401587fb00da1d5a007c131001d01c60058838801f03f407d800e80db0ec4271406b866a0b0a033c50901190196115822905ee0bfa02fc4b508c1015e1598056809b008c50b4001871a0002025c1810df5002e0038a8b001501061ce8a5080170104005804b12aa00ac4ad404b80160104013802912e5002e020800b000e012c4ac839b009a0e52025c041000e012c1cd802700c625e2025c0410016009c4b840418082012c035839b073e019c02f8065004600ac4768a0b00da278a035c04b0082001c1cd839f00d6017c0328023000e0efc0388385051a106c47a406593be216c03289f280d7268c031c41b0729012e020800b13d2012c01589fc8097010400589e900160efc038828d004623aa020c04100960e6c1cf8021004e00a448c8a3900da2952025c041073600840138007077e01c41c2828d0836247a020c041004e002c0148a4880830ad4005800704360efc038838505160a3420d8173082e05d407282e500f201040258a7912620b5406886ac80970084497891705aa06d438d4041938e26d44e481b50e06113438d400b80c6012c03a8007001601044b94063809601d403189ea809700a403a895500960a3c0354075800e002c013802b12b6012c147802311d901c615a825704b60974180807080c30084030407189a20952037c025012d01ae01288e6806300c45024067819a266a031c0070015004614784e100220ea411b4061804e242a02cca39004e278a025c2b503fd002e14383bf001608ec1c2804b06da0ddc0ca405180a223b2026c41b12c1010615a81ff051e008448c4033877e00ca01dc3c1151900de01589f280031404093810f0002043200ac02b13bd0046147815502d20cc2005c3bf0099001e002800b000e252c0058007000a26640058007000a00441c389c28023001c002800b13820ad41bf8029137e0e341c489a7138a00dc2838a9f026a26d2005c007001600544a3400b800e00540418007002a2674008806b0016133454f81351329005600380270052008400a803f11ad005600389b68023001c008838d129100460038011071a2642008c00701120ae4008802900820212008c38d1355002e15a803a8013009c4ed4007800e00ac0054007800e0024037400b80160024003838d06fe1fd40268a2e801700240038005071a28aa004c0090052001c0188009800e00240308011002a0164005802714a5002e15c8181083e03fc01f891b0266002c443401580c2001c0048071007e0052030c0070012016407f80050026006c45e4059800a27fc02c88ee80130084030800706fe1f74012800880c3001c002802113fd016601f8a0480af0ae44ba4033809a0a1c00bc07304b500561c4893c8023261c01f88ce801301345024007870e00440038009002e00540ff8029051e23c200bc0050012001c0158a4c80230094003c38d002200240198007002e022c47f82b300ad005e0088033000e002400b805705660ad403d4017926a2334476838f056a24dc01d8181096e2a040058884800f005c00482b5007e001c1c788d0806700cc0108051804627aa019c011002a005e1438062802b0ad415980090101004600b8015000a00240084015802a00241c3800500ee24aa00bc009000a004400b838f000a0dfc0118019142e293c4b880511161005e00480050046293200ac2b300120e1c002838914ed00461c38a6e8013))) (q (q (ReplayFast.packedGroup 4 0x144ba801700c626e420b816f14b60b9416c8a59003e01e402540138016003e007801300d2003c0098052801f004c0078019073600b449240198032003c016c3bf004b106c00b40198026003c1cd8023148d004e007822f000e003c0098047001e008c009839b004a2952009c015002600fc02a4013807e0e6c0118018801f00c4009800f124100560028062801f245c01683bf001e0052009c0310066000c034400788362a3c003841b151e0e2c0c6811b07f6004c230403180ba011402483bf001e008c018405d800600cc029405b8046285202ac39b1112007448f4047808e0e6c015893880a7008c02a404f8046016a00cc019116d0126012804e808b008c51f403f877e003a00ac01d110500460148a40801b0124008800d00a60cc40c6806b008900360088053002a00a4029800d00d62922006c00d00a6017a006c05d00a6003401f830d066206240b8818d05ca01b41698067015a1c7a02ec05300be01ac52b405382aa0cc414683bf00ba09940294045808a292a036c39b139d019e169806680d700ac013803e80cb008c50f405f8052005202dc02514a5015e1cf892080ab00945204051873e297a027c023149101260028a8a808700cc1cf8a4a806f00cc5254031803222c2007c26f074609641c5800f0451004e237818d0232) (ReplayFast.packedGroup 3 0x141cf8015149100360078005800a00cc0354005801a002c03580050031003600f800d0046015a006c013073e0e741c5801d0012003200fc01f00d60e7c013801d0072226a00fc39f005d00661ce839f0041005e01489ec8027004c015805080270e7c03580030079003e1cf803a801b018c45f4009807200fa003c00d0012004c00180068013005c0078a1b002e003c0044017801e005c00588fa802f002c02d4013801e004c4838003073623f2009c00f00ca000c1cd804d001f005c009800f0139005e009804f001f004c01983bf001e24a400b8025127d005e019839b1251003e01183bf0066004c007821b006e)) (q (ReplayFast.packedGroup 2 0x18400d80391155001e0018027001e0014004806a800b001400580030069001600180050002009c4f24005800628ec000c001000d000e0088003000a0032008c011000a002c00a804314a50056002800b002d004600289e7001a00cc008400f801e225a006c00d0081004e0148058801f00744ef400d801a) (ReplayFast.packedGroup 0 0x2000c00389df0026000c00389df000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16684 : (runProg 6 (evenMask 217) (s16684,get4 s16684 0) p16684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h73 h85 h89 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s16684 := ⟨⟨⟨⟨⟨⟨Z141,Z6418,Z141,Z141⟩,⟨(R u96 Z1646 96),(R Z7456 u77 77),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u119 (R Z2835 u115 115) 119),Z4900⟩,⟨⟨Z518,(R Z6889 u85 85),Z518,Z518⟩,Z1992,Z3133,Z5240⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7088 u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2295,Z3460,Z5652⟩,⟨⟨Z1327,(R Z7257 u74 74),Z1327,Z1327⟩,(R u113 Z2508 113),Z3763,(R Z6108 u75 75)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z6492 u85 85),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7522,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2958,Z5059⟩,⟨⟨(R u5 Z620 5),(R Z6943 u77 77),(R u5 Z620 5),(R u5 Z620 5)⟩,(R u112 Z2058 112),Z3189,Z5267⟩,⟨⟨Z995,Z7128,Z995,Z995⟩,(R u48 Z2350 48),Z3564,Z5743⟩,⟨⟨(R u96 Z1450 96),(R (R Z7304 u75 75) u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u116 Z2669 116),Z3859,Z6164⟩⟩,⟨⟨⟨Z293,Z6686,Z293,Z293⟩,⟨Z1822,(R Z7644 u85 85),Z1822,Z1822⟩,Z2999,Z5110⟩,⟨⟨Z694,Z7011,Z694,Z694⟩,(R (R Z2184 u74 74) u105 105),(R u48 (R u32 Z3284 32) 48),Z5312⟩,⟨⟨(R Z1142 u85 85),(R Z7157 u105 105),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2405 48),Z3639,Z5862⟩,⟨⟨(R u32 Z1523 32),(R (R Z7363 u75 75) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2724 113),Z3880,(R Z6264 u75 75)⟩⟩,⟨⟨⟨Z366,(R Z6785 u77 77),Z366,Z366⟩,⟨Z1934,(R Z7734 u105 105),Z1934,Z1934⟩,(R Z3047 u115 115),Z5167⟩,⟨⟨Z748,(R Z7066 u75 75),Z748,Z748⟩,(R (R Z2237 u75 75) u105 105),Z3397,Z5506⟩,⟨⟨(R u32 Z1216 32),(R (R Z7200 u74 74) u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2462 48),Z3706,Z6030⟩,⟨⟨(R u32 Z1580 32),(R Z7413 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2777,Z4782,(R Z6330 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R Z6456 u85 85),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1650 96),(R Z7465 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2862 u52 52) u55 55),Z4916⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6899,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,Z2016,Z3156,Z5253⟩,⟨⟨Z922,Z7094,Z922,Z922⟩,Z2312,Z3496,Z5679⟩,⟨⟨Z1360,(R Z7267 u74 74),Z1360,Z1360⟩,(R u116 (R u113 Z2550 113) 116),Z3823,(R Z6122 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z6552,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7531,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R (R Z2971 u50 50) u57 57),Z5064⟩,⟨⟨(R u5 Z627 5),(R Z6952 u105 105),(R u5 Z627 5),(R u5 Z627 5)⟩,(R u112 Z2071 112),Z3210,Z5287⟩,⟨⟨(R u116 Z1025 116),(R Z7138 u105 105),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u48 Z2361 48),Z3613,Z5749⟩,⟨⟨(R u96 Z1458 96),(R Z7312 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u116 Z2673 116),Z3863,(R Z6196 u74 74)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6743,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u116 Z1850 116),(R Z7652 u85 85),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3009,Z5137⟩,⟨⟨(R (R Z719 u74 74) u77 77),(R Z7039 u74 74),(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,(R Z2188 u74 74),(R u112 (R u96 Z3310 96) 112),Z5453⟩,⟨⟨(R Z1146 u85 85),(R (R Z7174 u74 74) u75 75),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u48 Z2411 48),Z3654,Z5871⟩,⟨⟨(R u32 Z1534 32),(R Z7369 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2750,Z3885,(R Z6288 u75 75)⟩⟩,⟨⟨⟨Z377,Z6808,Z377,Z377⟩,⟨Z1950,Z7745,Z1950,Z1950⟩,(R Z3077 u52 52),Z5185⟩,⟨⟨(R Z774 u77 77),(R Z7072 u77 77),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2242,Z3418,Z5540⟩,⟨⟨(R u96 Z1229 96),(R Z7212 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2474 112),Z3719,(R Z6042 u77 77)⟩,⟨⟨(R u96 Z1603 96),(R (R Z7425 u77 77) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2781,Z4808,(R Z6348 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6464 u85 85),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1654 96),Z7491,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 (R u116 Z2867 116) 119),Z4935⟩,⟨⟨Z567,(R (R Z6917 u75 75) u77 77),Z567,Z567⟩,Z2025,Z3166,Z5259⟩,⟨⟨Z936,Z7102,Z936,Z936⟩,Z2319,Z3515,Z5707⟩,⟨⟨(R u32 Z1419 32),(R (R Z7293 u75 75) u77 77),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2554 113),Z3830,Z6136⟩⟩,⟨⟨⟨(R u5 Z256 5),Z6584,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u51 Z1771 51),Z7541,(R u51 Z1771 51),(R u51 Z1771 51)⟩,Z2984,Z5068⟩,⟨⟨Z634,(R Z6973 u85 85),Z634,Z634⟩,Z2136,(R Z3236 u55 55),Z5298⟩,⟨⟨Z1095,Z7144,Z1095,Z1095⟩,(R u112 Z2375 112),Z3617,Z5809⟩,⟨⟨Z1481,(R Z7322 u75 75),Z1481,Z1481⟩,(R u116 (R Z2677 u115 115) 116),Z3869,(R Z6222 u74 74)⟩⟩,⟨⟨⟨Z309,(R Z6755 u74 74),Z309,Z309⟩,⟨Z1871,(R Z7658 u85 85),Z1871,Z1871⟩,Z3028,Z5143⟩,⟨⟨Z735,(R Z7048 u74 74),Z735,Z735⟩,Z2203,Z3333,Z5480⟩,⟨⟨(R Z1173 u55 55),(R (R Z7185 u74 74) u75 75),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2432 112),Z3677,Z5956⟩,⟨⟨(R u96 Z1557 96),(R Z7398 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2763,Z4751,(R (R Z6302 u77 77) u85 85)⟩⟩,⟨⟨⟨Z404,Z6840,Z404,Z404⟩,⟨Z1960,Z7773,Z1960,Z1960⟩,Z3101,Z5197⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7077 u77 77),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2259 48),Z3434,Z5591⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R (R Z7229 u74 74) u85 85),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,(R u112 Z2479 112),Z3738,(R Z6054 u85 85)⟩,⟨⟨(R u32 Z1627 32),(R (R Z7431 u77 77) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u119 Z2815 119),Z4854,Z6368⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R Z6476 u85 85),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u96 Z1658 96),(R Z7504 u85 85),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2930 113),Z5053⟩,⟨⟨Z591,(R Z6936 u77 77),Z591,Z591⟩,(R u48 Z2045 48),Z3180,Z5263⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7110 u85 85),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R Z2345 u77 77),Z3531,Z5727⟩,⟨⟨(R u32 Z1431 32),(R (R Z7298 u75 75) u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2558 113),Z3847,(R Z6144 u105 105)⟩⟩,⟨⟨⟨Z263,(R Z6602 u105 105),Z263,Z263⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7570 u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2990,Z5072⟩,⟨⟨Z677,Z6992,Z677,Z677⟩,Z2156,Z3264,Z5306⟩,⟨⟨Z1114,Z7150,Z1114,Z1114⟩,Z2401,Z3632,Z5841⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R (R Z7336 u75 75) u85 85) u105 105),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u113 Z2712 113),Z3876,(R (R Z6246 u75 75) u85 85)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6779 u77 77),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7670 u85 85) u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3035,Z5147⟩,⟨⟨Z739,(R Z7059 u75 75),Z739,Z739⟩,Z2209,Z3352,Z5497⟩,⟨⟨(R u32 Z1209 32),(R (R Z7193 u74 74) u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2456 48),Z3699,(R Z6004 u105 105)⟩,⟨⟨(R u32 Z1574 32),(R Z7403 u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2773,Z4763,(R Z6318 u77 77)⟩⟩,⟨⟨⟨Z475,Z6853,Z475,Z475⟩,⟨Z1974,Z7796,Z1974,Z1974⟩,Z3115,Z5224⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7083 u85 85),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2273 112),Z3452,Z5625⟩,⟨⟨Z1307,(R (R Z7236 u74 74) u85 85),Z1307,Z1307⟩,(R u112 Z2484 112),Z3759,(R Z6076 u105 105)⟩,⟨⟨(R u32 Z1636 32),(R (R Z7446 u77 77) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u119 Z2827 119),Z4887,Z6396⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z6420,Z158,Z158⟩,⟨(R u96 Z1647 96),(R Z7458 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u119 (R Z2836 u115 115) 119),Z4903⟩,⟨⟨Z519,Z6892,Z519,Z519⟩,(R Z2002 u55 55),Z3152,Z5242⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7090,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2305,Z3488,Z5656⟩,⟨⟨Z1333,(R (R Z7258 u74 74) u105 105),Z1333,Z1333⟩,(R u113 Z2515 113),Z3764,(R Z6110 u77 77)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z6536,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7523,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2959,Z5060⟩,⟨⟨Z621,(R Z6947 u85 85),Z621,Z621⟩,(R u112 Z2061 112),Z3206,Z5272⟩,⟨⟨(R Z1014 u52 52),Z7129,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u48 Z2351 48),Z3566,Z5744⟩,⟨⟨(R u96 Z1451 96),(R (R Z7305 u75 75) u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u116 Z2670 116),Z3860,Z6168⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6712,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1844 u52 52),(R (R Z7645 u85 85) u105 105),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u51 Z3004 51),Z5116⟩,⟨⟨Z695,Z7013,Z695,Z695⟩,(R (R Z2185 u74 74) u105 105),(R u112 (R u96 Z3300 96) 112),Z5362⟩,⟨⟨(R Z1143 u85 85),Z7164,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u48 Z2407 48),Z3641,Z5864⟩,⟨⟨(R u32 Z1531 32),(R Z7365 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2734,Z3881,(R Z6274 u75 75)⟩⟩,⟨⟨⟨Z372,(R (R Z6786 u77 77) u105 105),Z372,Z372⟩,⟨Z1943,Z7736,Z1943,Z1943⟩,(R Z3049 u115 115),Z5178⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z7068 u77 77),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,(R (R Z2238 u75 75) u105 105),Z3399,Z5507⟩,⟨⟨(R u32 Z1218 32),(R Z7205 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2471 48),Z3708,(R Z6034 u74 74)⟩,⟨⟨(R u32 Z1581 32),(R Z7415 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2778,Z4802,(R Z6338 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6458 u85 85),Z186,Z186⟩,⟨(R u96 Z1651 96),(R Z7466 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2864 u55 55),Z4926⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6902 u74 74) u77 77),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u119 Z2017 119),Z3157,Z5256⟩,⟨⟨Z927,(R Z7095 u85 85),Z927,Z927⟩,Z2313,Z3510,Z5692⟩,⟨⟨(R Z1383 u25 25),(R Z7269 u74 74),(R Z1383 u25 25),(R Z1383 u25 25)⟩,(R u116 (R u113 Z2551 113) 116),Z3827,(R Z6124 u85 85)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z6570,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7532 u105 105),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2978,Z5065⟩,⟨⟨Z628,(R Z6959 u85 85),Z628,Z628⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3233 u55 55),Z5290⟩,⟨⟨(R u116 Z1031 116),Z7140,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u48 Z2362 48),Z3614,Z5760⟩,⟨⟨Z1466,(R (R Z7313 u75 75) u105 105),Z1466,Z1466⟩,(R u116 Z2674 116),Z3864,(R Z6202 u74 74)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6745,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u116 Z1854 116),(R (R Z7653 u85 85) u105 105),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u51 Z3016 51),Z5140⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z7044 u74 74),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z2189,Z3326,Z5459⟩,⟨⟨Z1147,(R (R Z7179 u74 74) u75 75),Z1147,Z1147⟩,(R u112 Z2428 112),Z3656,Z5872⟩,⟨⟨(R u32 Z1535 32),(R (R Z7370 u75 75) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2754,Z3886,(R Z6290 u75 75)⟩⟩,⟨⟨⟨Z378,(R Z6821 u85 85),Z378,Z378⟩,⟨Z1954,Z7766,Z1954,Z1954⟩,(R Z3078 u52 52),Z5186⟩,⟨⟨(R Z775 u75 75),(R Z7073 u77 77),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u48 Z2249 48),Z3420,Z5541⟩,⟨⟨(R u89 Z1281 89),(R Z7217 u74 74),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2475 112),Z3724,(R Z6044 u77 77)⟩,⟨⟨(R u96 Z1604 96),(R (R Z7426 u77 77) u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2782,Z4811,Z6352⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6466 u85 85) u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1655 96),(R Z7494 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2921 113),Z5001⟩,⟨⟨Z568,(R Z6924 u75 75),Z568,Z568⟩,(R u48 Z2039 48),Z3167,Z5260⟩,⟨⟨Z967,Z7104,Z967,Z967⟩,(R Z2342 u105 105),Z3517,Z5712⟩,⟨⟨(R u32 Z1425 32),(R (R Z7294 u75 75) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2555 113),Z3831,Z6138⟩⟩,⟨⟨⟨(R u5 Z257 5),Z6592,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨(R u51 Z1773 51),Z7543,(R u51 Z1773 51),(R u51 Z1773 51)⟩,Z2985,Z5069⟩,⟨⟨(R u5 Z638 5),(R (R Z6975 u85 85) u105 105),(R u5 Z638 5),(R u5 Z638 5)⟩,Z2144,(R u119 Z3248 119),Z5303⟩,⟨⟨Z1101,(R Z7145 u105 105),Z1101,Z1101⟩,(R u112 Z2376 112),Z3618,Z5813⟩,⟨⟨Z1482,(R Z7324 u75 75),Z1482,Z1482⟩,(R u116 (R Z2679 u115 115) 116),Z3873,(R Z6224 u74 74)⟩⟩,⟨⟨⟨Z310,(R Z6756 u74 74),Z310,Z310⟩,⟨Z1899,(R (R Z7660 u85 85) u105 105),Z1899,Z1899⟩,Z3029,Z5144⟩,⟨⟨Z736,(R Z7050 u74 74),Z736,Z736⟩,Z2204,Z3335,Z5488⟩,⟨⟨(R u119 Z1184 119),(R (R Z7188 u74 74) u77 77),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u112 Z2433 112),Z3679,(R Z5964 u74 74)⟩,⟨⟨(R u96 Z1558 96),(R (R Z7399 u77 77) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2764,Z4753,(R (R Z6304 u77 77) u85 85)⟩⟩,⟨⟨⟨Z405,Z6845,Z405,Z405⟩,⟨Z1969,(R Z7779 u105 105),Z1969,Z1969⟩,Z3105,Z5203⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7079 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2260 48),Z3437,Z5597⟩,⟨⟨(R u89 (R u73 Z1296 73) 89),(R (R Z7230 u74 74) u85 85),(R u89 (R u73 Z1296 73) 89),(R u89 (R u73 Z1296 73) 89)⟩,(R u112 Z2480 112),Z3741,(R Z6056 u85 85)⟩,⟨⟨(R u32 Z1628 32),(R (R Z7432 u77 77) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u119 Z2821 119),Z4857,Z6372⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z6482 u85 85),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1712,(R (R Z7505 u85 85) u105 105),Z1712,Z1712⟩,(R u113 (R u89 Z2934 89) 113),Z5056⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6937 u77 77),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,(R u48 Z2047 48),Z3181,Z5264⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z7111 u85 85) u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R Z2346 u77 77) u105 105),Z3533,Z5732⟩,⟨⟨(R u32 Z1432 32),(R (R Z7299 u75 75) u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u51 (R u49 Z2589 49) 51),Z3848,Z6152⟩⟩,⟨⟨⟨Z267,(R Z6636 u105 105),Z267,Z267⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7571 u85 85) u105 105),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2993,Z5083⟩,⟨⟨Z678,Z7001,Z678,Z678⟩,Z2159,(R u48 (R u32 Z3274 32) 48),Z5308⟩,⟨⟨Z1119,(R Z7153 u105 105),Z1119,Z1119⟩,(R u48 Z2402 48),Z3633,Z5849⟩,⟨⟨(R u32 Z1520 32),(R (R Z7340 u75 75) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2713 113),Z3877,(R (R Z6248 u75 75) u85 85)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6781 u77 77) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7671 u85 85) u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3041,Z5152⟩,⟨⟨Z740,(R Z7060 u75 75),Z740,Z740⟩,Z2212,Z3393,Z5498⟩,⟨⟨(R u32 Z1210 32),(R (R Z7194 u74 74) u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2457 48),Z3701,Z6012⟩,⟨⟨(R u32 Z1575 32),(R (R Z7404 u77 77) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2774,Z4766,(R Z6320 u77 77)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),(R Z6856 u105 105),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1976,(R Z7800 u105 105),Z1976,Z1976⟩,Z3121,Z5230⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7085,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2275 112),Z3454,Z5632⟩,⟨⟨Z1322,(R Z7248 u74 74),Z1322,Z1322⟩,(R u112 Z2485 112),Z3760,Z6084⟩,⟨⟨(R u32 Z1642 32),(R Z7450 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u119 Z2828 119),Z4889,(R Z6402 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z6448,Z159,Z159⟩,⟨(R u96 Z1648 96),(R (R Z7461 u77 77) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u119 (R Z2838 u115 115) 119),Z4904⟩,⟨⟨Z522,Z6893,Z522,Z522⟩,(R u119 Z2009 119),Z3153,Z5243⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7092,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2310,Z3493,Z5658⟩,⟨⟨(R u89 Z1342 89),(R Z7262 u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3813,Z6114⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z6538,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1749,Z7528,Z1749,Z1749⟩,Z2962,Z5062⟩,⟨⟨Z622,Z6950,Z622,Z622⟩,(R u112 Z2065 112),Z3207,Z5280⟩,⟨⟨(R Z1015 u52 52),Z7135,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u48 Z2352 48),Z3572,Z5745⟩,⟨⟨(R u96 Z1452 96),(R Z7307 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u116 Z2671 116),Z3861,(R (R Z6172 u74 74) u75 75)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6726,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1846,(R Z7649 u85 85),Z1846,Z1846⟩,Z3005,Z5127⟩,⟨⟨Z697,(R (R Z7037 u74 74) u75 75),Z697,Z697⟩,(R (R Z2186 u74 74) u105 105),(R u112 (R u96 Z3306 96) 112),Z5368⟩,⟨⟨(R Z1144 u85 85),Z7165,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u48 Z2408 48),Z3642,Z5865⟩,⟨⟨(R u32 Z1532 32),(R Z7367 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2748,Z3883,(R Z6276 u75 75)⟩⟩,⟨⟨⟨Z374,(R Z6788 u77 77),Z374,Z374⟩,⟨Z1946,Z7738,Z1946,Z1946⟩,Z3052,Z5183⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R Z7069 u77 77),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,(R (R Z2239 u75 75) u105 105),Z3412,Z5508⟩,⟨⟨(R u32 Z1219 32),(R Z7206 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2472 112),Z3715,(R Z6036 u74 74)⟩,⟨⟨(R u32 Z1582 32),(R (R Z7416 u77 77) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2779,Z4804,(R Z6342 u77 77)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6460 u85 85),Z187,Z187⟩,⟨(R u96 Z1652 96),(R (R Z7469 u77 77) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2865 u52 52) u55 55),Z4932⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6905 u74 74) u85 85),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u119 Z2019 119),Z3158,Z5257⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z7099,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z2314,Z3512,Z5704⟩,⟨⟨(R u89 Z1401 89),(R Z7284 u74 74),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u116 (R u113 Z2552 113) 116),Z3828,Z6130⟩⟩,⟨⟨⟨Z247,Z6572,Z247,Z247⟩,⟨(R (R Z1763 u66 66) u97 97),Z7536,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2979,Z5066⟩,⟨⟨(R u5 Z632 5),Z6966,(R u5 Z632 5),(R u5 Z632 5)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3234,Z5292⟩,⟨⟨Z1036,Z7142,Z1036,Z1036⟩,(R u48 Z2363 48),Z3615,Z5785⟩,⟨⟨Z1476,(R Z7317 u75 75),Z1476,Z1476⟩,(R u116 (R Z2675 u115 115) 116),Z3866,(R (R Z6208 u74 74) u105 105)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6746,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u116 Z1860 116),(R Z7655 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u51 Z3019 51),Z5141⟩,⟨⟨(R Z723 u74 74),(R Z7045 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2191,Z3328,Z5474⟩,⟨⟨Z1148,(R (R Z7180 u74 74) u75 75),Z1148,Z1148⟩,(R u112 Z2429 112),Z3672,Z5879⟩,⟨⟨(R u96 Z1549 96),(R Z7374 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2757 u50 50) u53 53),Z4736,(R Z6293 u77 77)⟩⟩,⟨⟨⟨Z379,(R (R Z6822 u85 85) u105 105),Z379,Z379⟩,⟨Z1956,(R Z7769 u105 105),Z1956,Z1956⟩,(R u116 Z3080 116),Z5189⟩,⟨⟨Z777,(R Z7074 u77 77),Z777,Z777⟩,(R u48 Z2254 48),Z3424,Z5583⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z7224 u74 74),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,(R u112 Z2476 112),Z3733,Z6048⟩,⟨⟨(R u96 Z1605 96),(R (R (R Z7427 u77 77) u85 85) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2784,Z4848,(R Z6354 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z6468 u85 85) u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1656 96),(R Z7502 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2924 113),Z5007⟩,⟨⟨Z588,(R Z6932 u77 77),Z588,Z588⟩,(R u48 Z2041 48),Z3175,Z5261⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7108 u85 85),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R Z2343 u77 77) u105 105),Z3521,Z5720⟩,⟨⟨(R u32 Z1426 32),(R (R (R Z7295 u75 75) u77 77) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2556 113),Z3832,Z6140⟩⟩,⟨⟨⟨Z261,Z6596,Z261,Z261⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7550 u105 105),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2988,Z5070⟩,⟨⟨Z671,(R Z6979 u85 85),Z671,Z671⟩,Z2145,(R u119 Z3254 119),Z5304⟩,⟨⟨Z1102,Z7147,Z1102,Z1102⟩,(R u112 Z2385 112),Z3619,Z5815⟩,⟨⟨Z1486,(R (R Z7334 u75 75) u85 85),Z1486,Z1486⟩,(R u116 Z2680 116),Z3874,(R Z6230 u74 74)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6764 u75 75) u77 77),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1905,(R Z7665 u85 85),Z1905,Z1905⟩,Z3031,Z5145⟩,⟨⟨Z737,(R Z7054 u75 75),Z737,Z737⟩,Z2205,Z3337,Z5494⟩,⟨⟨(R u119 Z1193 119),(R (R (R Z7190 u74 74) u77 77) u85 85),(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u112 Z2436 112),Z3688,(R Z5970 u77 77)⟩,⟨⟨(R u96 Z1559 96),(R Z7401 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2768,Z4755,(R Z6310 u77 77)⟩⟩,⟨⟨⟨Z471,Z6848,Z471,Z471⟩,⟨Z1971,(R Z7780 u105 105),Z1971,Z1971⟩,Z3108,Z5211⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7080 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2261 48),Z3439,Z5603⟩,⟨⟨(R u89 (R u73 Z1299 73) 89),(R (R (R Z7231 u74 74) u85 85) u105 105),(R u89 (R u73 Z1299 73) 89),(R u89 (R u73 Z1299 73) 89)⟩,(R u112 Z2482 112),Z3756,Z6070⟩,⟨⟨(R u32 Z1629 32),(R Z7444 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u119 Z2822 119),Z4858,(R Z6374 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z6484 u85 85),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1723,(R Z7507 u85 85),Z1723,Z1723⟩,(R u113 (R u89 Z2937 89) 113),Z5057⟩,⟨⟨(R Z616 u75 75),(R (R Z6939 u77 77) u105 105),(R Z616 u75 75),(R Z616 u75 75)⟩,(R u48 Z2048 48),Z3182,Z5265⟩,⟨⟨Z989,(R Z7115 u85 85),Z989,Z989⟩,(R (R Z2347 u77 77) u105 105),Z3534,Z5733⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u51 (R u49 Z2590 49) 51),Z3854,Z6158⟩⟩,⟨⟨⟨Z287,Z6680,Z287,Z287⟩,⟨Z1818,Z7594,Z1818,Z1818⟩,Z2994,Z5095⟩,⟨⟨Z679,(R Z7002 u105 105),Z679,Z679⟩,Z2162,(R u48 (R u32 Z3280 32) 48),Z5309⟩,⟨⟨Z1121,(R Z7155 u105 105),Z1121,Z1121⟩,(R u48 Z2403 48),Z3635,Z5852⟩,⟨⟨(R u32 Z1521 32),(R Z7354 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u119 (R u113 Z2718 113) 119),Z3878,(R Z6256 u75 75)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6783 u77 77),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1924,(R Z7679 u85 85),Z1924,Z1924⟩,Z3044,Z5160⟩,⟨⟨Z741,(R Z7063 u75 75),Z741,Z741⟩,Z2223,Z3394,Z5501⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2458 48),Z3703,Z6020⟩,⟨⟨(R u32 Z1576 32),(R Z7408 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2775,Z4773,(R (R Z6322 u77 77) u105 105)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z6858,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1977,Z7809,Z1977,Z1977⟩,(R (R Z3130 u53 53) u57 57),Z5233⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7086,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2279 112),Z3455,Z5636⟩,⟨⟨Z1323,(R Z7249 u74 74),Z1323,Z1323⟩,(R u112 Z2487 112),Z3761,Z6098⟩,⟨⟨(R u96 Z1643 96),(R Z7453 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u119 Z2833 119),Z4896,(R Z6404 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z6454 u85 85),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1649 96),(R Z7463 u77 77),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u119 (R Z2839 u115 115) 119),Z4910⟩,⟨⟨Z531,(R Z6894 u105 105),Z531,Z531⟩,(R u119 Z2015 119),Z3155,Z5247⟩,⟨⟨Z920,Z7093,Z920,Z920⟩,Z2311,Z3495,Z5671⟩,⟨⟨(R Z1359 u74 74),(R (R Z7265 u74 74) u105 105),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u116 (R u113 Z2549 113) 116),Z3816,Z6116⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z6540,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1750,Z7529,Z1750,Z1750⟩,(R (R Z2970 u50 50) u57 57),Z5063⟩,⟨⟨(R u5 Z626 5),Z6951,(R u5 Z626 5),(R u5 Z626 5)⟩,(R u112 Z2067 112),Z3208,Z5284⟩,⟨⟨(R u116 Z1019 116),Z7137,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2360 48),Z3596,Z5746⟩,⟨⟨(R u96 Z1456 96),(R Z7311 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u116 Z2672 116),Z3862,(R (R Z6174 u74 74) u77 77)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6731 u74 74),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u116 Z1847 116),(R Z7650 u85 85),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u51 Z3007 51),Z5133⟩,⟨⟨Z717,(R (R Z7038 u74 74) u77 77),Z717,Z717⟩,(R (R Z2187 u74 74) u105 105),(R u112 (R u96 Z3309 96) 112),Z5414⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z7173 u74 74) u75 75) u77 77),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u48 Z2410 48),Z3644,Z5870⟩,⟨⟨(R u32 Z1533 32),(R Z7368 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2749,Z3884,(R Z6282 u75 75)⟩⟩,⟨⟨⟨Z375,Z6798,Z375,Z375⟩,⟨Z1948,(R Z7741 u105 105),Z1948,Z1948⟩,Z3075,Z5184⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7070 u77 77) u85 85),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R Z2241 u75 75) u105 105),Z3417,Z5537⟩,⟨⟨(R u32 Z1221 32),(R Z7207 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2473 112),Z3716,(R Z6040 u75 75)⟩,⟨⟨(R u96 Z1601 96),(R (R Z7424 u77 77) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2780,Z4807,(R Z6346 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6462 u85 85),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1653 96),(R (R Z7471 u77 77) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2866 u52 52),Z4933⟩,⟨⟨Z565,(R Z6914 u74 74),Z565,Z565⟩,(R u119 Z2022 119),Z3163,Z5258⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7100 u105 105),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z2315,Z3514,Z5706⟩,⟨⟨(R Z1411 u75 75),(R Z7290 u74 74),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u113 Z2553 113),Z3829,Z6132⟩⟩,⟨⟨⟨(R u5 Z255 5),(R Z6576 u105 105),(R u5 Z255 5),(R u5 Z255 5)⟩,⟨Z1765,(R Z7539 u105 105),Z1765,Z1765⟩,Z2982,Z5067⟩,⟨⟨(R u5 Z633 5),(R Z6972 u85 85),(R u5 Z633 5),(R u5 Z633 5)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3235 u55 55),Z5293⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z7143,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R u48 Z2364 48),Z3616,Z5801⟩,⟨⟨Z1480,(R Z7318 u75 75),Z1480,Z1480⟩,(R u116 (R Z2676 u115 115) 116),Z3868,(R Z6216 u74 74)⟩⟩,⟨⟨⟨Z300,(R (R Z6749 u74 74) u77 77),Z300,Z300⟩,⟨Z1866,(R Z7657 u85 85),Z1866,Z1866⟩,Z3026,Z5142⟩,⟨⟨Z724,(R (R Z7046 u74 74) u105 105),Z724,Z724⟩,Z2200,Z3331,Z5475⟩,⟨⟨Z1160,(R (R Z7183 u74 74) u75 75),Z1160,Z1160⟩,(R u112 Z2431 112),Z3675,Z5951⟩,⟨⟨(R u96 Z1556 96),(R Z7375 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2759 u50 50) u53 53),Z4749,(R Z6295 u77 77)⟩⟩,⟨⟨⟨Z380,Z6839,Z380,Z380⟩,⟨Z1957,Z7771,Z1957,Z1957⟩,(R u116 Z3086 116),Z5192⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7075 u77 77) u105 105),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2255 48),Z3433,Z5586⟩,⟨⟨(R u89 (R u73 Z1290 73) 89),(R (R Z7228 u74 74) u85 85),(R u89 (R u73 Z1290 73) 89),(R u89 (R u73 Z1290 73) 89)⟩,(R u112 Z2477 112),Z3737,Z6052⟩,⟨⟨(R u96 Z1606 96),(R (R Z7429 u77 77) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2786,Z4849,(R Z6356 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),(R Z6474 u85 85),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1657 96),(R Z7503 u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 (R u89 Z2928 89) 113),Z5028⟩,⟨⟨Z590,(R Z6933 u77 77),Z590,Z590⟩,(R u48 Z2044 48),Z3179,Z5262⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7109 u85 85),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R (R Z2344 u77 77) u105 105),Z3528,Z5723⟩,⟨⟨(R u32 Z1430 32),(R (R Z7297 u75 75) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2557 113),Z3842,(R Z6142 u105 105)⟩⟩,⟨⟨⟨Z262,Z6600,Z262,Z262⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7568 u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2989,Z5071⟩,⟨⟨Z676,(R Z6980 u85 85),Z676,Z676⟩,Z2146,Z3260,Z5305⟩,⟨⟨Z1105,Z7149,Z1105,Z1105⟩,(R u112 Z2389 112),Z3620,Z5816⟩,⟨⟨(R Z1489 u25 25),(R (R Z7335 u75 75) u85 85),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u119 (R u113 Z2708 113) 119),Z3875,(R Z6244 u75 75)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6771 u75 75),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7666 u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3032,Z5146⟩,⟨⟨Z738,(R (R Z7056 u75 75) u85 85),Z738,Z738⟩,Z2208,Z3339,Z5495⟩,⟨⟨(R Z1195 u85 85),(R (R Z7192 u74 74) u77 77),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2437 112),Z3697,(R Z5982 u85 85)⟩,⟨⟨(R u32 Z1573 32),(R Z7402 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2770,Z4757,(R Z6314 u77 77)⟩⟩,⟨⟨⟨Z472,(R Z6849 u105 105),Z472,Z472⟩,⟨Z1972,Z7788,Z1972,Z1972⟩,Z3109,Z5217⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7082,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2269 112),Z3451,Z5624⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),(R (R Z7235 u74 74) u85 85),(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u112 Z2483 112),Z3758,(R Z6074 u105 105)⟩,⟨⟨(R u32 Z1633 32),(R Z7445 u77 77),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u119 Z2823 119),Z4875,Z6384⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z6488 u85 85),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7510 u85 85),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2946,Z5058⟩,⟨⟨(R Z617 u74 74),(R Z6941 u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u48 Z2050 48),Z3184,Z5266⟩,⟨⟨Z992,(R Z7116 u85 85),Z992,Z992⟩,(R u48 Z2349 48),Z3536,Z5738⟩,⟨⟨(R u96 Z1446 96),(R (R Z7302 u75 75) u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u51 (R u49 Z2591 49) 51),Z3858,Z6160⟩⟩,⟨⟨⟨Z289,Z6684,Z289,Z289⟩,⟨Z1819,(R Z7643 u85 85),Z1819,Z1819⟩,Z2998,Z5103⟩,⟨⟨Z680,Z7007,Z680,Z680⟩,(R Z2183 u105 105),(R u48 (R u32 Z3283 32) 48),Z5310⟩,⟨⟨Z1140,(R Z7156 u105 105),Z1140,Z1140⟩,(R u48 Z2404 48),Z3637,Z5859⟩,⟨⟨(R u32 Z1522 32),(R Z7362 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u119 (R u113 Z2719 113) 119),Z3879,(R Z6260 u75 75)⟩⟩,⟨⟨⟨Z353,(R Z6784 u77 77),Z353,Z353⟩,⟨Z1930,Z7733,Z1930,Z1930⟩,(R Z3046 u115 115),Z5164⟩,⟨⟨Z747,(R Z7065 u75 75),Z747,Z747⟩,(R Z2236 u105 105),Z3395,Z5505⟩,⟨⟨(R u32 Z1215 32),(R (R Z7199 u74 74) u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2461 48),Z3704,Z6026⟩,⟨⟨(R u32 Z1578 32),(R (R Z7411 u77 77) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2776,Z4779,(R (R Z6324 u77 77) u105 105)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z6860,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1988,Z3132,Z5236⟩,⟨⟨Z883,Z7087,Z883,Z883⟩,(R u112 Z2287 112),Z3456,Z5649⟩,⟨⟨Z1326,(R Z7255 u74 74),Z1326,Z1326⟩,(R u113 Z2507 113),Z3762,Z6100⟩,⟨⟨(R u96 Z1644 96),(R (R Z7454 u77 77) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u119 (R Z2834 u115 115) 119),Z4897,Z6412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16684 ok16684)
