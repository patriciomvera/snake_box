import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s44980 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 9224317900536851087428) (lf 1106053)) (node (lf 10920724719606218145800) (lf 7896026217641687826484) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 118210990497927) (lf 1157540566243360838) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 9076689875064563744782) (lf 1827025) (lf 1827025))) (node (node (lf 42333143965709) (lf 3211631) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 9372062999808240975958) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 7231862342004387381256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 1098987168514752532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1466515) (lf 7895918111459421437968) (lf 1466515) (lf 1466515)) (node (lf 100617327796375) (lf 725162012908371982) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 801717702841499660) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 9076743922658138800150) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 119859250970780) (lf 7379517370382741323804) (lf 119859250970780) (lf 119859250970780)) (node (lf 16980091053) (lf 1157560354231730198) (lf 16980091053) (lf 16980091053)) (node (lf 67626341195859) (lf 9076743917160580661260) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204310388927) (lf 9076680881059448520742) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 9224480031222948347974) (lf 11208302727)) (node (lf 6789194545579406164104) (lf 9150512902146787754038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 1098993768604794962) (lf 13490512069) (lf 13490512069)) (node (lf 16242229442) (lf 738672804676943892) (lf 16242229442) (lf 16242229442))) (node (node (lf 7527046286980976582788) (lf 3309943) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 168228903354419) (lf 1157515273314795528) (lf 168228903354419) (lf 168228903354419)) (node (lf 131406606491791) (lf 7305712368694143107080) (lf 131406606491791) (lf 131406606491791)) (node (lf 1974481) (lf 1126034055449444372) (lf 1974481) (lf 1974481))) (node (node (lf 1252047977422454807) (lf 9371765723749927010320) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639449) (lf 1071945231530573838) (lf 3825639449) (lf 3825639449)) (node (lf 65426915254343) (lf 9002686724887965515788) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130805) (lf 7305712384087305895972) (lf 16712130805) (lf 16712130805))) (node (node (lf 86441664369572614550765582) (lf 7895990176750040891422) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 1157555957124677668) (lf 12819292319) (lf 12819292319)) (node (lf 16846119123) (lf 6051207674188580175886) (lf 16846119123) (lf 16846119123)) (node (lf 3252619) (lf 9224317884044176670758) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188989886728962057) (lf 3293511) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1548461) (lf 7896134307331279798330) (lf 1548461) (lf 1548461)) (node (lf 981897982156300482) (lf 7748263089678137262088) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175128745) (lf 945846087204503572) (lf 16175128745) (lf 16175128745))) (node (node (lf 113810124972175) (lf 3375485) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412517) (lf 1157559253780561928) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448521) (lf 8781541966586139164680) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 7748380190965030502422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7895918115861830975622) (lf 6641539518842936737816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67624193450035) (lf 141299189956628) (lf 67624193450035) (lf 67624193450035)) (node (lf 118211661586583) (lf 7453232280287582666764) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702428837122097210) (lf 8781541981979301953572) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319057) (lf 7822203205952626606120) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 1157540564095877158) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 8781388847497343172622) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 8781541989675883348018) (lf 3408145) (lf 3408145)))) (node (node (node (lf 6198790635083801870468) (lf 3227987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745419407) (lf 9298122896727891165262) (lf 11745419407) (lf 11745419407)) (node (lf 14027432077) (lf 801715503818244104) (lf 14027432077) (lf 14027432077)) (node (lf 16913400012) (lf 909824986230177812) (lf 16913400012) (lf 16913400012))) (node (node (lf 82208726765350394861289480) (lf 981897981551394894) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 1157532865769537548) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211795902611) (lf 9224479997138087886856) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664330421) (lf 8781532967083465801750) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 828750302635278472) (lf 7822320290746845429784) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124077) (lf 747686058896179222) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 7748515293456293724172) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 9076897052742051069988) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 161631296618535) (lf 9371756733043346669614) (lf 161631296618535) (lf 161631296618535)) (node (lf 1459212463857270853) (lf 1071954578654478386) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 7748434229762512535566) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 9224471013028577312818) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 9076897070334237114436) (lf 1597575)) (node (lf 92919941079177) (lf 8043708256622689763380) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 1107994370789785670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 9002920913168100835342) (lf 1810641) (lf 1810641))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9372063014101892137072) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 8781388844198808289288) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 1071967769371164692) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190542357) (lf 9371702673355143708688) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322663) (lf 747686058359308302) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785989) (lf 945832893064839180) (lf 121510330785989) (lf 121510330785989)) (node (lf 135805995245751) (lf 9224470997635414523926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 33537050976269) (lf 7822320292945868685340) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 1157516374705487908) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 9224479999337111142412) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099197104318) (lf 8781541983078813581350) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355835527) (lf 3440961) (lf 9224317903835385970762) (lf 13355835527)) (node (lf 1523884) (lf 8855401025763917086774) (lf 1523884) (lf 1523884)) (node (lf 119310502125705) (lf 1157559260625666158) (lf 119310502125705) (lf 119310502125705)) (node (lf 1958119) (lf 891795194289242132) (lf 1958119) (lf 1958119))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 133602945179827) (lf 1157522969896304648) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 9002812823478508863496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 7231862349700968775702) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 7896107262643771342864) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 1107974028549603342) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 6567779557548658819084) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 9002812838871671652388) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095695) (lf 7896017198347805163550) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 1157560355171254308) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 7305586271203111387150) (lf 6241869909) (lf 6241869909)) (node (lf 3416479) (lf 9076897053841562697766) (lf 3416479) (lf 3416479)))) (node (node (node (lf 110511187370119) (lf 3424585) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611185293) (lf 8043744288718243676218) (lf 11611185293) (lf 11611185293)) (node (lf 1679437) (lf 9224002615577585745928) (lf 1679437) (lf 1679437)) (node (lf 16174882985) (lf 1125990074983677972) (lf 16174882985) (lf 16174882985))) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (node (lf 93091568025198314593222676) (lf 88520081440780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 7748542312855034740744) (lf 16174948557) (lf 16174948557)) (node (lf 8389566549) (lf 9224119716864478986262) (lf 8389566549) (lf 8389566549))) (node (node (lf 7896026205551422750854) (lf 6715371531134182948888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16845873339) (lf 108862456250388) (lf 16845873339) (lf 16845873339)) (node (lf 135804116066455) (lf 9076545758776975998988) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067032763) (lf 7748542328248197529636) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315079681447624741) (lf 7379517376979811090472) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1450145) (lf 1157559255793827878) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 6567788565847425204238) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 7748542335944778924082) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379454317793767399558) (lf 3391829) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040452239) (lf 9371927887421373104206) (lf 16040452239) (lf 16040452239)) (node (lf 14832738445) (lf 1071931485487005704) (lf 14832738445) (lf 14832738445)) (node (lf 138554572898476) (lf 1107983372787269652) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 82209907429036952849055752) (lf 1117009268907638868) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 30239992635415) (lf 909815644810723340) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929188018558074372242) (lf 6124958620587021942796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513849524) (lf 7453376400973216923670) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 972878685320454280) (lf 9372080980121890029592) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107765) (lf 882794047717539862) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 9224254819355742208012) (lf 16711885015) (lf 16711885015)) (node (lf 16980549853) (lf 7305712385186817523750) (lf 16980549853) (lf 16980549853))) (node (node (lf 96218610196615) (lf 9371765740242601426990) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747289221) (lf 1107983375673507890) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 9224173755661961019406) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 8781541999571487998020) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 11074084997) (lf 3195187) (lf 8781560015069509140550) (lf 11074084997)) (node (lf 101716168335497) (lf 9372062981116543303732) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 945866983227408458) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105561) (lf 9002956941965119864846) (lf 2105561) (lf 2105561))) (node (node (lf 112710479093893) (lf 3441009) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879686289) (lf 725156514947497992) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 6567788562548890320904) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788145326) (lf 1071972167417741332) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1243039680132481045) (lf 9371729694952907980816) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 9076653869361651925158) (lf 1157522970298957838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 1125976880844013580) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372063017957968232630) (lf 7305658340891777351716) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 85837127663781805736230924) (lf 9372080982320913285148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 1157532867380150308) (lf 4228243487) (lf 4228243487)) (node (lf 16846135515) (lf 882783596853755918) (lf 16846135515) (lf 16846135515)) (node (lf 1056889) (lf 7748542329347709157414) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 9224480033421971603530) (lf 7305658333200028598407)) (node (lf 1351112876580175884) (lf 9150566945342316298294) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13490495625) (lf 1157562559563251828) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 1098960780235292692) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154370575) (lf 3539321) (lf 3154370575) (lf 3154370575)) (node (lf 1089971177462849682) (lf 1157533965012746248) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965263) (lf 7453367386077380771848) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 8781388851895389683734) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879239) (lf 8043744265628499492880) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622761) (lf 88520752545812) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 7748371178268217606156) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 7453367401470543560740) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843072142) (lf 7896134291938117009438) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564861) (lf 1157522971909570598) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 9076473702282449567758) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7453367409167124955186) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499205) (lf 3195211) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123585063) (lf 9372080998813587701818) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912724082829) (lf 6567680476157833232392) (lf 114912724082829) (lf 114912724082829)) (node (lf 131956832010408) (lf 909818389160312852) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 927837190414786694) (lf 981891933230809140) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702322573477) (lf 738678858970333196) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 9224281838754483224584) (lf 16174948497) (lf 16174948497)) (node (lf 136905641320661) (lf 7748434234160559046678) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 48929945346069) (lf 6715425574329711493144) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564859) (lf 141301337702420) (lf 1564859) (lf 1564859)) (node (lf 9076770979996205891734) (lf 7453286323483111211020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663513274) (lf 9224281854147646013476) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 99517413499013) (lf 8043708250025619996712) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 882803394304573490) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 7748380186566983991310) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 9224281861844227407922) (lf 3162391) (lf 3162391)))) (node (node (node (lf 614415) (lf 3178845) (lf 614415) (lf 614415)) (node (lf 8781505959783715618958) (lf 9371909876321398472788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028331806791) (lf 7305586267904576503816) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856700463) (lf 945863679390810132) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697043081) (lf 1144046259834699888) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 1071945231396356108) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 7748272099076415275020) (lf 48933972369477) (lf 48933972369477)) (node (lf 69827109511223) (lf 9224263832052555104278) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14698127507) (lf 9371657643955939688476) (lf 14698127507) (lf 14698127507)) (node (lf 12685107381) (lf 1157536164975558678) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 9076689873965052117004) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 9002812839971183280166) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1035927981531660455) (lf 9298086850338686091310) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 954875284410613892) (lf 891820489163980868) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 778329) (lf 8781532962685419290638) (lf 778329) (lf 778329)) (node (lf 3522847) (lf 7748542345840383574084) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 13221798021) (lf 3326259) (lf 9076743949046417866822) (lf 13221798021)) (node (lf 12416524453) (lf 9371846809433940754486) (lf 12416524453) (lf 12416524453)) (node (lf 12101460473106039095304) (lf 1157560357721391178) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9445732885817342951584) (lf 9076870019049658892302) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918820095555379332) (lf 3539313) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8855234388183685070992) (lf 141296371138568) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717199) (lf 7748380183268449107976) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200477232) (lf 1099009158747635732) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 47830836387863) (lf 7379517363785671557136) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 1157533965415399438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070630109380) (lf 7231799293808627335180) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 9002758795676143108132) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 7822176178857304195102) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 909817295487451172) (lf 12819325103) (lf 12819325103)) (node (lf 14967070923) (lf 1071934784021889038) (lf 14967070923) (lf 14967070923)) (node (lf 2105593) (lf 9224281855247157641254) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3162439) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992677) (lf 9372026953419035902006) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 6124949611188743929864) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 801730896981164052) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365063) (lf 3244411) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 945844441561317384) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583965257) (lf 9076680864566774104072) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 6567788570245471715350) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145171) (lf 9372080975723843518480) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622825) (lf 141298250317844) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 9224110704167666089996) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727731871803) (lf 9076680879959936892964) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 9371909846634584522782) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 1157533967026012198) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 7231862345302922264590) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 9076680887656518287410) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001391241) (lf 3457357) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702671) (lf 9372081008709192351820) (lf 11879702671) (lf 11879702671)) (node (lf 14832738507) (lf 7748272096877392019464) (lf 14832738507) (lf 14832738507)) (node (lf 16980517069) (lf 1107976775717404692) (lf 16980517069) (lf 16980517069))) (node (node (lf 9346855575561) (lf 963877534855512118) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 801729253753634828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 185823237144659) (lf 9224317867551502254088) (lf 185823237144659) (lf 185823237144659)) (node (lf 134706483601589) (lf 9224173760060007530518) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101715094462601) (lf 7379517368183718068248) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856947) (lf 135250735710228) (lf 16845856947) (lf 16845856947)) (node (lf 8120901719) (lf 9076599801972504543244) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 9224317882944665042980) (lf 2072701) (lf 2072701))) (node (node (lf 98967590576260) (lf 8043708252224643252268) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 909824992068845618) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 9224119712466432475150) (lf 6375989279) (lf 6375989279)) (node (lf 3326231) (lf 9224317890641246437426) (lf 3326231) (lf 3326231)))) (node (node (node (lf 5167521805) (lf 3440993) (lf 5167521805) (lf 5167521805)) (node (lf 3288719377) (lf 9298140915524447191126) (lf 3288719377) (lf 3288719377)) (node (lf 61028197556239) (lf 9002686722688942260232) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 1126007667169984532) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252833928) (lf 7379400270195359711248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669491) (lf 1157560353560641548) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 9224011624975863758860) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684415537923153974) (lf 9076707893861119770646) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 14698373279) (lf 9371729701549977747484) (lf 14698373279) (lf 14698373279)) (node (lf 12685058221) (lf 1157555956185153558) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 9002920912068589207564) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 7453367402570055188518) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1384489) (lf 9371927869829187059758) (lf 1384489) (lf 1384489)) (node (lf 179226167328839) (lf 1157559257807093828) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 7453376396575170412558) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 9224281871739832057924) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1204357) (lf 3326247) (lf 9003083072441500418116) (lf 1204357)) (node (lf 10920724719606218129416) (lf 9371765743541136310324) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 118211393151111) (lf 1157555959406379078) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 9224263827654508593166) (lf 2105567) (lf 2105567))) (node (node (lf 86321394720901) (lf 3244399) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703081) (lf 9372081014206750490710) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 7305649318299359805448) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 1107994367903711252) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1728659) (lf 9371657637358869921808) (lf 1728659) (lf 1728659)) (node (lf 135801968418983) (lf 1157507577135939598) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400518164) (lf 882782497342128140) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775308983) (lf 9224317875248083648534) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250954386) (lf 7896026204447548293148) (lf 119859250954386) (lf 119859250954386)) (node (lf 16980091037) (lf 1125988427595989014) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 9003083041655174840332) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099734106334) (lf 9224254833649393369126) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8781596046065551425610) (lf 13355786375)) (node (lf 12550791341) (lf 9298086854736732602422) (lf 12550791341) (lf 12550791341)) (node (lf 110514274869385) (lf 1108000967859552338) (lf 110514274869385) (lf 110514274869385)) (node (lf 958533) (lf 747680004065902612) (lf 958533) (lf 958533))) (node (node (lf 1171471) (lf 3342711) (lf 1171471) (lf 1171471)) (node (lf 168229171789875) (lf 747686057956655112) (lf 168229171789875) (lf 168229171789875)) (node (lf 8781650092566125297862) (lf 7453286321284087955464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974449) (lf 1126035154961088532) (lf 1974449) (lf 1974449))) (node (node (lf 1252047979033067543) (lf 7379535378184181071888) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639541) (lf 1157555955648282638) (lf 8120639541) (lf 8120639541)) (node (lf 52232641470535) (lf 9076473701182937939980) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775554777) (lf 7453286336677250744356) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671546511) (lf 9371729702649489375262) (lf 10671546511) (lf 10671546511)) (node (lf 17114325175) (lf 1098968479837356068) (lf 17114325175) (lf 17114325175)) (node (lf 16846119115) (lf 6124994650483552600078) (lf 16846119115) (lf 16846119115)) (node (lf 3285391) (lf 9003083055948826001446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92918464454791) (lf 3342663) (lf 92918464454791) (lf 92918464454791)) (node (lf 1417357) (lf 8043708259921224646714) (lf 1417357) (lf 1417357)) (node (lf 113263389532354) (lf 8781280757807751200776) (lf 113263389532354) (lf 113263389532354)) (node (lf 16711999689) (lf 1071946878649925652) (lf 16711999689) (lf 16711999689))) (node (node (lf 113811198713999) (lf 3391869) (lf 113811198713999) (lf 113811198713999)) (node (lf 64324987412501) (lf 1157560353292206088) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948559) (lf 9002902895471056437256) (lf 16174948559) (lf 16174948559)) (node (lf 8121131093) (lf 8781397859094644441110) (lf 8121131093) (lf 8121131093))) (node (node (lf 7896026205551489900690) (lf 7379409281792660979736) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1414197357364871227) (lf 107762944606228) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804116164759) (lf 7748380185467472363532) (lf 135804116164759) (lf 135804116164759)) (node (lf 1702429936633724986) (lf 9002902910864219226148) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1351717) (lf 9371729708147047514152) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 1071947981584711718) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 9002749776382260445198) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 9002902918560800620594) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379382255801213173892) (lf 3277139) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040452263) (lf 9371909873022863589454) (lf 16040452263) (lf 16040452263)) (node (lf 14832738501) (lf 882780298318872584) (lf 14832738501) (lf 14832738501)) (node (lf 16913399980) (lf 945853783786012692) (lf 16913399980) (lf 16913399980))) (node (node (lf 82209907356971112272592904) (lf 1135020368882270286) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 891801246301208588) (lf 1499191) (lf 1499191)) (node (lf 133604958691475) (lf 639588114242846732) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863572) (lf 9002893895968383074326) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 972865490711134344) (lf 7896107267041817853976) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094124061) (lf 1157516373765963798) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 8781532961585907662860) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 9224471005331995918372) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 161631833489447) (lf 7600878309163263246382) (lf 161631833489447) (lf 161631833489447)) (node (lf 117111747322053) (lf 1157555958064201778) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070879) (lf 8781451897892126474254) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 9224480020227832070194) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597587) (lf 3391789) (lf 9224471022924181962820) (lf 1597587)) (node (lf 11342766245) (lf 8855392017465150701620) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 1157560357452955718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105565) (lf 9076707889463073259534) (lf 2105565) (lf 2105565))) (node (node (lf 112710479126669) (lf 3342703) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 9372081028500401651824) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 9002749773083725561864) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788341966) (lf 1098989367538040852) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 46732801155093) (lf 7822194185559232315408) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 1157516373229092878) (lf 135802505322647) (lf 135802505322647)) (node (lf 134705007206611) (lf 1071933684510261260) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310192311) (lf 9224480004834669281302) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237020685) (lf 9371900838335818137628) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341883) (lf 801730904430362660) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 738668406630416398) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 9002902911963730853926) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208417415) (lf 3473729) (lf 9003083075740035301450) (lf 11208417415)) (node (lf 1523886) (lf 9150548930943806783542) (lf 1523886) (lf 1523886)) (node (lf 13490512009) (lf 1157560360137310318) (lf 13490512009) (lf 13490512009)) (node (lf 2023655) (lf 909809593067159572) (lf 2023655) (lf 2023655))) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (node (lf 133602810945683) (lf 882794046778015752) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125265038) (lf 9076599799773481287688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 7305649325995941199894) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 8043708236831480463376) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639145) (lf 1157560353694859278) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 7231862344203410636812) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712114393) (lf 9076599815166644076580) (lf 16712114393) (lf 16712114393))) (node (node (lf 14966579343) (lf 9371756724247253647390) (lf 14966579343) (lf 14966579343)) (node (lf 516145) (lf 1125990077601628196) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 7453160223793056235534) (lf 6241869901) (lf 6241869901)) (node (lf 3449251) (lf 9224471006431507546150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992653) (lf 9298122885732774887482) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 639585915219591176) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16711753897) (lf 801731996492808212) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198828687) (lf 3506559) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973740197) (lf 141296639574028) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 8781559980984648679432) (lf 14027432081) (lf 14027432081)) (node (lf 8389566517) (lf 7231925400095752077334) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 7379454317788934766616) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 141300532297748) (lf 16845873339) (lf 16845873339)) (node (lf 9076798002144061571270) (lf 9224119711366920847372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857179) (lf 8781559996377811468324) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 99517413531813) (lf 7896026211044618059816) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 1107976778603741222) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 7231871352502177021966) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 8781560004074392862770) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7379454317793767399556) (lf 3359067) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015105872015) (lf 9372026966613175435342) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 1107960283042840584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 1125997771565187092) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 1144031966183538774) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633258023) (lf 909804099200434188) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206032956583854226) (lf 6567680478356856487948) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982617780) (lf 7748524306153106620438) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10671595667) (lf 6715326497336932417564) (lf 10671595667) (lf 10671595667)) (node (lf 4094009373) (lf 891801246972297238) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 7453376395475658784780) (lf 14564384921) (lf 14564384921)) (node (lf 16980549821) (lf 7453286337776762372134) (lf 16980549821) (lf 16980549821))) (node (node (lf 127005875314855) (lf 7896134300734210031662) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284611965122) (lf 1157560356110778418) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587343) (lf 7305793436785970806798) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 9002902928456405270596) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221568645) (lf 3227955) (lf 9002920943954426413126) (lf 13221568645)) (node (lf 12416524455) (lf 9372080995515052818484) (lf 12416524455) (lf 12416524455)) (node (lf 40136939708425) (lf 1157540566511796298) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 9076743918260092289038) (lf 1777825) (lf 1777825))) (node (node (lf 112711552835717) (lf 3457393) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 1157502079175065608) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 7231871349203642138632) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712428351662) (lf 1098993765584617492) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1243039680132513813) (lf 7379508356586416799760) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9076653869361651925142) (lf 882794047180668942) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 6051207673089068548108) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150697582724241866934) (lf 7453232293481722200100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12684861581) (lf 6420223629252828135454) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 891802896977936420) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 891790796242714638) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 8781559997477323096102) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3178821) (lf 9003083080138081812562) (lf 1122313)) (node (lf 11879686309) (lf 9298140897932261146678) (lf 11879686309) (lf 11879686309)) (node (lf 14027399305) (lf 1157562559697469558) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 1107967979624251412) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301854223) (lf 3187075) (lf 5301854223) (lf 5301854223)) (node (lf 1089973376486105234) (lf 909801896485855240) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5436465169) (lf 7748515291257270468616) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 9002749780780306956310) (lf 16846315731) (lf 16846315731))) (node (node (lf 118209782161559) (lf 9371909838938003128336) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 141297310679060) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 8781388846397831544844) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 7748515306650433257508) (lf 2056315) (lf 2056315))) (node (node (lf 270367) (lf 9150512888952648220702) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 882796797234806822) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 9224047654872394416142) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 7748515314347014651954) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049777679) (lf 9371909869724328706120) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793849541) (lf 7231763262812585050120) (lf 121509793849541) (lf 121509793849541)) (node (lf 136354878521512) (lf 945847186716147732) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 927837191354318991) (lf 1116999922052169780) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702591025317) (lf 1157515273583230988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 8781596009781667708936) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 8781451902290172985366) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84628054252200188107210772) (lf 7379508360984463310872) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845889723) (lf 141303216979988) (lf 16845889723) (lf 16845889723)) (node (lf 9076798002144061472918) (lf 7748434228663000907788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663316666) (lf 8781596025174830497828) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 98967590600869) (lf 9372026945722454507560) (lf 98967590600869) (lf 98967590600869)) (node (lf 1630403) (lf 882803392157089842) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 8781397854696597929998) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 8781596032871411892274) (lf 3211543) (lf 3211543)))) (node (node (node (lf 146240012664844) (lf 3318163) (lf 146240012664844) (lf 146240012664844)) (node (lf 1450033) (lf 9372026969911710318676) (lf 1450033) (lf 1450033)) (node (lf 52232104534087) (lf 7453160220494521352200) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826438094895) (lf 1071964470836232212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674566190327676371080) (lf 1144052856904466556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 1098966829160628236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972369429) (lf 8781289767206029213708) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440148023) (lf 7748542320551616135190) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14698373277) (lf 6641584557038233780252) (lf 14698373277) (lf 14698373277)) (node (lf 12685107373) (lf 945844442500841494) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 9224263826554996965388) (lf 16711885001) (lf 16711885001)) (node (lf 69827243728991) (lf 9076599816266155704358) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1035923583082487942) (lf 9371873826633658515502) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1630279) (lf 909834887673495620) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 9002893891570336563214) (lf 778321) (lf 778321)) (node (lf 3178789) (lf 8781560013969997512772) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 882795696314450053) (lf 3391797) (lf 9076870049835984470086) (lf 882795696314450053)) (node (lf 11342749833) (lf 7896134305132256542774) (lf 11342749833) (lf 11342749833)) (node (lf 12101460473106039078920) (lf 1126010968322555978) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1990887) (lf 9076897040647423164430) (lf 1990887) (lf 1990887))) (node (node (lf 918828891648401540) (lf 3211639) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466419) (lf 725162012505718792) (lf 1466419) (lf 1466419)) (node (lf 131406606491847) (lf 9002758780282980319240) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974511) (lf 1108016358136594452) (lf 1974511) (lf 1974511))) (node (node (lf 47832447000599) (lf 7527091316375616405520) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 909815644944941070) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269653364932) (lf 7305586270103599759372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643749955258445950812216) (lf 9076545771971115532324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882882575) (lf 9371702681051725103134) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 909817293339967524) (lf 12819325087) (lf 12819325087)) (node (lf 16846151899) (lf 1098956382188765198) (lf 16846151899) (lf 16846151899)) (node (lf 2105585) (lf 8781596026274342125606) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611185293) (lf 9298276005921082507318) (lf 11611185293) (lf 11611185293)) (node (lf 6107553867) (lf 6567671468958578475016) (lf 6107553867) (lf 6107553867)) (node (lf 15503777959) (lf 882795691481792532) (lf 15503777959) (lf 15503777959))) (node (node (lf 96216999387271) (lf 3277179) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579221) (lf 1157540562082611208) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436416017) (lf 9224254817156718952456) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 7231871356900223533078) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 6715317487938654404632) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622809) (lf 91270269943828) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 6567788564747913576460) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243499579) (lf 9224254832549881741348) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 9372026940224896368670) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 909818394999078950) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 7305649321597894688782) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 9224254840246463135794) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187435657) (lf 3539279) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468655) (lf 8043744299713359953998) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849485) (lf 9076437670186895654920) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517037) (lf 1125991174495322132) (lf 16980517037) (lf 16980517037))) (node (node (lf 26939175854093) (lf 981891933365026870) (lf 26939175854093) (lf 26939175854093)) (node (lf 1098981675520925874) (lf 882782497342234636) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 185823505580115) (lf 9003083039456151584776) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 7305793441184017317910) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119307280507017) (lf 7527091320773662916632) (lf 119307280507017) (lf 119307280507017)) (node (lf 16845856947) (lf 141303753916436) (lf 16845856947) (lf 16845856947)) (node (lf 5973385289) (lf 9224173754562449391628) (lf 5973385289) (lf 5973385289)) (node (lf 68727732084797) (lf 9003083054849314373668) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1368103) (lf 9372026947921477763116) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 1157536166854606898) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523603999) (lf 7231925395697705566222) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 9003083062545895768114) (lf 3408153) (lf 3408153)))) (node (node (node (lf 3020136461) (lf 3473761) (lf 3020136461) (lf 3020136461)) (node (lf 7583703087) (lf 9371927891819419615318) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330887) (lf 9076473698983914684424) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648386740299874350) (lf 909835981346619412) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1237139) (lf 7379409277394614468624) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 1125988426924900364) (lf 101717107859607) (lf 101717107859607)) (node (lf 46734814781461) (lf 675616911396077580) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684412239320891446) (lf 9224281846451064619030) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14698373267) (lf 7379508363183486566428) (lf 14698373267) (lf 14698373267)) (node (lf 12685058205) (lf 1098966829831716886) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978131) (lf 9076707888363561631756) (lf 67626206978131) (lf 67626206978131)) (node (lf 140204578889967) (lf 7748515307749944885286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 22542605918217) (lf 9372026949020989390894) (lf 22542605918217) (lf 22542605918217)) (node (lf 118211393167559) (lf 909835987185123398) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7748524301755060109326) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 8781596042767016542276) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1597573) (lf 3424553) (lf 9076870048736472842308) (lf 1597573)) (node (lf 97318121824421) (lf 7822320306140008218676) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489772093634) (lf 1098987171535028294) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 7748542316153569624078) (lf 1826977) (lf 1826977))) (node (node (lf 95117487743109) (lf 3260783) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583703057) (lf 9372026973210245202010) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 7453223270889304653832) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452463) (lf 1126008766681628692) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 6420223621556246741008) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 738678859104550926) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311307530437) (lf 891789696731086860) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421719) (lf 9076870023447705403414) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 119859250970770) (lf 9371765730346996776988) (lf 119859250970770) (lf 119859250970770)) (node (lf 1564735) (lf 1157562553255018518) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770185298) (lf 9076897039547911536652) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445881521099734106302) (lf 7453376409769309945894) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3375425) (lf 9002956974950468698186) (lf 10134610055)) (node (lf 12483674284) (lf 7896161326730020814902) (lf 12483674284) (lf 12483674284)) (node (lf 14027399367) (lf 1157560358258262098) (lf 14027399367) (lf 14027399367)) (node (lf 958501) (lf 801723200399654932) (lf 958501) (lf 958501))) (node (node (lf 2080514063) (lf 3375481) (lf 2080514063) (lf 2080514063)) (node (lf 168229171806259) (lf 1157516372826439688) (lf 168229171806259) (lf 168229171806259)) (node (lf 8191291231262545068174) (lf 7748434226463977652232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 6125057705276382412822) (lf 16577896691) (lf 16577896691))) (node (node (lf 1252047979033116695) (lf 7527172381168909221904) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639529) (lf 1098966829294845966) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 9224047653772882788364) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 7748434241857140441124) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12819095703) (lf 6715425577628246376478) (lf 12819095703) (lf 12819095703)) (node (lf 12819226783) (lf 1157559255659610148) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 6567716508253387145230) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 9076870032243798425638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110510650499207) (lf 3375433) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686309) (lf 9298086856935755857978) (lf 11879686309) (lf 11879686309)) (node (lf 119860459299010) (lf 9002641686692668473352) (lf 119860459299010) (lf 119860459299010)) (node (lf 15503794345) (lf 1098968476816801812) (lf 15503794345) (lf 15503794345))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 1125988426656464904) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 9076689871766028861448) (lf 14027448465) (lf 14027448465)) (node (lf 8121131061) (lf 9002758787979561713686) (lf 8121131061) (lf 8121131061))) (node (node (lf 7896026202252887867526) (lf 7895918115857467949080) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107379) (lf 107760797122580) (lf 12685107379) (lf 12685107379)) (node (lf 135804653068487) (lf 8781397853597086302220) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067229403) (lf 9076689887159191650340) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 3020234789) (lf 7379508369780556333096) (lf 3020234789) (lf 3020234789)) (node (lf 1515681) (lf 1157555957258895398) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 9076536752677232869390) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 9076689894855773044786) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454313395251101828) (lf 3293523) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819226767) (lf 8855419053356566134862) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 909801896485748744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16107798700) (lf 1071954575231434772) (lf 16107798700) (lf 16107798700))) (node (node (lf 82209907429036952849072140) (lf 1144027568137027662) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 1157533965281181708) (lf 31339772698647) (lf 31339772698647)) (node (lf 133605361377491) (lf 5534662810227242549260) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863540) (lf 9076680872263355498518) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 972878685320454294) (lf 7896134288639582126104) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107771) (lf 801729254424723478) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 9002893890470824935436) (lf 14564384981) (lf 14564384981)) (node (lf 16980599029) (lf 9224480012531250675748) (lf 16980599029) (lf 16980599029))) (node (node (lf 161631833538599) (lf 7896026214343152943150) (lf 161631833538599) (lf 161631833538599)) (node (lf 112713432342661) (lf 1098976176418750514) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038159) (lf 9002812826777043746830) (lf 14967038159) (lf 14967038159)) (node (lf 3391773) (lf 7453376426261984362564) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 106662426886276) (lf 3359023) (lf 9224480030123436720196) (lf 106662426886276)) (node (lf 97318121824393) (lf 9371900851529957670964) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 1126008769299300422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 9224281842053018107918) (lf 1810593) (lf 1810593))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9372081032898448162936) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 9076536749378697986056) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788341934) (lf 1107996566926999572) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46732801187861) (lf 9371720687753653223440) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 801718802353233934) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 1098955282677137420) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968363734) (lf 6567788577942053109796) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164998020239958036) (lf 8043744272225569259548) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4228309039) (lf 801730902282879012) (lf 4228309039) (lf 4228309039)) (node (lf 14832853203) (lf 747675606019375118) (lf 14832853203) (lf 14832853203)) (node (lf 2105473) (lf 9076689888258703278118) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3506497) (lf 9076897073632771997770) (lf 13355901063)) (node (lf 1417261) (lf 9298122883533751631926) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1157562559160598638) (lf 14027399365) (lf 14027399365)) (node (lf 1892551) (lf 945838390622994452) (lf 1892551) (lf 1892551))) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213631667) (lf 1157532865501102088) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 9224173752363426136072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846348531) (lf 7453223278585886048278) (lf 16846348531) (lf 16846348531))) (node (node (lf 87421443301511) (lf 9150512881256066826256) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 1125988427059118094) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907479) (lf 7305649320498383061004) (lf 65427317907479) (lf 65427317907479)) (node (lf 16712114361) (lf 9224173767756588924964) (lf 16712114361) (lf 16712114361))) (node (node (lf 105014031999119) (lf 7896026205547059920926) (lf 105014031999119) (lf 105014031999119)) (node (lf 466993) (lf 1157562554194542628) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 7748308128972945932302) (lf 8389369947) (lf 8389369947)) (node (lf 3482023) (lf 9224480013630762303526) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 3490121) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 9371909862027747311674) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 6051171642093026263048) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549855944) (lf 882796790993436692) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 783713206245908614) (lf 954870333050617872) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025331) (lf 725162012774154252) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948553) (lf 9002920909869565952008) (lf 16174948553) (lf 16174948553)) (node (lf 68727329169461) (lf 7305712376390724501526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 7822176175558769311768) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325107) (lf 111061479538708) (lf 12819325107) (lf 12819325107)) (node (lf 8191327264458147414166) (lf 7231925394598193938444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138005018534075) (lf 9002920925262728740900) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 95119098552453) (lf 9371765736944066543656) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105505) (lf 1157560355305472038) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 7305658328797149446158) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 9002920932959310135346) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122893) (lf 3391835) (lf 122893) (lf 122893)) (node (lf 131403384938639) (lf 9372062995410194464846) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 6051207670890045292552) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 891820483057057812) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059465) (lf 1080983770423492698) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258007) (lf 945844441829752844) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056095482002) (lf 7231763265011608305676) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 9002902903167637831702) (lf 2023543) (lf 2023543))) (node (node (lf 12550660253) (lf 7379409283991684235292) (lf 12550660253) (lf 12550660253)) (node (lf 8389107757) (lf 1157533965952270358) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 7748524300655548481548) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 7748434242956652068902) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059360903) (lf 8043708253324154880046) (lf 100617059360903) (lf 100617059360903)) (node (lf 918844288368394372) (lf 1125997774183022642) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14966972575) (lf 7453367389375915655182) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 9076689904751377694788) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 11074117765) (lf 3277107) (lf 9076707920249398837318) (lf 11074117765)) (node (lf 11342766217) (lf 8043618185729653817398) (lf 11342766217) (lf 11342766217)) (node (lf 44535120453641) (lf 1157555959674814538) (lf 44535120453641) (lf 44535120453641)) (node (lf 2105553) (lf 9224317870850037137422) (lf 2105553) (lf 2105553))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 725157614459142152) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491851) (lf 7305658325498614562824) (lf 131406606491851) (lf 131406606491851)) (node (lf 1974385) (lf 1108000964973576212) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 7822230214356251344912) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1157532865903755278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 6124994649384040972300) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9372063017957162926262) (lf 7748380198661611896868) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14832345229) (lf 6715371534432717832222) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 1157533966891794468) (lf 8523341855) (lf 8523341855)) (node (lf 14967070931) (lf 909805195020632078) (lf 14967070931) (lf 14967070931)) (node (lf 2105599) (lf 9002920926362240368678) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 9076897078030818508882) (lf 22541666230281)) (node (lf 11879686285) (lf 9150666024534118629430) (lf 11879686285) (lf 11879686285)) (node (lf 14564270217) (lf 5239505895649074839560) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1125982378402168852) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3195259) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322962) (lf 909815644542287880) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5436448841) (lf 8781532959386884407304) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 9076536757075279380502) (lf 16846315699) (lf 16846315699))) (node (node (lf 100615985488019) (lf 9372026932528314974224) (lf 100615985488019) (lf 100615985488019)) (node (lf 16711622837) (lf 90170758299668) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415303) (lf 9002749775282748817420) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827377979483) (lf 8781532974780047196196) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 270365) (lf 9371873817837565493278) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 1157532867514368038) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 6125057700878335901710) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 8781532982476628590642) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567662002190) (lf 9372026963314640552008) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 13758980293) (lf 7305550239107557474312) (lf 13758980293) (lf 13758980293)) (node (lf 1117024664419893416) (lf 1071947978161569812) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 927837191354310790) (lf 1135014320561684532) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702859460773) (lf 747686058225090572) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033618231379) (lf 9002956938666584981512) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576213) (lf 9002812831175090257942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210760) (lf 7822230218754297856024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 134151224066068) (lf 16845889723) (lf 16845889723)) (node (lf 9076798001593970114710) (lf 8781451896792614846476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135045111048782010) (lf 9002956954059747770404) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 94569275629700) (lf 9372080988917983051816) (lf 94569275629700) (lf 94569275629700)) (node (lf 1663171) (lf 891810593559330866) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 9002758783581515202574) (lf 6376054815) (lf 6376054815)) (node (lf 3277079) (lf 9002956961756329164850) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 9372062998708729348180) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 7748308125674411048968) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253582) (lf 1098986069003108372) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 7674638256168252850316) (lf 7379382255796850196496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 1157559254048997388) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 9002650696090946486284) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975031351) (lf 8781559988681230073878) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12550660243) (lf 7379454319987958022172) (lf 12550660243) (lf 12550660243)) (node (lf 12685107357) (lf 1157540563022135318) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 7748542315054057996300) (lf 14564270233) (lf 14564270233)) (node (lf 69827243728959) (lf 9224173768856100552742) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1035927981128999046) (lf 9150548926545760272430) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179225630408775) (lf 945863684692525124) (lf 179225630408775) (lf 179225630408775)) (node (lf 761937) (lf 9076680867865308987406) (lf 761937) (lf 761937)) (node (lf 3195173) (lf 9002920942854914785348) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 9597689991) (lf 3359031) (lf 9076897071433748742214) (lf 9597689991)) (node (lf 11879653513) (lf 8043708257722201391158) (lf 11879653513) (lf 11879653513)) (node (lf 114912455614661) (lf 1157562556744679498) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 9224470993237368012814) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453732493) (lf 3252619) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 32439284441139) (lf 1157507576733286408) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 9224119709167897591816) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194321) (lf 1126030756914511892) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447049751) (lf 7822239221555506102288) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 1157536164438687758) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716100) (lf 7453160222693544607756) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13872528070710259286072) (lf 9224119724561060380708) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10551960982613844549654) (lf 9371720695450234617886) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 17114325179) (lf 945846092506480676) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 1107963581577723918) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188972293469110281) (lf 3227975) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1417381) (lf 9372062982216054931510) (lf 1417381) (lf 1417381)) (node (lf 1486237360290627659) (lf 7231754255613330292744) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081639) (lf 891802890870751252) (lf 16712081639) (lf 16712081639))) (node (node (lf 113809185431687) (lf 3309947) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834773) (lf 1157555955245629448) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965201) (lf 7453376393276635529224) (lf 7583965201) (lf 7583965201)) (node (lf 8389599349) (lf 7305658333195195957270) (lf 8389599349) (lf 8389599349))) (node (node (lf 118209782210711) (lf 7379400274593406222360) (lf 118209782210711) (lf 118209782210711)) (node (lf 9150418326558640242840) (lf 141298384551956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631447) (lf 7231871351402665394188) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936701104218) (lf 7453376408669798318116) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1319069) (lf 9372062969021915398174) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 1157536166049300518) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 7453223274187839537166) (lf 16980353243) (lf 16980353243)) (node (lf 3391755) (lf 7453376416366379712562) (lf 3391755) (lf 3391755)))) (node (node (node (lf 110512261177481) (lf 3162451) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221927) (lf 8855401038958056620110) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980237) (lf 675614712372822024) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 882803388063301652) (lf 16174915757) (lf 16174915757))) (node (node (lf 26939175854089) (lf 1144021519950659638) (lf 26939175854089) (lf 26939175854089)) (node (lf 1098979476296319140) (lf 882794047046451212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 185823505596499) (lf 9076897037348888281096) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 7453367393773962166294) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119309428007063) (lf 7896026202248525037592) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056379) (lf 738678859641421846) (lf 2056379) (lf 2056379)) (node (lf 8120901717) (lf 7305793435686459179020) (lf 8120901717) (lf 8120901717)) (node (lf 68727329235005) (lf 9076870031144286797860) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 30239724216359) (lf 9372080991117006307372) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167980613) (lf 945853789087875122) (lf 5167980613) (lf 5167980613)) (node (lf 14967070935) (lf 7305712371992677990414) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 9076870038840868192306) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5167620109) (lf 3514795) (lf 5167620109) (lf 5167620109)) (node (lf 3288702993) (lf 9150666042126304673878) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 6125057697579801018376) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192058031) (lf 945864778902454292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 7526983229984559317008) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 88520215658510) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158293) (lf 738667307118788620) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684415537855774774) (lf 8781596017478249103382) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 102265185861778) (lf 7822230220953321111580) (lf 102265185861778) (lf 102265185861778)) (node (lf 16980091061) (lf 1157559254720086038) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978123) (lf 9224281840953506480140) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204578824383) (lf 8781532975879558823974) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 26940786663433) (lf 9372062977818008420398) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486189767) (lf 1157536168196784198) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 8781541969884674048014) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 9002956971651933814852) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1204359) (lf 3506473) (lf 9224444001326417690692) (lf 1204359)) (node (lf 101716168335525) (lf 7896134304032744914996) (lf 101716168335525) (lf 101716168335525)) (node (lf 7896134315035445444742) (lf 1157559257941311558) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 8781559984283183562766) (lf 1810649) (lf 1810649))) (node (node (lf 112709673787525) (lf 3285391) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702701) (lf 9372081016405773746266) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 7748371176069194350600) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407143362735) (lf 945866977925742612) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 29139004497941) (lf 7822176171160722800656) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642742935) (lf 1157515273717448718) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771155) (lf 909804095509004300) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310421687) (lf 9076897045045469675542) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1286173) (lf 7527172387765978988572) (lf 1286173) (lf 1286173)) (node (lf 4228341807) (lf 747687708901818404) (lf 4228341807) (lf 4228341807)) (node (lf 12765696389844770185290) (lf 9224470992137856385036) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445881521099733975230) (lf 7748524314949199642662) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3408193) (lf 9076743951245441122378) (lf 11208351879)) (node (lf 1425580) (lf 9371900852629469298742) (lf 1425580) (lf 1425580)) (node (lf 14564270279) (lf 1157562557281550418) (lf 14564270279) (lf 14564270279)) (node (lf 565285) (lf 882787994900283412) (lf 565285) (lf 565285))) (node (node (lf 3154255887) (lf 3408249) (lf 3154255887) (lf 3154255887)) (node (lf 102816619602099) (lf 801729253485199368) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781587041621250719886) (lf 8781451894593591590920) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846332147) (lf 6567779563046216957974) (lf 16846332147) (lf 16846332147))) (node (node (lf 87421443301523) (lf 7822320286348798918672) (lf 87421443301523) (lf 87421443301523)) (node (lf 8120639513) (lf 1157559254183215118) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 6125057699778824273932) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130777) (lf 8781451909986754379812) (lf 16712130777) (lf 16712130777))) (node (node (lf 14966579351) (lf 7379508364282998194206) (lf 14966579351) (lf 14966579351)) (node (lf 17114325167) (lf 1107975676944629796) (lf 17114325167) (lf 17114325167)) (node (lf 1810525) (lf 7231799294908138962958) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 9224443984833743274022) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325703) (lf 3408201) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686285) (lf 9371873833230728282170) (lf 11879686285) (lf 11879686285)) (node (lf 119860593516738) (lf 9076428662987640897544) (lf 119860593516738) (lf 119860593516738)) (node (lf 16712081577) (lf 1107975676205760532) (lf 16712081577) (lf 16712081577))) (node (node (lf 113810124955783) (lf 3506557) (lf 113810124955783) (lf 113810124955783)) (node (lf 93091568025198314593337364) (lf 725157614727577612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432137) (lf 9224263824355973709832) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 9076545764274534137878) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7896026205551489900678) (lf 6641584554839210524696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548475) (lf 141300398063636) (lf 1548475) (lf 1548475)) (node (lf 122609976533143) (lf 9002758782482003574796) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067229371) (lf 9224263839749136498724) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3557105701) (lf 7822230227550390878248) (lf 3557105701) (lf 3557105701)) (node (lf 2105529) (lf 1098969579348983846) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 9224110705267177717774) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 9224263847445717893170) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793297612932) (lf 3342675) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583343) (lf 9298140911126400680014) (lf 16040583343) (lf 16040583343)) (node (lf 13758931085) (lf 945830694041583624) (lf 13758931085) (lf 13758931085)) (node (lf 16913105068) (lf 1098976173398310932) (lf 16913105068) (lf 16913105068))) (node (node (lf 82209907429036952849072136) (lf 1080980471888609364) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 65425170161715) (lf 909804095509110796) (lf 65425170161715) (lf 65425170161715)) (node (lf 8043744303020015894674) (lf 6051171644292049518604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004367540) (lf 9224254824853300346902) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7969822190145161576584) (lf 9372026936926361485336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074909) (lf 1157522970835828758) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 9076680866765797359628) (lf 14564384969) (lf 14564384969)) (node (lf 16980598973) (lf 7231925408891845099558) (lf 16980598973) (lf 16980598973))) (node (node (lf 100617059377319) (lf 9150404811357684154414) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111478853765) (lf 1157559256599134258) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587351) (lf 9076599803072016171022) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 7748524331441874059332) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 9463472261) (lf 3162419) (lf 7748542346939895201862) (lf 9463472261)) (node (lf 11879653543) (lf 9372026952319524274228) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1157562556476244038) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 8781596013080202592270) (lf 1777873) (lf 1777873))) (node (node (lf 95118293049477) (lf 3408241) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686313) (lf 141301337702433) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9224110701968642834440) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080995317645164718) (lf 1126010965704917012) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1243039678521868309) (lf 7822203192758487072784) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 7010591510958326464662) (lf 801729253887852558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 1107962482066096140) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372063017957968363702) (lf 7231871364596804927524) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478164998020239958028) (lf 9372026939125384740892) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 882795697723179044) (lf 4228309023) (lf 4228309023)) (node (lf 14832853195) (lf 801718802353127438) (lf 14832853195) (lf 14832853195)) (node (lf 1056895) (lf 9224263840848648126502) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 9224471026222716846154) (lf 13356032135)) (node (lf 11068316686594672459788) (lf 9371909859828724056118) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14564270277) (lf 1157560360539963508) (lf 14564270277) (lf 14564270277)) (node (lf 1892519) (lf 1071939182068416532) (lf 1892519) (lf 1892519))) (node (node (lf 43433863553039) (lf 3506553) (lf 43433863553039) (lf 43433863553039)) (node (lf 837769598330101906) (lf 891801246032773128) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436465225) (lf 7305793433487435923464) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 7748371183765775745046) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 9371873810140984098832) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622839) (lf 1157562552718147598) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 7453223273088327909388) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641107641) (lf 7305793448880598712356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 122606218043535) (lf 9371765731446508404766) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788214909369626001440) (lf 801732003941990438) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 9002686725987477143566) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 7305793456577180106802) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454789) (lf 3539273) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026184060967) (lf 9372026955618059157562) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432139) (lf 6124958618387998687240) (lf 14027432139) (lf 14027432139)) (node (lf 136355549855912) (lf 891803990382395412) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 927828394321764486) (lf 954870335466537012) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702859460787) (lf 1157507577001721868) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 9076707886164538376200) (lf 14027399313) (lf 14027399313)) (node (lf 7852433461) (lf 7453286328980669349910) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 7822203197156533583896) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001528610995) (lf 115459526115348) (lf 138001528610995) (lf 138001528610995)) (node (lf 9076798002144061571222) (lf 7305712370893166362636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663513306) (lf 9076707901557701165092) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 99517145063557) (lf 7822320299542938452008) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445588753034933305504) (lf 1157562554328760358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 7453232281387094294542) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 9076707909254282559538) (lf 3326229) (lf 3326229)))) (node (node (node (lf 614413) (lf 3539291) (lf 614413) (lf 614413)) (node (lf 131404458745999) (lf 9372081009808703979598) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535523139655) (lf 7231799291609604079624) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 909834881834975252) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316510998665) (lf 1144034165206794330) (lf 97316510998665) (lf 97316510998665)) (node (lf 34638307581975) (lf 1157540562351046668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 7305550241306580729868) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 9076689879462610255894) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12550643859) (lf 7895918118056491204636) (lf 12550643859) (lf 12550643859)) (node (lf 8389107741) (lf 909815645481811990) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 9002902897670079692812) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 8781451911086266007590) (lf 2089087) (lf 2089087))) (node (node (lf 819750800968704134) (lf 9150512897748741242926) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 954873085387358340) (lf 1157562555134066738) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114587295) (lf 7748515294555805351950) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 9224263857341322543172) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 13221601413) (lf 3309875) (lf 9002956972751445442630) (lf 13221601413)) (node (lf 11879653541) (lf 9297996782744185028662) (lf 11879653541) (lf 11879653541)) (node (lf 48933166964745) (lf 1107996569813041226) (lf 48933166964745) (lf 48933166964745)) (node (lf 1712289) (lf 9003083042754686468110) (lf 1712289) (lf 1712289))) (node (node (lf 774704907479523460) (lf 3506545) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174686353) (lf 1157503178686709768) (lf 16174686353) (lf 16174686353)) (node (lf 122609439694991) (lf 7453232278088559411208) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161132323012656) (lf 1126015363751493652) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 30238650343447) (lf 9371756716550672252944) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 891801246435426318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716114) (lf 6567716507153875517452) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372058511608756486326) (lf 8781397866791225835556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 990895282853224588) (lf 7379454321087469649950) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819325111) (lf 909817289648668705) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356811) (lf 945833992576466958) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 9076707902657212792870) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 9224471030620763357266) (lf 40133852274697)) (node (lf 1450157) (lf 9298239977124063477814) (lf 1450157) (lf 1450157)) (node (lf 7969930299079227113608) (lf 6051162634893771505672) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781959) (lf 747687700647411732) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 1482805) (lf 909801900177178632) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 9002893888271801679880) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 9224110709665224228886) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532435) (lf 9372062961325334003728) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416524441) (lf 90168610816020) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 9076536751577721241612) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979451) (lf 9002893903664964468772) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270361) (lf 9371900839435329765406) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 891803996489564198) (lf 1564833) (lf 1564833)) (node (lf 105181121517887267174711324) (lf 6567779558648170446862) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3211529) (lf 9002893911361545863218) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3293515) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702695) (lf 9372081006510169096264) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 7453124191697502322696) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549610152) (lf 1098969576328445972) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1187857) (lf 1144021519816441908) (lf 1187857) (lf 1187857)) (node (lf 846777897163571364) (lf 1157516373094875148) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1522266157846528083) (lf 9076743914961557405704) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576181) (lf 9076599807470062682134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 84628054252200188107194376) (lf 7896017195049270280216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1532083) (lf 141303619682324) (lf 1532083) (lf 1532083)) (node (lf 5973401685) (lf 9002812825677532119052) (lf 5973401685) (lf 5973401685)) (node (lf 1144052310303523002) (lf 9076743930354720194596) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 98967322140804) (lf 9371729710346070769708) (lf 98967322140804) (lf 98967322140804)) (node (lf 1728707) (lf 1157533967831318578) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 9076545759876487626766) (lf 8523604047) (lf 8523604047)) (node (lf 3293463) (lf 9076743938051301589042) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1946296333) (lf 3408225) (lf 1946296333) (lf 1946296333)) (node (lf 3288719401) (lf 9372081013107238862932) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 8781325793804024987656) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 1107993268392067092) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252850312) (lf 7895891089861657165840) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107957911) (lf 1107974028415385612) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995624981) (lf 9076437672385918910476) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537923154006) (lf 9002920917566147346454) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14698143891) (lf 7379481341585722294300) (lf 14698143891) (lf 14698143891)) (node (lf 16980091067) (lf 1071945232067444758) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 8781559983183671934988) (lf 16711884953) (lf 16711884953)) (node (lf 69826975227999) (lf 7305793449980110340134) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1035927981531652230) (lf 9371909855430677545006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 179226167279687) (lf 1071964474259128388) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 9224254820455253835790) (lf 1056861) (lf 1056861)) (node (lf 3309861) (lf 9076707919149887209540) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 10134560903) (lf 3359035) (lf 9224471024023693590598) (lf 10134560903)) (node (lf 12416524425) (lf 8855364996966898057270) (lf 12416524425) (lf 12416524425)) (node (lf 119310502125765) (lf 1157555960211685458) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 9224480000436622770190) (lf 1990851) (lf 1990851))) (node (node (lf 918828892453707908) (lf 3277175) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1378133375436881971) (lf 738678858701897736) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405532684431) (lf 7231925392399170682888) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194289) (lf 1108019656671526932) (lf 16175194289) (lf 16175194289))) (node (node (lf 1252030385236410391) (lf 7896026197850478526480) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 945844441963970574) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 7748308127873434304524) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125068344) (lf 7231925407792333471780) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10551960982613844549646) (lf 7822203200455068467230) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292335) (lf 1071946882073083940) (lf 12819292335) (lf 12819292335)) (node (lf 14698569931) (lf 1125977980355641358) (lf 14698569931) (lf 14698569931)) (node (lf 3219847) (lf 9076743931454231822374) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989885655154697) (lf 3260743) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12684992653) (lf 9372080996614564446262) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 7305541231908302716936) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175128777) (lf 909817289648668692) (lf 16175128777) (lf 16175128777))) (node (node (lf 96217938927759) (lf 3342715) (lf 96217938927759) (lf 96217938927759)) (node (lf 29140480991253) (lf 1098966828892192776) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448525) (lf 7748524298456525225992) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 7453232285785140805654) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6715326495144419672198) (lf 7895909108658213191704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1531963) (lf 97867339808788) (lf 1531963) (lf 1531963)) (node (lf 135804116164807) (lf 7305658327697637818380) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936701104186) (lf 7748524313849688014884) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319065) (lf 9372080983420424912926) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 945847192018108454) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 7748371179367729233934) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 7748524321546269409330) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261243017) (lf 3195219) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226791) (lf 9150548944137946316878) (lf 12819226791) (lf 12819226791)) (node (lf 14027432133) (lf 738665108095533064) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 891810587452260372) (lf 16980222125) (lf 16980222125))) (node (node (lf 44531361882121) (lf 963883583041880142) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675319574692) (lf 882782501436162060) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120410953392339) (lf 9224470989938833129480) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 7748515298953851863062) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119309428007049) (lf 9371765728147973521432) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124085) (lf 1157515274254319638) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 7453367388276404027404) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 9224443983734231646244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1324087980348211239) (lf 7379508373079091216430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5704851525) (lf 1157540564901183538) (lf 5704851525) (lf 5704851525)) (node (lf 14967070927) (lf 7453286324582622838798) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 9076897060438632464434) (lf 3473689) (lf 3473689)))) (node (node (node (lf 24740957921293) (lf 3539297) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 9372026971011221946454) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 6567779555349635563528) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 1071965570347876372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 7600770206279531741200) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 141296773791758) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672045589) (lf 747674506507747340) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672243) (lf 9002956946363166375958) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119857371906194) (lf 9371756723147742019612) (lf 119857371906194) (lf 119857371906194)) (node (lf 12684992669) (lf 1107974029086474262) (lf 12684992669) (lf 12684992669)) (node (lf 52232909905995) (lf 9002956940865608237068) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578693311) (lf 9002893904764476096550) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 31338833174537) (lf 9372080992216517935150) (lf 31338833174537) (lf 31338833174537)) (node (lf 113812943986823) (lf 945864784204152902) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 9002902898769591320590) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 9076743947946906239044) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p44980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184430586bb0d7e42ba3f9c36f0b6a1c7c3b188a7118a230a3cfc79b0f2e198433187950f3228f451c8a3f0f1a182c1e683c10f3e273419282830fe622d438f88a711521ea43d588c311221a642fa84bd0ec624841b7808d22bd22d63ca8799147a237430883cd078e15642ae85610ac628bc5138a1912be13840b4915b00aa00323f9c7970f2a1e6451e86bd147d1e8e839864e8f3f1e6c3cb8663045a1e5446e8799078e0f040fc87a30d521b8c37286210a1a0adc0e582d7020a0ad419f862f0c561fcc1e583c707820ee45c48ba9219a1e7c5d547f383921fcc3ce87f90c4e078c5da483590e620d23d1c7950f3228f457a879b03f21e5c3318a3f11ba0f1c4f48a03220a1adc0828621056a0cfc35e862f0c562f2461790cd18621e7e0f187fb0ffe1e7c3d188b5113e1d0c37e85790a3e13b24f4c7950f3228f450c85610f3628e425c87970cc2198c51f878d07960ee4360836906461c7c326862f0c52229c4548bc918521ea43d588c311221d8c34c85b5049e0a144c289e91242025413880bb22ad2bd63cd87970cc61e543cc8a3d147e23741e391670c8a188435b910514061b043cd87970cc60f2c1e390950486455c57a804b164e009c11051678d521914310405780ae00328b2c5b506de063a8b1d0e7114d45763cd87970cc5456e30883cd078e059400f8168a2af1e5446e860b079a0f1c1e0915d001a2d5c0cb898522ae2e94170915aa2bb1e548b0915d1309458630583cd0782065a8afc197130945763ca8611079a0f1c1e0810101f60b6c0b28b571406041c4af515b94060afc5f3915986ae0aba8abc7950c220f341e390710022289c0b4810912bd2c9e59387950c2a0f341e58ac101ee036449050cd8d6643328aac6b506b6040415a5153981e11d461650578d56415a8a8c35b02f9453e319840ca29b068c0bf514b8ff21ed645987b4a293020c0cb50cd8f2e1e542d0874e9007200c86683f6a28f0ba483b51458a8210328a1c02d08194506081800ca27f160c26d513d851e072c110440d87a61032899c4c72265445e3018795222d44ee0b7800ca22317ec8888502a2730f5c2a6513791521c7289ac1bd06ea0e5c1e7513387c610da898c83b07ed44be2b68516a25b0f4426085df2252446c30c843f0ada0fc2570cadd15c20f3a895c3e30b8211aa894c5b90b760fc259ccb39166a0f3a893c43f0949446e260911b0c31449631781f6a2470f441f750f58e2243d4387861f0d5e0034200854ca2430f441f8511f85da257288ec6a50e1d446e20f84a4a2330f4c1ff800ca22f1a3425547118e22186c38a51158f6221fa840c1e7061d1f4e84087d2a2270ebc1178827118a202a888c87710d32314434510f916e1f4a886c8c510352eb616483af103623144134ad3851e0de40e58ad195a62b441e74bab97562eb41e7510b837e43e430883cea2131ab431051078d4e1882882c1cb06f20b62881c3d121f5440631d8620a1ff0de414783ce82c306fc0b050fd96762cf41e750fb8c5e188285ad0b50fa543e60df8166a1ef0f4431050f58c3a18e431b803100191e9e3d381e0a1e742d43fd50f190a6218285cc52721720fda877c6330c4143b61ea8446a1d718c4310481f9192207a874c359045510161e98404a1cf23143f250e5875e224c44a882aa1c7218445cc89d117143861e884210809437e11d8096a1bb1ac431050db8ffe1f5644387d4a0f71abc83d50d98d6a0d643a850c9a1920fd286bc87310811e9e40184dd0f4e219a86ac01d019d434e83387f8a1a31e9c40150cf90060fe4866c7a7108541de83b81e4a0df0bac83790b0a1971e6c3cc864d0c9e103c0fc83f503c2432642088731001431e314864ca18b42dc1fc50c387ae1acc860c6290c4142fe314868aa17b149485dc3f92173137485bc83b216b22dc42f4853913a214a859c627174942c617582a4a15f145c51350ad8d6a1882855c79b0f2e422a854c3d5002e115c1f850a78f361e5c22b8660a14b414442e50958f361e5c84a47cb91661f2a50fc6730cde287a851c61b0f321e5c85184dd09b613bc371862b185e14943168c06a147186c3cc879710ca1e9440b82a505460bac15b86e50c5630ba850c2eb0a4a421a84fc6c10d7e4276151908509b5426e4398864a133088c3314863910e218a84bc79b0f321e5c3ca8a890d822a2a84ac23d0cc5424e3cd8797087e1982848c79b0f321e5451e8a350cda2882847c4210c9942360fc81e2a1171154330508987aa1882843c4dd054a42164328873102d420e12981e4a10322dc408507f985611d4605507d802e003283dc7990f2a0f1c1dc870d0e1e150c187507983c641de3fd879f10220a9283ac10b16ad41ce3cd87990c2a184431684370cad41c6308860b0032147214fc29f20df0794836d03d102141ae15088110f3e1fec0f1506985d22e02833c8b30fe541963cc8797078e0f0416b86e4a0c7090c33150618f361e5c3304815910e205282fc04501ed4176075801d01a1416e37a89fca0b31bcc53650578f321e5c16886e490af21cc42b505580520032829d04510a141464598832a09f1e643ca853f0e19413602a8168a09703f4824c0250019411e00e800ca08b22dc41d4a6594d219bc53250438e1a0c142a650418a8213b281fc3f7081e193281ec8b70ff540ee23a83f8a0731e6c3ca82630d19) (q (ReplayFast.packedGroup 6 0x9e4140827d13f6274c4ed81e91386055c54c87e1003e008c8bec7af166622bc8bdd1790dda1c72117c7950f3624d40008799151245cc4b383270ac601d43cb8a8b0c22182c1e583c722f600cc01b803514aa274c8bf82211386276c04d822f0d761afc4c28a72845f1e5c3ca879b15160db40e18799151245cc4b383270ac601d43c6871f114e1ea4405822e938700cc1e383cb0f2a1e6c01a89d322fe08840e1879915120c9c2b1879715161e348be913d141e1b044e182c8a2ff1e6c3ca8603079a0ee4013802b03d22bfc0d889fb015626ea8bec7970f2a1e6c54583c706de0da41b2898f141e293c89e816d004e07a44dd8aff015627ea8bdc1b702ae03a43ee88ab0f8545e63cd87950c22180c1e383b90aa60c5c8bbca7f02360eb2200c79b0f2a18541e683cb0806008c2008a6b01ee295449a8037015a2a5a8bac7950f3618541e583cd01ee24d43088603096612ec5358a5520c2129422b8436a2e7456c8b780fb22e21e6c3ca88f1001945c630883cd078e003c0b4516f879a0f1c3088164a2db149c53f516b84f61a628b4cac108262fe20c8c36f0321223e360888e93572f9c5e483c707722df418789aaa2cf1eb43e2412d8c22180c1e683c7077204b487c801d036121be3d8886ea2bf1fa40cf515791921fa2882c6290d1942be0ab88490321425e37e90759022226e45b889aa0d31364618d08505412ed63cc87950c6e1c3a5d5c7990f2a0f1c1dc830f06221a9431b85490e192c9e3ff8af5902a0a82540c0f9126929d63cc87970f2a2a343798a8294e327fc3388a6e94330f2c1e383c107720084015910a94232fac8348bcc941b1e6c3cc865693fb1e6c3cc86150c220f2c1e38221086e18bc32649e1878e0ee407d831293af1b0483a49c38e3e206c46288a6937b10c41f649b98f361e6431789b7842a193a4d5c2e90759268e3cc87970c22182c37286eb0d5214524cec78d1337229c38f49718c2a0f341e5805d01f124de3cd87990c5e082c327490385d60eb2424c7e5118a1f6a3adc6bb05c11b663cd87990c9e017c326431d8f361e645d2821b0cad02fe08a83ad022e161418e879b0f321e5c3ca878d0c160f341e080bf0d761b644df89bb137a1fcc38f89711152065c3d588910d3209fc142899d0112240a36cc0bf0d7604541d681170b0a046c18e8603079a0ee40d8875b126e1b6442488eb82020d5c15a4849822a23ac1d687990f2a184430183c707820b5c424899b0e1e1c4431b86390a9a040c006801d15520ba4552499b91d6266c081800d003a009c5548aa505d62b0a4cdc7990f2a1e34308860b0c0614542a783d91502262e38f841b115a25fe44a884a926f103c3cd87990f2e2864372475b881e289a05fc115075a045c2c2811b0c060f341dc80bf126e1d6c0d84937881e1e6c3cc87970f2a0f1c1e089bf137a26dc35f810b158226ac32b821b05c11d6e1d68115022e046c2c280bf0f2a0f1c1e0875b020205ac16d89371316041c5064937821604244bf475b822a0eb408d88eb0f321e541e383c10eb60b8416d8849001a00740138aa505e22b0c358890d8c561c3a475c7950c22180c1e983d70a9a23aa424c1d122b91d6e1d68115022e046c2c280bf121a0c743cc87950eb629d40858a108eb7103c08a83ad0f2a1e343088603126e1d6c34c88910f562124454841b08321c7428083f30dda154c53849378f361e64326861b0c560ac461782ed17cd24363cd87990f2e1e5430583cd078e0f044788a8b151229cc35f810b02122b04507898f003a0b840cb816b1213005400645858f361e5430183cd077212e425d84af137624d453580c1036102fe308860b0a3a0f4428b831d0f361e5430a8603079a0f2c1dc8585017e06c44dc89bb09c20a0c142899b120603dc07a800f0ebb010c00640bf8c22182c28e83d10a2e1e6c3ca8615079a0f2c05f89b91376138413d82851346240c05d800d20fa004c07c40bf8c22182c28e83d90f361e643ca841b10961eb4456875d151209ec14289fd017e24da3aec6110c16145c30181030a3a0f443cd87950f1a0f1c1e0871f0e3a1bb43ad8a7f212e154c507802905c241c4006475b8f2e1e5413d827f05060a143ad86c1127202fc4ff475b8f2a0f1c1e0875b017e245c48689cd12111d6e3ca83c7078227844eb89cd138516161ec8603079a0ee43ad858503611d6e3cd87950f1a26ec20d8699109222ac44845858146134c1ec831d036e1e6c3cc87970f2a1e3420d88451092212c3d987ab0f5a21ac3e18891115a039c34c893515162a2453f8af501821c7c26f875b0eba29ac54285cf0b092bd6051831d036e1e6c3ca878d0f8620a407383af126a0e3405f89fa947b1e6c3cc81cb0cad28e630883cd078e05948ad80fd0019289e3cd87990f2e1b8c50cc61b0c9927a63cc8797078e0f0437586e307e21aac00c82d6939b072c170498587c61472490c71f0d76147246ec611079a0f1c0b4479f850a12f407443ad8f2a1e6451e879b0f2e184430586610f3e0eb42ae8561144e28641f18514916b0a1425e8698911f0da43b143ad8f3e1e6c3cb86610cc61e5430583cd078222d41d68985012a065a1d6c7950f3228f43cd8a390f2e28fc3c68611079a0f1c2da836f0ec61fcc46183ad064a0c9c3d489cd12be223c0b4869900be12e450c48b58f2a1e6451e8797147e) (ReplayFast.packedGroup 6 0x9440078799151245cc4b383270ac606dc3c68615079a0f2c0d180f7126a20140a98b4115fe2a643ee82e701ba1eac41483ae900b1e6c3ca80b911e204dc00683c1078e005416b8a0f22e6259c3cb8107131e023c04886688f43268c5be8ac1029a2d5a09bc7950f321e6c54486110c061e843798a7f026e040c2a747a18f2a1e6c8b989670c22180c07d81031702153c3d0425197d61e6c3ca83c70782005416b8ba916b60afc50740e181721e6c3ca88f104a203843e2c0fb00191e963d4899a81c3094405c87950f3645cc4b388f1078e0f04070800d100a1f143d2880b82020b6a3d2c79b0f321e5c3ca86110c060f1c1dc90570f4a0c3c37183ad023629fc270854d176a153a3e2c79b0f321e5c3ca8a0f0f8a1e5c3ca879b15161e6454486c1101520163ca879b017223c4128800d0f2e2a2c3cc8a8906da283c3608805101704044d54805a2e603843ca879b12ce02e44788251001a0db43cc87970f8b1b943d2c79b0f2a184430183c707721a9435483170a9e45da3d0c11b14fd0db61e383c102020b5a155c3c707820b82128c79b0f32185430883cb078e005400780170442283421b82318c5a193a117c51d05c2038e53989d7141d038605c87950f3645cc4b388f10f322a241e583b901c6038415582710c660db41178015047608c4006880b118a09421b6c0e107960ee4155827101c61e6c319879908561932118c0750f361e543cb8a8b038608ec4ed836d04610aae05c80e322e60aac00780eb0856018a155d095045d094645383270ac61e341e383c10e3e18840ec86bb05560b6a070c0e316c61e543cc879b151245cc4b38327036e01d43cb8a8b0f1a27ec3d08b7904a609441278b0301c208bc0e1823b13b60db488947a18f361e54319868c81c702e43ca87990f362a248b98967064e158c0db8797151623c43c686110c160f1c1e080e30066003c0aa800d0fc21ebc457871f0d761afc3608a73141e145c1c6c10505b5038e3ca879b0c060ee41e680e3036226ec5818b6d16c618541e580f7071a24d41268271015a18a486540e396c62db43e2824d01c608bc00a823b04d207545bc81f903c21ff43d088830ced038e05180b90f2a1e643cd8a8922e6259c1938563036e01d4019800f01d6055449a806100c61f740fc840f0f5607843e1880101c61e94259884107e91f163ca879b13f60e34070c0a30f2a1e643cd8a8922e6259c1938563036e01d401980eb02aa24d43ee82790f561f0c070438d845e08ec113422f953a2d8c3cd879507960f1c1108b5f03f6274a05cc7950f3623c411780430052009405d80bd14d61a4405c8b6d16f211d45b88227011a110a05cc7950f3608bc8b98967008602e44dd80bd14d6176405d89fb072200a4013802501461e6454483270ac606dc3c691790dda1f1438e40438f321e6c30a83cd079603dc02280430cad08be3ca879b0f320f2c1dc8935100a08bc019801d003e008c010804b14aa12ec1c689fb218e09c21c6c7950f36180c1dc83cd036226ec3cc8a8922e6259c1938563036e01d43c68279015603a458187c322f21eac376913684fb1e6c3ca8615222e1a42117c7950f3624d48b98967080208bc52a803704fa0e343d6c79b0f32431a1c6ca9715621e6c3ca86150c0612ac55e847f14d509f63cd8799004a009c54e91790c561932117c8050f2a1e6c49a8799151245cc4b383270ac606dc3cb8a8b0f1a0f1c8bd80a3004a009c1178a6b09660e344fd80c5137617643d683ab04fa276c89e8a0f0d821c7c3e2c8a50f66457a3d6c7950f321e6c544917312ce0c9c2b181b700ea1e341e383b901ca1f0c3d687ab071e1f121c6c7950f321e6c544917312ce0c9c2b181b700ea1e341e383b904f203943e187ad0f560e343e2c8a9075a1c743768316845f45ec01380a3100a1e543cd917312ce24d4200822f0f322a241938563036e01d43cb8a8b0f1a184406380c9137627ec1c882790f5a039407085f3029a41840d091330fd229cc3d986bf114a1c7a3d6c7950f321e6c54483270ac606dc3cb8a8b0f1a0f1c3e187c50f561eb4454882b0e3e0ebc360836d141e44f44ed517b8f2a1e6c8b98967126a201420086110c2a10dc32280010c060f2c1e3917b094a445c22b81e9013608ec110517b900a1e543cd893514d645d44fd8691015e2c8c58c8475214e2c728bac79b0f2a0f2c1dc81e90d1609c2200c00700021e6c3ca87990c060f341dc802d005206c44dd862d0802193453f9119023229ac0568b02900b1e543cd8935000e00048b98967036e01d44e98035050245ec50688050f561f0c07480e10966028c535911922e9201614080350f2a1e643cd8a89064e158c0db878d0fba20144548155022a45f4100871d03b61bb48bc517d800e00043cd87950c060f341dc9119005229ac54b81b1015a26ea8bdc7950f3624d44e9828122e6259c01a879915120c9c2b181b700ea1e3400e801f004600848be80e90f861eac3ee88a922f605528bec7950f361e6430a8603096629ac25589c38c52193a117c7950f3624d400380010f322a248b98967064e158c0db878d138608bc25984bb20c229ac52a911922fe274c01a815715321f8400f802122f945fe000879b0f2a001c88c86150c22180c0259175086e191406484570d1a128a4e1c7950f321e6c544917312ce0c9c2b181b70f1a))) (q (ReplayFast.packedGroup 6 0x259a098c4df0a29038e3cd879500260f941f48a5514e6038c09841378f361e5c33440e18e12188206dc7970f2a1e6c545836f0b6a1e64544878d078e0f0406d87a91186038444787630eb6283a070d0610f361e543cb8a8b0f322a241b780db0f52230c2da878d0ec61afc53986bb01c21844305898481c3038410d8a0c824f1e6c3ca80d700fe276c00881cb00ca456c03540e181b61ea43f287970f2a1e6c54585b5036a02e43cc8a890c2a0f341e580f9126a04dc35d86c1141e049c0c8807f13b6072c50687950f36036c3d4812f01c229ca093c79b0f2a04bc53986110c16049c06e851c826f1e6c3ca80db0f52230c3cb8a8b06de16d43c68762824f1e543cd83cd078e18440b48967020e283c30a83cb017203e449a8a55141a049c0e5807f13b504c63ca879b0c2a0f2c1e680b901f224d430883c702d22a6401b8966825f1e543cd88c30f2e2a2c1b785b50f322a243c686bf0ec5038e3cd87950c220f341e3810901c5049e3ca879b0c2a0f2c1e680b901f224d430883c7152600dc071c16912cd038606e89370f2a1e6c30a83cb079a02e407c893501b61ea44618797151616d43cc8a890f1a184421b862d0c9e038403f89db0396223c50740e18c22182c1e683c7159e00b40b485150a3a03fc2a090571756051206dc7950f3606d405c879915121e3430a86110c160f341e587db114e036c4b38563064e05540a98033021203e45398935006e295449080dd87c6418206dc611079a0f1c0b280b90f2a1e643cd8615079a0f2c06d893501f2016402d865681b71e543cc879b1512037453f80db064a03844e940db8f2a1e6c06d8a0f01ba29fc3ca879b0f1a229c3cc8a890ab218441e683c7078205a4071801105c21aec38f40e3a2b60f1c3ca87990f362a242ac88f10f1a0f040068a3901c60b6c35d871a81c30f341e3861102d2456c3ca87990f362a242ac88770f2e2a2c2da81b511e21e3402f805314aa12ec2fd85d51376049c00640dd8f2a1e6c413879715160dbc0da879915121e34097812b026604c44dd83ad063e0e3c1d787950f361e6430883cd078e05a406e80e1126a016432b40e18f361e54478828113a6014c00640dd8f361e5402d805f126a0a044e940db904e1fac3ed87970f2a1e6c545836f036a02e43cc8a890f1a18541e683cb064603844b381370be215642b08a7f14aa45bc097813313760eb41c783af0342028c07a893501ba1e6c3ca8611078e0eac14080db13a6068402f89bb025e43e206ec7950f361e6454481370ac229542ac8a7f0be21f6c07089670646209c3f5879715160dbc0da80b90f1a2b3c097813313760eb41c783af03420a0406e89d300be2a4a09bc7950f361e6454483230f2e2a2c360899c826b1e3438f40e38f2a1e643cd8a89025604a453f86f30759038619181b50ac6041c0a940b98f2e1e543cd8a8b0f322a2403a917312ce06dc2b1832704a2283c07082e701c204dc3ca879b026a26ec05c917312ce06dc478913b01c6003452788c102e20e243d98a850fd2174c0ce40e38f2e1e543cd8a8b0f322a241288a0f0d820da409b80b911e21e3489d800d149e05c454285ad0e721d7a070c7970f2a1e6c3cc8251026e04d44dd80b922e6259c47883c70772045408c811714fe0eb407083130e12003408186e501c503863cd879522e6259c09a89bb023229fc08a813701c202e447886110c060db4179854e86db1e643ca863906061ac4387425181c20f1c1e0893705c2038449b82510f321e5c35586e30f420db43ca879b017223c483e47a1826e02e43ca879b11e2184430583658a2a0bce082800c84eb06dc857425181c20f1c1e0893705ad08be3cc8795223905b63cc87970a1a1aa437141378f2a1e6c8b98967078e0f0400a8017026e268c16b87950f321e6c544917312ce005400b81370d760c9c2b1878d04a21c7c45487ab105222943d9881d134604d44dd80e103b60a6c13a83ad022e0e3c17941378f2e1e543cd8a8b0f322a24308860b078e0f04117413581721e543cd88f1026a04040068017002a45cc4b3879715161e6454486110c160f1c1e0822f026e04d435586bb0f2a1e643cd8a8922e6259c19385630f1a000c128871f114e22a43d487ab0fca20a413a82b50f2a1e6c8b98967036e01d43cb8a8b02da45944c7427581c21e543cc879b151245cc4b38327036e1e5c545878d054e079c52789fb06ca0e1c1d7827904ea24d404289da84a3005c007879b0f321e8a09bc1350d561e643cb86e4826b02e43cd87950f2e2a2c478879915120f1c1e083b9026e09441898135001a005400b82d7141e1b044d18ba516ae0afc5f3425181c202e43ca879b22e6259c47886150c220f1c1e0863904a2003483e8015001e0b5c3d086af209e10dc4fe8a0c900b45a460347a18f321e5c308860b01c6145437542518f2a1e6c3768799151245cc4b383270ac606dc03a879715161e340b58103131e038c2da836f0d76063c8b1871a826f03843ca879b22e6259c3cc81370c721c3c35286af01c71e5c3ca879b15161e6454486110c160f1c1e082db0a2e038a09bc3ad01721e543cc879b151245cc4b38797151623c41e383c1026e003400a800f002e0b5c50786c104a21e82173c98f0b6a041c0c8884902a5094608a87970f2a1e6c54583c1017223c409b800d078e005416b8a0f06d2) (q (ReplayFast.packedGroup 6 0x44f48ae471b8aa60aa22f9c325064e275402f89688be312e42b0898a8bab0c4c2c245cd820200322dac6a920c90b9e3cc87970f2a1844301854d05ce28fc2d6c711055116161548a3e8ab31a94296c62b0c4112ee2a0814088031e643cb83c70782100400683e900320b5c37544018f321e5c35581010dc60fa400643ab87a6004c21183ec818303048ae42a98f2e1e5453a82a915050da65f5908718490c7e352862084631e6c3cc8230818308f406042a982362e02060c3c10c160f340cb83d30f321e5c3088603078e4184060863b0c421aa435286ab05ae1bac15489a281830f4c1e583c707720304355810106ae18840be82b5045618dc3198317034609c2060c3d30f321e5c3088603078e0f045d582d701821bac37289a30c361aa4154c3e307d2102c006825181f6153a096c6ab025906761e981918d4e04b20c6c7970f2a1a9c3a841358d5204be1e9812d8c5a1882093c62715a1038e1e98493088d03861e980ff0d52410206fc7b10fe1036e19290e50d3103063528bb4817f0f4c21083ee81731e6c3ca860b079a0f0405c80bf032e263a05fd0610f2a1e643cd8a8907960ee41e083c701b6045405f910b12ce18541e680b901f224d406087971516037c07086bf0d8229cc507912b14aa283401b8a9300fe27344ed40e18f2a1e643cd8a8907960ee41e083c701b6045405f910b12ce0c9c2b1879715161e343f940df8c2a02e4060860b08d61e543cc879b15120f2c1dc83c1078e036c08a80bf2216259c1938563079a03e449a879715160dbc2da81b50f1a184430186bb02da1d8c46187a910ee229c38d86ed0a9e29fc294852d15de2aec06f85fa817f1e5c3ca879b15161e64544878d033a259c2b18327017e1aec3f940bfa0c21e5c3ca879b151616d41b7803301c629cc0ce89670f322a242b1832701c218443058517020e283c1e383c105b6041428e801305c206d405f818f017223c430a83cd07960f8c0938935208e03d205fc7950f3600cc0718a73033a259c3cb8a8b0b6a0dbc3cc8a890ac60c9c0708107141e036c08a878d0c22182c1e383c10fca1f9c3d487af108e231c09686bb0a2e147416d83d920c20f8c52a80bf0ec20a9c5278739150a137c53f81190b0a106a096c7e50f52229c3ca879b033a259c3cc8a890ac60c9c09a40e1836a0382071c7950f321e6c54487971516036c08a836f0b6a18441e683c70259030606d81150f2e1e543cd8a8b06de16d43cc8a890c220f341e380e300660304539812d832215740da8327021203860ab884903190306071879b0f2a0304542859f01b6184430580e10a2a04543cd879511e2184430183cd078e0ee4009800d003a008c0d8854d137629fc08c819081c304543cd879511e218441e683c7077204040bb8165137603844b340e38f361e540608a8501b6045447883cb078e0f041dc910b12ce038c08081771376038608b8119075a29fc18982e701c1038e3cd8795025a29cc3cc80e30c3619343cd8795025a29cc30a83cb079a02e407c893501822a142cf88f1081e04bc5498abb063e020426d800d10ba0f9c3ce8aad10660f82097c79b0f2a04b453980e30f322a241e583b907820f1c06d81152216259c193856301822a142cf85a30f2e2a2c1b785b5036a1e343088603029a06343f287a9114e1c7c38e86bb0d821bb450786b90a9e0aa48bb412d8f2a1e643cd8a8907960ee41e083c701b604548858967064e158c3cb8a8b0f1a1afc3d2812e81c71e543cd83cb07720f041e380db022a442c4b38615079a02e407c893501822a142cf88f10c22180c071800d04a20c7c01a89d3080219142a6812d14fe04644dd431f8f2a1e6c30a83cb079a02e407c893501b60454308917d058f44cc83042518f2a1e6c1e583b907820f1c08a910b12ce18541e680b901f224d4308860314aa00dc2008abb0a9a45b455840e38f2a1e6c1e583b907820f1c06d81152216259c30a83cd017203e449a80c1150a167c0d08a55141a00dc549807f13b641840e680e31542189c55641a18c22182c1f385148183036c08a87970f2a1e6c545836f030e23c43cc8a890f1a184430183cd07960f1c1e083b90af206842f885f30b9e174c2e68a6b137629fc0d880a30182032c0638493126a27ec2a6855304f2040c35786ed03060034275825105360c7c8858967064e18ac38e870f114e0a9c3d48a0f10361b0408382c6863f036c08a81b50f2a1e643cd8a890f1a184430583cd078e00cc00980e702ca14743e189670d761eac19388a90e3509463cd87950342173453f80db022a184430185cf14d60ee41e685d3137606c4249854d0196154c35788f10af2040c275860b044e111411e845520ca14720d0c579030e1e5c3ca879b1516068452781830e72040412841a186ae0682096c603022a0ee41e681b10f361e643ca8611025a00a401389670a9a1c348bc41a1863e036c08a80b90f361e5430883cd078e059456581a112cd0c7e06d81150f361e5430883cd078e0f040b28967020e283c84a82d685cf0f1c1dc830f0c720c4a128c4390f2e1e543cd8a8b06de16d43cc8a890f1a0f1c1e0858710d61ecc460875f0d761b0416d8a0e83431e543cc879b15120c9c2b1879715160dbc2da81b501721e3430a83cd079606343f287a90fb621dc0ab85fb0066037c540419d81b604548b7419182ca) (ReplayFast.packedGroup 6 0x21f445687df109a1c740aa84190dda14bc13f40818f2e1e540248a57079a1854308860307960f1c1dc80f712720204017802d02ce06c44b489bf006e2a5c05587ad04e227fa040c7950f2e18541e583cd01ee24e4024879b0f32180c1dc86570f5a12ac02581e904e1012e3cb879514de02e44ff8671015d01263cd87970f2a185430181a11272020423683ff094a0b9c024862906c2445a024c08105ce19ac1ff80b90f2a1e5c0d08939097a0a140dc8799151a1e341e686110c060ee4019801f009601240d889d512d226fc19285630d2e224c44a88ad0fbe1c740aa86ed05510d8612681a10f361e6430a861107960f1c21b864f03d208841b0836306ca432c55280d915ad0d9655880d915c90d8e000823b08ae026a1b0cb1921962c2a040c7950f2e068449c879b07960ee4537808106c200ac05790bf04e102be3cb879514de1e6c4ff8691015e2c8a1b0c7970f2a29bc1b08081034224e43cd83cd0c22180c1e383b902ce06c44b489bf015a2a5c59180350d222754322917486c3020405c84b10f2a1e5c0d08939050a06e43c683cd0c060ee4019801f036226fc056869701ce07b644b887d0f8d06861e686150796417a040c00700021e5c3ca80b90f32184430183cb077219ac33889ff04e228640f6802b004200bc4b48a3f21ea1c6a02ac7970f2a1e6454680b90f1a1aec02a915b12d206dc19385630e3e22a445587c31122020403a81a1008624e414284bd0d2e03a43358037006a295c4ea864505ce29bc8ba836085cf185430183ff0955068604080750f2e1e543cc8a8d0d7601548ad8969064e1e342b1871f115222ac44887c3036e02e4051816d127202ec05e89ff14de09ec25886710d2d05b614284bd01c902063cb87950f322a3435d805522b625a4193878d0ac61c7c45488ab0f8606dc05c83cd0c22182c1e383c1032e26440608939050a12f40b681a1014600a401380e501ce01fc0408037006a277452c8a5713aa44f489986ea834302e43ca879700aa030449c82850f1a1e6454686bb22b625a419385630e3e22a44558891097a1a5c33586150c060f2c1dc81a105ce00b401584ab04e229c21b0c67113fd0b9e17380d915fe053458142e79596053456741a18f2a1e5c02a80c1127205b405c84bd0782182c1e6819713221e6454686bb22b625a4193878d0ac61c7c457887d0fc222a44558879036e180c1dc8a9715262a640aa818b022a17ec0d8819b137d05b605c82850f1a1e5c3ca8799151a1aec02a915b12d20c9c2b1871f115222ac44884bd0d2e19ac3e181b7079a185430183cb077200cc0118021003e007407381b1095609c44df8a6f016e27fa060c3cd0c2a0f2c07c801d01e9015635d87970f2a1e64546879b0f1a0f34308860b0c060f1c1e083b9018200cc4dc816d08560b9c0cb8991036a01544b483270ac61c7c45488af115621f444887e102aa04540d089710c9e18ac2a983170b09068605c87970f2a1e3445a893880ab1e5c3ca860b079a03040b6843100aa1e644798611078e0682173c0c102da10c402a87970f2a1e6447983cd0c22182c1e382e712d206860b286d90c36068437142e780ea030401986bb0f2e1e543cc8a8d01721e340db83270ac61c7c45488ab0f860b9c3cf893885cf1e5c3ca8799151a158c19380c1006606dc35d878d0e3e22bc43e87e102aa04540b6842b0f360f343088603077203ac02e81b10c9e26fc31582a9823209fe2a98a8282db0f041e380c10f361e6432b821b0f2e193430d86e505ae01543ca88f302da28e44b4416d87820f1c060879b0f32195c10d87970c9a186c37282d7144e1e5452b805500661aec54688f301721e34308860b064e17c41ec836480ab030435d87970f2a1e6454680b90f361e3402a8a570cae1584029804f12d224e4193816c80ab1e5c3ca86bb0f322a3405c878d00aa01444b48939064e158c0b6c71f115222ac06ec891116903063cb8799079a1854308860b07960f1c1e081690eb605b406e89a3086e0304118827f0006005416b82210d560c0437181450a82145213fc7950f2e23cc3e241a18a2a03fc00640dd8eb603743cb879511e61d6c13f816d07e203ec200416d8eb61e5c3ca88f30c2a18440b681a1086e09fe1f283e713d106860b6875b0f2e1e543cc8a8d0d760f341e3861102d225a4193878d0ac61c7c45488ab105221e40db80b907960f040608421046200544d182d704421aac1b686e3034209fc1548a3f054e079c52889ff04f60e1c1d7836306c2264404789dc84ff02e43cb87950f1a0fec26f8a6f150e12c42e785fb0b5e16ac4c8809114b105b63ad87970f2a1e6454686bb079a0f1c308816912d20c9c3c685630e3e22a4455889111e6182c0b6842104620b9c1fd8a6f04fe1aac371851509c2003213fc0b90962268c3cb87950f1a0f1c1e082d70396277413f869885cf05b4316875b08421e543cb83cd078e18440b4896911e61e64305875f0d560d94371416d8eb61e5c3ca8799151a1aec1e683c70c2205a44b483270f1a158c38f88a91156224405c879b0c2a180c1dc843702da153417386ab0dc60f8c52c84b70ec20aa451f83170c5e193c0f3916b13fd1d863cc87950c561c32173c6110c0615343cc879505ce1d7e2ea86a50e1917563cb8795078e0ee42ea475b8f2e1e641e3879b0cae193430d862f0dca)))) (q (q (ReplayFast.packedGroup 6 0xb0c5b3814d155106863ca8797079a0f1c02380250c2200740b38969004e012c3cd87990772068417183170c561ac4327864d0ec207e4207851f03d208040e58b63029a2a92100cb6d029a2ac20f4cb3d1696072e40181e283431e543cb83cd078e011c0128611003a059c4b4804b0f3228fc2d687990f2a1844301854d0aa61adc48641558f2a1e5c1e683c7008e0094308801d02ce25a4013804b0f322a3430183b9061e28fc0aa811b150615342a9862b20f505562b18327036e1e340a98b6716c61f84175887d115e1c7202dc05b00aa1e5c3ca8799151a0f3430883c7078205545ab843102d225a40d08a770d8e202c509405b800e0554218805a83430154308860b0a2e138c08284e101fe1d842ea415580aa1e5c3ca88f30f361e641e686110c160f1c1f7864d0a2e18ac08284e101fe17540b28968826f0984115407f94ee04244c840498c5a423a023c047009201fc215842101d301543cb8795079a184430583c707820b840b4819b0a3a284c4b48b57021629da025c421009501fe024804b8f361e64025404780921e5c3ca87990f360f3430a83cb008e24e407b842b009718b432640478092012c215804b0022035c023821b00c9012e024804700aa1e5c3ca8799151a23cc308860b078e0f040258075002a016452b807f16ae108428e8b4714ee13e43638b5114260bcc16d407f8f2e1e5403a805914ae011c02d40598f2a1e5c1e683c70c2205a44b480550f322a3405c803701d22b040408a9880971e543cb83cd078e18440b489690386012402a860b0782065c0d089910212041c53b8a130a3a012c03f89dd039608c2025c3d90f2e1e543cc8a8d01720f1c1dc8a9301d200d452b89d507c62b4c09b40498f2e1e541e686150c22182c1e583c70782012407b893900b205a40cb896913220684084804b14ee0b1c3ca87970c2a0f2c1e6804901ee24e43cd8799126e05520d0cacb1532036457f40598092011c3cb879511e60f3430183b900b226fc0d881e90f89028622b809880b31e5c3ca80a1132201d430a83cb079a012407b89390f322a3405c86110c060f1c0b4896903d208041ec80e914ae068401a89d500b22bfc0568a6f214e12920d0c0490f2a1e5c30a83cb079a03dc49c80a11322080430880b90f322a3403a83c702d225a41ec80e914ae07a43cd8a9715622a6405580ad034201644ff8a6f157a1a1c32740e98ac612f414281b9006e03a420d87c91062213a100c7950f2e0f341e3861102d225a402a86150c1610dc28e8a5714ee00dc0848a9883d301543cb87950c2a184400b8015086e066c4028a568143011c3cb879511e602840068091011e0aa44ee40a18f2e1e540508a570c2a0f2c1e6804901ee24e4023800300aa1e5c3ca88f3079a18443058603078e05a44b487c5020605c401b85170a9a2a1c55d8a7709aa2a0a050c0470092184430a8437002e016c3ca879707960f3407b893911e6180c1e383b902d22a6457f8b4b12d200d40d087c513aa2d4c0d88b33001a191413e89bf022e04048408a3e80b701543cb879511e60f34308860b078e0f040b48969001a040c080912f05b629dc0858a1280b301543cb8795078e0f044c88109020e29dc50983e305c2072c050404b80aa1e5c3ca83cd0c160f1c1e0819705c226440838a1280931e5c3ca8799151a01642f9805903d210c413f87950f2e012449c803300b622644188809112622544568799151a1e3402589d500be086c4b4856303361c7a02dc0b90f1a1a62025c1f90f361e6410081db1386012a024c059086207a401980550f2e1e543cc8a8d079a18541e580f500ba016c03a89d512d20c940db856300920a0c53b82a913ba02244c8810904ea055c1b387e1142621f415588070386080a154c7970f3608b4334428380aa1844305851c80931e5c3ca8799151a158c03a80550c22182c046808b13ba26441b5804904eb04242d9827484ff00cc02a87970f2a1e6454680b9079a1854308860b079617e42fa84bd096e24e452c80f500ba016c046808b00ea27544b489dd13220c941b58275021201220f4c0b90f2e1e54141828513aa017449c41a18f2e1e5430a86030cd611fc2558a6e810301543cb87950c22182c1ec8501009101663ca8797010225a43cc879b0cae085402c893902ab431c025c6150c060f2c1dc804a8103020408a87970f2a1e645468a570ac202e425c80330f361e340db832702aa1f843f1887d106222bc427871f08360f6432b821b033701543cb87950f322a34308860b078e0f04170851d015f284c3638a7681031e543cb916f12d2295c019879b0f32195c10d80810f2e1e543cc8a8d064e015405c878d0c22182c1e383c105c2284c05785f116ae0f64085804881031e543cb916f12d2180c1dc83cd036226fc52b803300aa0c745af8081160d02be3cb87950c060ee41e681b1137e0b145998aff0103066c0d987970f2a1e645468561017212e402a878d0c22182c301832702322a0c2a986ed0e3a22a445688af1156225443e887910961f842fd841b02ae13fc1ec80498a3a29da023c7970f2a180c1dc83cd0102007c0d889bf03660084011803301721e640248a5709721e6c3c686150796010c32b8939008e0a144b480af0d2e19ac025c4ab04e2012a057c7970f2a1e6454683270ac202e425c878d0c22180c4498897112a) (q (ReplayFast.packedGroup 6 0x30ac60c8c2508ea160c348471b8ee21d0a379c2690b591a6630e800d07960f1c83e800f002a0884839469194ca27b2192c7970f2a0c94524467180a617e61e583b90c52175613885ad86ae08aa029c62b00a5112e8b883cd0c2a0f2c22544d5a2e24582029c5f90f361e5c3088603078e0ee418886290962014c2a580c10cd20ffc2d683ad145a28a426a87710cda19bc1938bce89ab0ee41e38311075a12c430886030a9603046198bcd17d6309426a85d48cd3009427044d5875a1e6c3cc8797049a19bc1158a37146a0cfc1b6c73509a903061dc83c706221e5c6168bc518562f8c60f82eb0a4a0eb451687370e6a421a029c4b107720f1c18886150c22180c060824d0206014c2a983ff0ac60eb425185af0c8a1dc41b68c1c8c8b0ee41e3831107fe0eb43cb8c2d178a2f8c1b78a2d0bab1cdc83b45af87720f1c18883ff075a1e5c6198c2b179a2fac60c84750c8a1cdc51140538c3a0f3430883c7004a068c006813f0b5e014c0b445af8f361e641e68611078e413432b44b187720f1c1888c03181e302c5dc84e317ad0fc641e83938ee2036e44e88830cf503061dc83c70622187430d86150c22180c1e582270456040c1f8855307fe158c27684a302f205cc06980d50182007411d822101b60e4c1b78c028727185430184a3075a1e6c8488a1f0dde16ba1b7cc2b0a5e2de206dc3ad0f361e643cb878d145a286c4f28a2b145226b44c189cb09620e4c13d81b306de036a2d9c5ad0baa302a2d6c5b30b5917e631585f88c8b1e6c322436b8f361e541b589ea8c8b41dc50f83ac8bf32cbc31484fe8beb093483b45f394361bc452f45f18f361e6453e86f114511756600852916d916ce292852f16e916be4f1907f18310ffe1ff8b6314220bb45d845ad984a149c5c045ab8e86438c26e45858dc60b822b1c61d0c36167c27643f1834600941f8807e89ff0ee41e3831116462c2c5958b1109c71dc448144e181f6068c0a444d5a13e428a25cc0fb0346061225bc52709b9112e02680f8883322dc898440190e6219426e43ff94220bac1788b6687e3187400683db879a18441e3813f009a05a21c6cc1917fa1e54308860306c62dc42a9852f13ed0e1e3b8867a86db454c5f78c0f0c22180c2a98b850a5e0bb450d419b8f321e540cd436b94c619bc52e419b83360dac37886ef13c90dae3ca879903360eb437989f686c700940d180d486c322dc4404327a19e0792192ca790e6e29ea18ec61d0c360f3430583c707820ee415a8317004a068c00680cf229205f2179c51f07f10b9e3cb83ad142a1cd450b40478e761ce402342c78c360f1c1dc8101056a06140d1831685570a0c534873714cd0aa630e801707d90a0e3cb87951486291c39a8a4484ff0b8c0f2427d8ce619c405c4231817219c44fc406b8f321e5402386bd14d901a6035800100d1080e1bf80e683d30a4407a41a18bc21e2a0cdc9e720b627d20cbc4d1052e03da0b5c4bf224d059e26385bb0c3103a63c9869681cf06f40cb40bb817644ea06ec6ad0a5902be00989bc80ab04cc19680548117159c2f284c10c3102061ed84b5089501fe01280cc80b721bc3f8405985820b1472f40558ad60592023c3c1078e182c30883cd0f2a1e5c479805500b6020403f89690a3a01640238a77032e26440868a1305c20b6c0088a3880ff01fc023c0470102007402d80550f2e1e5447981a116ae0034008819a80ff016c02a87970f2a0f34308860b0782147402c807e8103016c02a87970f2a1e6454683cd0c2a184430583cb0782016407c89390372020408a88dd12d20c9c2b1808b11561f740a9851d00ff065c03f40818f2a1e5c30a83cb079a016407c89390372016c3cc8a8d0f1a18441e3816712d20c9c2b1808b115622a43ee871f015e295c01b8aad0102055a057c6110c2a016c3cc879b086e18b432787950f2e18541e6805900b60f1c308816712d210dc02380290f322a343c68563064e022c45588a90e3e23cc06e80af04050376014861507960f3407c860b078e088413080d1092611ac83040af80aa1e5c3ca8799151a073c83880ae81171e543cb861507960f3402c80f9127202e43c680dc80b308c402380a30f2e1e5447980b900b200cc00e80eb001a24e40f481b9050a12f407389910f7e44ec0b58171119229444df8a870fd20e242e9819e80b31e5c3ca80550c22016c305851d14ee08c402388f3079a18541e3816912d201644c881e9021200345a38a99005210dc5a5841314ad016602a83c707821e543cb861100b6182c28e8a770f322a3413e86c714260b6c0748231008e01d4479861502020034014843714ae28f402c89dd1272022c154427d8f2a1e5c1e683c70c2205a44b480550462011c4798ac116ae05345be8275804a1f12118c05b001e00540744203801a45840f4899084031ab43a841e980b601543cb879511e6184430583c70782147453b81a1021a0424509896914720b6a0d0c7970f2a0154308805b0c16147453b8799151a0f1c1e08b57168e1b1c27c8a13071a2d420aac7990f36193a02dc05b00aa1e5c3ca8799151a0f3430a86110c160f2c1e383c10026005c00c819701f20b840b489911272284c4b4810716ae2a64363803714ee0f9c52b405b808e01543cb879511e60f3430883c70782016c006801d004e00940b3896903420b6c4d581551426) (ReplayFast.packedGroup 6 0x18540b58603094620c2426c61502d6180c25180430c220f1c1dc8bc5179a2ef45e7847500a60c442f9854b10970f5c37ac6b30c4117ce37a87990f2a17ca424c3d70086158a423cc1900e22caa420c243045120ce3ad84751639139627286209063010c1e383b910360e34189482b809e03e2414c47f21751ce602183c707720984013881b062627840d1873900190e36130836284fb18540b5860309461a643ad827d08ea2c7460c82610ee20e32413c60b0c061ccc2d286110a961e945de84750d31207601581489037098401381f69017182c30187330b4a0c961ab8324901309840138621055a07da3dfc3ad185a1e6c3cc86150c06128c60e8a1f22a61efa225c025001a033c2258709827e1c240a042018f2e1e5410042ab867e421a141c60b0c061ccc2d2861502d6128c023875b08ea12e458e40478506011c15548058f2e1e5447088e30e6a2392155c7970f2a0aaa3efcbe305d630aa26ac1a3004a05f40a084d500190b1e080860b078206140c180c5001a023c073416b80861e6c3ca86150c0640e4345868d04d212941ea816b0ab220145858bc9058e1f7c1144807803e015a3efc625171208ec3ef42c780861e543cd82c70d190f961f28436900b1e54021879b0d1611b4346824d04d2185430184a502d61bc43f9c3d50fbb15643ee4715a08a2042173c0430f321e543088603078e0ee4187854d0e2905ae30a879500861e6c34586030d1a09a425283d520720b9c585816b0206167c222915d0446060c04a87df80da2b5a0b5c04320720b9c5dc87950f361a3413486150d16180c25283d508da1e5c5e087a507f220ec45b881110be05ac26e84d90af213bc3ef87e986ba1d4a3efcbb100861e643cb8bcf008e0a8c15b86eb0d7218820b5c79500861e6c345868d04d240e417387a50c22180c2a5805306ae2f3c192816b20c10b9e30a879500861e6c34586030d1a09a4252824d08da40e41e383b90fbe0c443f086f11816303c5eb82eb03ca20043fd8873116e219440887e90b3e0b9c3f8c33f20ed1fa617583ad0f321e5c60090b1008e1cdc26e86ef14751f863cb879506ba168c3a947df80861e543cd868d04d218543458603094a0f54126846d0c42432c35587dd980e1f1e84a862517291bc602190ca8db31b640b445f987aa16d602186208ac71adc31041cd8a5e0fe20cdc6b120861c3a0aac04302a9014e3cb879521b1010e316862f0336014c051861d0c2a180c31484ab0f8e014c05183b9079618a4138822b044e180c30a84ab0bf2158c0cd861d0c360f34308860b078e18ac08187c306ba12c43788043036205e427684eb027600340e685b50fb91bc631587c900a5010e02983b90bf20f1c315831101460f2c138856303f21e6c3cc8795079a18543d186f507f2210443988010086086c07b86f080870ee42fc83c70c560c4402980a3079609c43d1856303f21e6c3cc87950442010c378c7e10fbe1bc450f81e31789010e2b1805301461874021804f00191f9e4d680ad123d17e631785f88fcb0ee41e585d48fc72f341298c2a8fc326d4055892e8fbf26cc055892c8fbb0884009851c8deb1e643ca86f520b20eb237ac6ef0dea28823cfc3cd0c2a0f2c07b800f01e9158e317805301460f2c1dc879f0ac51efe3df83268ac718b42b1819b00a6028c30e86150c0618a425587c30c561f260388c188ac718b42b186ed0336014c051861d0c2a180c1e383b90b5a0c4431484ab0f461f1e3ad87c38b3e111a3d1c9e30f321e544f986f113dd158e115819b00a6028c30a86030c5218b425585ad0ac62f143d1835d179e1dc40358bc9212a16d22b1c6ed07720f1c18887990f36195c207862d0c520cfc0cd8053219a094c2588be305d6158c28f83f7107622dc40890b08ac70eb40cd81030c06185402980a309561e642b1875b14361efe3778a208f670fe437d883f0f63221c44f47af910e22ea0cdc62d0c5e066a2f9c5f314c51ea63af8c2a86db0dac3d48c2c833718ac02980a307720f2c31482710c06185425585f9078e0c44308854b0f321e5c3ca822b067e1ebc25887ab01821e943ce847f04a6066c4f989ef13e22fac1b68c248f5f014c05183b9079618a413887ad86ba08aa3d5c0a307720f2c13886030c2a12ac308854b0962030423f836a8f3b303c3ce8c328f4b1e945e647a3977211fc5e2475b8f461d6c60147a98f2e1e545318a610e6e0d5c52047a5977214945e047a388f211fc5fe47a197720bc45b645f980a6028c2fc479f8c5209c23cec525184d1d8e3018615014612ac6168c03182a1d7c3b0c4770d311d7e6018525183d1d6e23b8c1480a718bc02947398282112c06640538c5a014a1edc1a307b6033a38ec60b0c06040c2d244ff89fe2cba173c2e7008e1e5c1d682e70e6e28ca338c3b9078e0c446168bc518562f8c60a82eb0ce2040c60f4671875a1e643cb8583146628c439b86ef210d014e30d87970f2a014c0e8c35d0ea1014e02986710c560742337c66f0cda0c9a34cc7970f2a2984531873514b5161686481e4864b1e5c3ca8325008e293439a8a4a87e3307c2938b7883a304040e843e987e20fe206dc0db10790c7644e8882858f1e5c84c41d186ae0c7416390930c3a186c3cd87990f2e185430583c707820ee411482b505660c5c012800d0d320744330846b07d21612348c79b0f2a))) (q (ReplayFast.packedGroup 6 0x180c251804707ae18441e383b900a60c4402e871d0172154c0aa8c15185630b41dc83c706222f143ef83ad0eea028c3c686690be619141b7846f0be209ec34b8255111a2324406405d87720f1c02983110c2a05ac30184a3008e0f5c308805d020603040aac3b9078e0c4433485af07fe17cc1d684750ee2307202ec3b9078e0c4430a816b0c06128c02383d70c222f143ef867100ba03062a980b9804a0f6c006405d87ae1e643cb84ed0cd21aa41b78c2914561af451640539092011e023805306ba0802029c04700ba014c49b80430f361e643e3864f137227f4603808787a2441a029c05d02d61854301805307aa09f402983d5008e017402181370e9a0f5434c844480a7017449b86110c06152c023805302d6010c3cd87990c2a128c427808710660d740c6822b0c9e079c2f98c2f0c4a2ea2043c05d0ebe011a02ec6110c06152c023805302d618541e383b9062201746018bd718162ee417583ad0fc2128c2f990910cda1bbc2f84085881e0fda02ec05d0fc2011a02ec04700a60ee41e383110c22180c2a5873302d6010c3cd8799079621341ae822b04e219343278669081e07e42d983ff0395011e023805d0fe601740238c0f180205ac30a860b0c06128c5fe85a50b0605ac6018c0f0fba1e6c3ca880511de19b4476405d82d6185430886030a96017404283d509aa09f2042c05d008e303c0b58c0318161dc460087950c2a182c30184a317fa16944378583163229a4130823080bb011c0b583cb077212c42ea816b008e12c46078c0318161dc4042805d058e021a042cc0b078e0ee418b87a107590176023816b0962303c6018c0b0ee21844301854b1802010c3cd87990f2e1e5430a860b09462ff42d2886f0b0629ec58c88ef0b66009407e800d02aa19341b68660808f05ac30a86030172017404284ab0e7202e402e8085038a010c3cd80b900ba011c1868937005607dc117860b0c06169430a816b010a12ac0cd87970182426414140c187820f1c16c8be3183e30545918c291742160c23b82c11411011e30586030b4a18540b580b900ba0214255819b00861e6c3cc87950c220f1c1dc854d0e221934327840f2102011c6168c27170a20cc293836a808f1e643ca86110c06153438886150956066c060883306d6011c1fa833f107622dc408832517be149c5b340c1982a2c8c1f88760810b24dc0b580430f361e643ca86150c22180c1308027103604dc0f9830d042a1534386861f0c9a27f404290ab09450216021802704c207cc43580d102ea41f44b8405d817201741ea816b0c2a180c1e583b9010a12ac1388447045605ec1ea819b05ce0554021879b0f320f2c1e383690c99021602e83d50172066c1738043079a18441e3802501f6068c2da86d90e11013e021879b0f320f3430a83cb044e01fc04280f9009e014432a4087804a0f541e686150796110c07d81a3001a05540678087105501760b5805d018230b45e78b2f106619ba060c16b0796017430586030b4a185425180b903360b9c021879b0f320f1c0608833100a03ec326864f06d3201c84a8220864b0b8c152405d8172066c17380250c2a05ac30184a300861e6c3cc86110346033c19285b507a21934327805d086d0c960d180fb0c3e112a060c0430f361e645e28be3183e30542c180c10a3e137442f88b7107640fa060c0430f361e643ca870d0e221a94171864f185207e40f188010ff621cc45b88651022136c36782a081730c9406080b902d60f54301861504fb12ac37840b98172071660e8071165d02e60b583691066182c30185a5126e185425586110a9609f402388050b661ea401580fb001a1e7c3b180b9184a2ea434885830446079c4ec81c513a102e63ca878d0ee214942958521017229a44978a8f0afa1e7625e85fb10f6225444988b48ec71e7c01580430be607d40a28c25165608548b8858315862be406c892a8e730f54378c4430d33010c3cd87990c2a184422a864d137210da1b4c60b0c061694308854b18561d8c59140c18c0605ac19286110a960da406084ff0f5611fc3d2866f84a61bc21b4c32502d61f92192c6110c06152c19283d506d2135609b83570e710da630886030a9605ac3cd83c707721354060831106d22f3c5f78c330f3a0bac1d6866f14510da61dc83c709aa0c440b586110c06152c060866907720f1c18886110c06152c3cb83ff0b660eb451687710e6e1cd41b444d5864a0f5430886030a96010c3cd8799078e0f041dc810106ae135411483170c9e188415786ab13990b1e1ea8357045608a484982c687cb00940aa800d0c9a0db630a8611100e0f92192c16b0c2a180c2518325026e0d5c41843258c16180c2d2861502d6128c308854b078e0ee419280c106220db4271cbcf17de30cc17587be86db0ee41e38311104e0db423a8c1909c62f6a1b6c6110c06152c34c86690b650c9630586030b4a18540b584a30c22152c192880b0f3a30748a9835706da237c16382289017182c30185a50c2a05ac25186110a96202c3d4847506ae011a3d4cc190a4a304a192c60b0c061694308854b02d630b43d4832490df303c60087950c16180c5fe85a50eb6160c534486b84c2009c06a47e987aa111c0bc80d48337010c3cc87950c22180c0cd474d8e9a18823afc16b1856014c3cb87950ebe307c4278b230eb642ec2bc87e8909f) (q (ReplayFast.packedGroup 6 0x8400648878b3e09ea441c45706d92206017832490ff08ec00a81d480970044025487d81be0fc237bc7710ded0f1e1758326809708240ea40438086012c1e3487b848611aa43cc35d1081201e0fc8806878311241b2404ba12a21e41e090ab009521e631183c08bf3124c43843c190f217e435590ab212a0f0243cd0ab17f24254859487784a6078243ac02306491e6e12182268f2f04141414615804600321e6c05101f105b61e681ed02d9182e2778520809718945c840438096010a1e3c7970f36198430a860b20c611aa1e0c3c707820b5c4d14873841221ba438c45d06d921be01081f290db1a2412a486580320dba42cc02f03ed017e02f833702d1213e5898b150c31213635985a102060b1a424c40f0ca1211e06a80cf10770a2c07c48338e2a0a82418c20b0fc207d40eb8329073e0c4a417c2e303e920b62d081030f1520ae17682a4904f0f5c8a0482586f20a1c1e748238c660b62410caef15da0f3a40cc2eb0541203627c8e56901715c40b24807856e075a402c7b10ffd1f8631787e08ff704fc2b5854a8fe7376c2098c508fdf14a417881248fcb14941fb47e389860b623f0c20b03e51f7e16882b08fbb08643ecc2d303ad1f5e207851f06491f3e28f903a8f9b041415a47c9805e00a46e847c7801e00323e1c47503991cc621887308f7f12243b047bd865e08c23ddc489084a0b6218cc10505650c5618c83b306291ee6210836e8f6f143489047ab85e20bac6d247a9867208c23d2c21f04611e8e20d897f07dd1e8600b801318851e7e207836e8f331e341634795802e0dba3c8c50d06d61e3600191208f171acc1414789842607ca3c3c62f04260bec0fa4785881e0d923c1c81505491de63b786fc8eeb05fc0de81950c311db627e84d88ec700bc35e4761883a0b623afc42106c91d6e316842105b11d3626284a28e73218c26c47318026448a38fc4bf06dd1c7628f86bd8c5a1af237ac029005a369a378c2f103c90ebe25683ae89cb1ec427245af8b5e0fe22bec46d0af91bbe35a90f68db312b441046bd88420c9234cc56904611a5e19f817c8d230b04150467189b219be20784ef224519b622484ef224119560fc81f48c8b0dbc8908611881e13bc301c3f70bf742dc26c45f3902e0a822f8c1a300fd175619583128b6f0a8408584d88707172c1c180e688cb119489045b58c6a42b22d9c5250a523aaa2d7c46d0dfa15f63b786928a5713f4161906886b70b441ad4521803244821adc6b506b613fe08082b289db00640ec44eb8e2a0fda273c3d309cd13a63b786f689cf00b43e244e58dfa13743b785790ead02062d8808089c70cc487f44d58f221c7a0c7c1b5031d12c63c7877881cb06e40724157836e055a0a9c1b702a512b643e87ee894f208c40c444b90461f62223c8230f9d111641187ba888721cc3eb444190e61f32205c8730f71102644a885880e723140394407918a21b21ffc8b70f6d0f9e45983e687e321fc2fd43ef90f617ea1f6c8770bf50fae43a85fa87cf21c42db43af905a0eba039c7bd00e50f961e8907c833f06cc0cf4203811e080a0d0c795034107a60e081e88143005c05043db80320fba0b6c1b902d90f363c988b4879700b48a243b987a244a21d6c01521bd03e60e080f881e7070407940f7838203da1b7c3d107d903d60e080f486db0f5422141b1837606c21b5c3d709d10da61eb84e686cb0f441f5432587a6102a173c3d3080d0b661e98408858f0f5c275428387ae13b20b4c1bf02d1058e0df816282cb06fc0b2427d87aa110213dc3d5088909563ca878a84631e64398422f8f2a1e22100c7950f0d07163ca8784832f1e543c1418d8f2e1db20b5c1c1032d02be1e880ae80ab06fc02a4155875e17ec88a882e818320941d7405d8346033a02bc633093e00a4206405381d6026a027c5250b0642ea023c4ad0c02129a021c047009e010c35783d70c41013e02383d700861bd40b5879b0f2e1e541e686150c060f2c02b804f0956014c58c8c03181e302c3b889b900ba03dc33090ab08ce1d6c1b2892e80a7015c029804707ae180c30a816b009e09f202ec93700861e6c3cc864f137227f2029c05700a60f1c1dc805d0626011c1eb802b01fe0034021879b0f3219340aa864e80bb015c02180c1005607d402383d700ba00343cd87990c9a05561b690608183180c30a816b009e12ac3088553018220cc2f988468183180c30a84ab18562c8c3ad85f280bb040c023404f80ae011c1eb8043078e0ee4013881b00ba0c4c07f800d0086206c13084d5027a013a02ec0570086009c13081f3042a206c49b804707ae1e6c3cc86110c06041435b8301001a154c274864d07ce27f202bc04707ae05ac02180570ac612c202bc04707ae05ac30a860300ba015c25587c281730f5c3e1405780ba011c2cf805d008e0f5c021879b0f321844301844500ae154c07f83e480af017402383d7088a010c3cd87990c22040c273864d0c9e44cc00e805680d70934115405d8c2a05ac30184a3008e0f5c02183cb07720174138805309fe1d6c05c806b09ca05ac30a860309460ee41e3805d00a60c4427f875b031901ae1dc83c7062203040aa87c907ae010c3d1877104a601ac5e4819b8d5218820c6c0430be62f343f190ca82ab1f7c5e240c18f2e0eb45118735143902e61dc83c70622138a02ec61502d6) (ReplayFast.packedGroup 6 0xf141df8ad1037e0b5c56c82bf12a526f6564800300020f140e083bf029a041c01a89bd05ae244a549cac9078a0efc0df894b029a041c4de82d713892a360018001078a06ec0de83bf07920edc0df8a8d0032005c568822115922a4456a81fb12ea252c0a68107159a27140be813f151f0a9c16b4a8d8006000430983c5037606f41df860d07920edc0df8ae117662aac00a8b8f04422d0c0fd8975129605340848b69139e05fc098814080f307040de807900fa23e251dc4c514752a2e198832903e92a2600a824903b12a1e0d184b901f62a160be8a838b7e039a540c42b00460b6253fc64f0ca215cc19a86d304621ac416d49019202045c47b4a7d80ce01842b384cf079d29ee00482930512034253cc289051a24da2aac61f0dc61b9c1be833105bd15462aa85ff0aa129de1eb83d314eb159c2a54a73803e0522154c45705511b86370866094e307dc0fa82b1056a0e641448331059e0b7a537c56d0aca0c92536c5fd0c1212a2535c49306d929a63b2875094cf18bc3284a658c724422530c49906d9297e015830703ed297629384d894b7133c07b4a59898a295e2ef84aa94ab005422e8249013529461048011004218bc3f081d70096293e0fa839f0652010a526c23b0451290e5218a4b949611e423f8fbc94973f2c23b8fc09493131407c4a478002073c0f94a458666074a513c2570446289a521cde31bba11d46ef49ff8c5e082c19a832f13fe075a513c20b044e08a450481d304be0ca45134a1d84762872520c23d0cc928fe008821b147b08f40ea4a1d844e08a44958a1c94770a2c06180f494730e9c1ce822a938f0e7c4e34a378032287a51ac5eb14670e741004a2d945a0db2518c5dd079e159c2b283da945b0064890827b10ca15b42ef85b909820f3a515c36d21da0b6420689ed8bba27b2514c23d0ccd287600a823b10fe284c50e81d8944f0dc416f4a238002287e114822703aa076450a8371143d28761b88a1c944308a41138a1f8732287614482de943317240734a178b8a039a50ac1d906620752509c23b002a21fc19881d8934700bc4d14a1180220824506426d804e18d413681f6941f17041e74a0d83aa0de40eb4a09841618bc0ea89ff800207d24fec02f081927ee11c822893f3160c26e49f7897e12a24fac5eb045d21b62f5886c90b318ec42c49f3829a01024eec261004e18d44ee813693e318bc88349eb84560dcc11345cb93d6172c0c0486f842a21ba4f7c4d1052e1e6c07a49ed8ace059a4f5c35d0ea608a40c083811082039a4f4c24106930d2411449e78b7611aa4f2c4fb1c7105ce121884102e602724f1c453083e0f3a4f0c63b005e08ac4eec1f3044e0e5c4edc32b13a1276611589d1044d275e2f481b093ab011c01783a10bda011c25481b10c76130409e832493a7098c31a89d3133a0e6c0d88227005607dc0f982fb13a1274e2f685ef0d252746147837305bd2736105862f0ca5111e2238866939707bc4e3c397045526fe0138948936b07040df8021136926f656a8899159926d600889b4913306ec0df8898937706ec0de835702f926d6104806092cb07040dd894984c2033249fc637127d25164a28b0f00da25924a2c1c1037606f44a480cd01a601fc4a28007005211b45b283ad17aa2b640378bd902fe15e42cf89b917b925260e081bb037a088c4a489b5019d252611181c1037606f42368949075a2b640378bd902fa06042cf849301f615e45ee8bd516ca26e629390ba929307040dd81bd129211b406980cf044626d6003817c92932e2c4a2824d04c207040dd894917aa00a4067849317b201bc4b2c24315b125265d781c1037e25240fc81fb154e01a4218862717a125265d783c503760edc0df81e11002189c31290d717a22f941fc83d10ab2147c5f483110a5e050c5b2494597160f140e081bb07920edc0df80cd00fe002400e802716ca2a9c1108baf061e07ec3128be5167e15640a68be905e22522056c1c1037606fc4b288f7015a25124d9c6b706d526b6331866506fa26ae2e3818c934718ec16c499d84c608aa4cdc12507f2112c42147c5803e1f124c8c565131f17941e7498b81f22616145822692ff1c0c3de49738c52441a4b8c0ff0a861abc1b5470b8bce0e8c385820092df11541b6496b8aee0cec0b44969852e03e24b3c5670aea05124a3c57702c924fe0168549081924e64a389c7021225ca0a3c42f0ca5050e0a18007028d24de30e864e926b167413d492f8d5a43aa496c2630f351e5623387949257089c1cc8228924318a434d864d0dba198a486c69b0c52240c1d3868a920718a434d868e91e716ec2e082c691e3027c04c829101ed23be23488ed8d361992412c21305fa07d2021c04310491dd6021877482cf010c0b3408b8086022a472c0432259138e02184e291c7010c89a46198086446a1e7c0430c310b7e02183ce85bb0b7c1dd82dc91bb08dc11348c98086089c0f981f7046e0cac1e748c78af211b487648c5a136136a461c48110b7067c06f885a89630e5425848c192de045c49f48bb92d6046449d48b785b6076245ac0eb00c522ce1ae8228915f003c41348ad8a5e0bc40e548ab881e0fd23c1c33f0f0522a62a48310913f04040c2489d8a820a0a44cc301027d014e0078052912f00bc0fa48958332093406a4893805607ca448c7710b55223e00e8826911b))))) (q (q (q (ReplayFast.packedGroup 6 0xeb40dd8965019e11b42248579087a214481e8961170e040c1f28627176525860e081bb019a09340f281e1020607040de83ad0376033c3028617019a09a425183d3001a003c4b182e9137625824b1ca9b03f62d724b0caa703f62e2a4acc06f078a0efc1e483b715aa208425d8103159a10f44dd885115b240f44a9c2e903c9252e12681bb037a30445dd84bb16de040c4a4c17d13760cfc8a38bd8897706ec0df80ff097524f6224893c92871c84372493d800e06f40dd817d067e00940148027000218140e086170c1a15e44dd835d0b4a23ec03788f901a611b4251843d10aa089c4948815128a24f4152894305d22eda47cc33f038206f41268223012e23e24a1c6050c2e11b4251843d10a221548228815054a24a449e82e9039a2f2a49ecb6121622dfa494c009124f18c4491c6af0c4123ee1db83c5004e009418780290c0a07040dd861717762fec5b78c1b17b20ba483b82a5049a204440980d3208a22e423684a307f207343a1851f182e1dbc31886af0e2d23e65668ad511eb451c56c41cf8c26181430b860d109e13ec58f4131878a0efc1e483b7104213ec56e410b838206ec0de81bf0002000c4de810b002a073c47c88f51246042449388fb026205fa47dc1c1037623ec0df88f5028224a408c8b5d0c4e2da21cac5db072a067a491c10b002a26f448ccb43077e0f141e483b71231073e0858015137a0f141df83c9076e073c5a189198c4e2ce20f3c1c108ba05ca0e7c10b001e26f400086130c0a07040dd86170c1a06fc0e78943014a079c5468949109d079e0df81bb039e250c0de893d137a042c0528015000600041e283bf0c4e2c140bf817d03ce24644b0810d12a60d5c16b491996ba06ec0de817f037e250c1e283b70262258c08e895912ca26ec18748998c4e2d720f3c1bf037a24f41e281bb077e050409f813112c2043454789528157184c30281c10376185c306824d0156248a0e7c001000606fc0dd8919137a042c0078aab029a2da409f8035002a073c3098605078a07041df86170c1a2a3444c8bd105ae0afc4d389c5014a079c491c0cd109d24660008003021600540078627039d244e0e081bb049a029c0668a94854f1c8432941df8d560ac20e7c3c5038206ec0de83c9037e2a7c0a6803516ba04fc0e7896d12ea08840f380cd03be25da0e7c1bf03762a7c0a68b5d027e00d41e281c10792041c0e789c5134e08840f380cd13be077e0558b04839f06fc0dd813f078a06f41df82d7054e05f2085c9bd078a07040dd81bd077e0f241db8add1392042c47d896d139e265c56481070c4e269c0e78ad08217262456489c9137a184c1e281c1037a0efc306810b11f2248c0ef894b0212041c48c89271226147436f82a7139a0b5a085c9bd15ba0f141df83c9076e25ec0ef810b1301273e0e081bf03f200d40348a90939307040dd81bd037e23d449e894312f6077a4c4c003037606f434b494b83be000c00086130c0a07040dd81bf05c604fc566894b03f201a40fa8a910c7218ec57b855315c614bc480803512c5252e0008003037e06ec171813f159a252c0ef820b137a2b741e283bf07920edc093497b814a2b1c0008964929706ec0df8997022e252a0efcac9038206fc0ef806915222b544de8add0c260f1430683b7003626244e489cf140a0c5c31586530e4225ea502c9cf152e077c0e081bf00d22a4456a89bd003626244e48add000600041e281bb076e050409889610a0213ec0868af315da254c4b88a048263184c3068130952f06ec0018a93837a05fa4e7c1df038206fc0348a9115aa26f400d89891392000c0008613037618340848107029a2b340a0851f152600d44e781cb0a2a15045714a938c260f140e0860d076e249c48985150a3a150c502c2d1062127260e081bf1392256401a8918931326f456e80030002184c0dd860d037e0b8c09f8acd05d20bc40a68ad915ee1ac415882d112f71474579850112c1077e56a8005000600041e281bb077e06fc56481df05c604fc56682e905e22b6457b86b10562073c2ac82e083bf07e400081c1037606fc4bd88f51286077c12680ab019a2b1a0efc9bd15ba0f141df83c9076e077c4c0ca910022049a0efc0412296077a4bdc1f9137a2b7400180010c260f140dd83bf0c1a0f241db81bf0212041c3138ad10022073c5488a05029a145456681410a3e15040e58ae2821700cc4de80030002184c1e281c1037606f430683c9037e23e449e803512ea2a4c126898105c6079c1108ad5039e077c564897b1002053408590d7159a26240a085150a3e15041fb8ae2930306fc0de893d037625b40018001027e260408b8acc952706f40dd896d038223e400080cd152526f60018001078a07040dd81bd079206fc00c8013002e2b2454889bd11f225b449e814d006a2b344ba813f0442079c03f8a93953a25da4dec013002e2a441db83c9078a0efc00c8ad1152607e40fd89bd15a92a4e009801715222b2400c800300020f140e081bb077e0f240df8a93029a041c566813f152e0b5c48989a7138a08840f3807f13be2a760558ac6952f00040018017159a004c1ec889915192a4e0098017003200041e281c103760f240df88f51296250c11080a512922b1a4dec0170032076c00280030002184c549862f0ca607d44de8a9706061ef454cc6ab0c412a5e56483b70792) (q (ReplayFast.packedGroup 6 0x1dc48d48a9878a06ec1db81bf005a04fc4548140922306ec0df806d04a641dc83782e305d22bdc5668549028523fe31a82630d1d23de03688fe815301e40854039815221c401c47e78a52421a3d3c13f028600b42a54513838206ec0df80a5023a240201cc09d038206ec2bc851312f6269c06980cf049a009c01c4513813a134c3098605078a07040dd83b70af21e9c289806d15ee24f456c88f70a9e0c4c566852905da1f9a47bc1bb037a06fc07d817d067e41bc56a802b0fe304fc0a082e30a3e421a289c7a7013a18140dd81bd076e15e45638b290b4624f41008b2d161e23fc07d817d067e144c47b87f091ff24f45878b2909a6184c30283c5038206f41db854f16020c4c29482ed129523de47b826320de2c2247bc3c9076e09c459087710b56147c29289fd162d1fc60e081bd0d262c843b8897900ee24423d3c09d0c0a0edc2bc824d11fe2ca42d1822b044e24f41008b2d067e2514289869316421dc42d5851f0a4a14a458b91431601144e317862d1612428447a4039804a1b2409383b7078a0c5c26986130c0a152c28984dd10be411481e803917962bdc5bf88c103c900e60e081bf07ee1e9c54d8039007623da3d3c1c10de22b5455188c10072247a364c3b7078a0c5c26986130c0a152c0e081bd15c630245b58bb70a520bc44a5451389a6184c302854b0a2630245b58bb70a521e9a289c3b7078a0c5c0e0812709ba217c822910f207a078456a8b61154623041fb891f006e048a093c5250a4e2dfa054c3d50ab218ac310809d0af221c405440ad962e252458440a98d6202a431581bb037a25ec49f8925015a2b1c5798acd11fe049c2898007005e05f43f88ad48a271d6c4cb4127878a0efc1e483b705c60ba456a802f0eb607d456e820b024d02b630986050c2e18340368b01015a0b8c1748b09005e1d6c0fa884f0416189c58240ad80da2c0459284d30c2618141e281c1037606f430b860d076e06fc4c3851f081a10140178421061e213c28988bb09f201dc48e40a98d62134c309860503761b24435892511ea02b42a680a900da2c9458085271182261e2958afc918307040dd81bd037e2302054c8f5158e2bcc0548acc815b06ec0df802b01f60c3409f40a980da134c3098605038206ec0df81150a4e153405689871202045c05489b0930f14ac56448f595c601b458b46c98d6207040dd81bd0d922b8c5db8bd500da2c5c06980cf049a001c012817d16d60cfc8a346c98d62134c3098605038206ec0de81bf0d922b545d7806d1612033c003802502fa15345b0833f0a4e230484346c98d6206ec0de88f5124a1b2419f817d01f625240368af3159a23ec5644949964a2c0457e88fb8a4e204e174852a8d931ac449286ad0c5623ec47f8b25165a25dc4a482e3054a205c409909b1172136c364874092ef149c174908691ff07040dd80b1016a029c47f4949849a1ab40dd81bf165a2c040a1851f0e0a42ec3498b210ce616aa47dc6b1124a06ec0df88fb20ee0b8c1748143159a01b4580492595b201b458748fb8c56147c38084dd10be411481e83f703c223e620781f90ca523d61b684d30c2618140e081bb037a06fc06980cf049a0004003802502fa153447c88f50a4e137442f903d03ca23064608077120123d65bd84550977188c5b4409d838206ec0de809d07aa25dc31588f5137e12ec06980cf049a001c01286210d621abc5ee8bbf16e60ba43f8817c897702744bb862b11f60f541e283bf07920edc25d8923104112ee04e843f08da23d40e081bb137e25ec4c3892513122efc610893d17ba12ec4a4840f137618940648b9d047a089a4ddc1c1037606fc066824d0b0a0b8c1748b7301f604fa4a4c6130c1a145c1b244bb9312252404e88f512f6184c30b843709762fd24c4c59f013912ee25d80789293027447a89a7087e262247ac09d11ea01b44a448f591f623d404e49a7838206ec86a49978c462b724c4c9770c5602741ea8923015e261c610862317e9261e4bb809d13030f542ac49258b3e2ffa03cc1c1037a01e44928077130d25de47d809d038206ec47a806d129225ec4df859f17fe24f45ee8c23078a0edc5df831105d625da4bdc1c1037600a424980ce92ef308c3098605038206ec0de81bf07e6152c0a18b730a5e252e48f8077130525262cf8b1e8fcf1f9c50d493d820226ea47dc1e7013923d61e283bf07920edc2cf88208977167c5ff84131571027604e81c1037a23d458d806d15d20eb45cc862709762fca47ac09d00de01c456381c1037a0eb458286130c0a185c3068627109e12ee2338172813b0f140e081bb037a0efc1e483b70af224f404e826904560334069807f044e0cfc0008007004e00a42368099097601bc5718acd15aa20844dd894505d20a944088929208a073457b44bb838206ec066800704560cfc60887ad137623ea04ec605038206ec0de8617013a128c06980cf10d609340008007004a12ec5dd894916dd12ee0dd81bd00de05f44dd88f8813b24f41e281c1037606f41df83c9076e00a40668965049a252c037809d15aa208425d8103159a05f44dd833f11e902760e081bb037a027404c822312c3000c0be49598c4e2e6249ec1c1037624f4067846d019a093422486050c2e15e44b282690946252c4ac896d097625824bac2bf054525b6302860d10f216924b0c1c1037a) (ReplayFast.packedGroup 6 0x1acc47986b30f16264416341e789f6136a0e7c3d107b50686007904682f7160c0a1c4db21c61d02086c96f0bbe09ea055c62b21ed027635387650eaa1d4431083a70d0a068203cc38906861b640cf40358af206fc1db860d037a06ec0e083c50c0a027426980350b4a01e40558879137e22cc1ae89450f5a05f412680fb061e050c0378b6f177604345a64143837606f40df8ac9159a043456a4131802e119c04c40ad8c5a108432840ab82024542054c20b0ca1029e001809880f300d43068605013a134c2d288b3048600e601c806d00e22ba201ccb1b00de2b1a01ac09d09a6184c3068579007211b421f803500f213bc05384db10be411428a879f07e9029e2bc809d007200d403c860d0c26134c277846d07aa000400180ab0a2e02b42ac812680f300e421f8079224200e421f80790a420edc1e481c1037a02841e283bf014e2b4401a809d037606fc2bc800100062b24054817d127a0cfc49282bf0546205c84d84dd0a3e149c0a08acc8153000c00080a7038206f403c80a1006a0fcc01c846d013a134c3098605037606fc066824d0152050409f851f0a960b8c186832715a902a605381c1037a01e40508035007211b404e857913722b32053c039087e01e429081c1037a028401a846d013a15e405380010006004c05480ab038206ec4df893d078a0f2411081bd077e06fc16b90bb0a4e2d845ae8b3116ca258c15f8938815706ec0df88a9028102a60dd81bd037e24f40be8925067e1fc40e740a7807210fc8908079806a00e421f809d0af202ac05380a900f2029c2bc809d007210fc01a80ab015204c42368003000206ec0df90bb0a3e149c0a08898826300d401c846d013a06ec0df857900f2000400190bb0a3e149c09840a783ce029a054c46d078a07040de83bf07920edc85d851f0a4e02a404c8ad10c4e2b72054c3f30c2606ec30b81bf0002000c0a08acd16d2003c21b8a9b082602a2056c3f9216e135a055c035007210fc23683d5013a15e405580a7015a01e485d852704ea2b3203cc3d5028609d401a8039093210fc236809d0c0a0edc2bc85a3045e42ec30984d307e618142a683c5038206ec1db81bf0a4e049c4df893d061e1c4403c801d00c6192c030407987e6184c30b84371536104c03c4143807200d423683d5013a15e413a89b916d102b61f98613038206ec0de8617037e00040018011086e02a405689bf127a05f45d98bd1067e42ec4bb851f026305045b440ad838206ec0de81bf082624f40be89bf154e0cfc55190bb12ee147c0a08a9a815707040de80150131029e30b8605007200d41f984ab08da02742698613078a0edc2bc893d124a029c0bd80fb04561534055824d0d121a1c1318131061e136c42f903d028601b447b80ad0d4a1c5a0a1cacd12a62b52053c93d124a0fcc26986130c0a07040dd81bd037e05f419f86c9158e2b740a1854d159a149c4bb908712022b5428980a704c626820a1c1bb037e050a364c1bd037605f419f893d124a184c30286170c1a06fc036884f039e050e36482e3028622a628f90ba8d9306f40dd817d067e24f449282a5102e426c26d84fb0155073e03683f309a6184c302854d1602149c4609086806b00e421f809d09a606ec0de8579006a079c08588f5005e18ec49e8925039e02ac36485210262136c43384a7115205f419f82a505c622ee10581f49153073c0bd871d847a08a2364c03503ce042c47a802f07aa073c04e85a30072124431d846d09a6184c306857909de145c28a84db0032217c310800d06c21a940bd80fb11ee2bdc1158af115f619561268386839f00d40f3810b0156079c01a810b0d92027449e892511ea18ec0178039087e134c0dd81bd0af20afc32a84ef02624484001817d067e0a8c40b909b0e3a1372098c1cf00da04c232ac4db213a2174433833f20ce129c11482a1045a0b8c32a81c88d930f141df83c9076e2b440368b04821707040dd89be80fb14a44484037867e08aa01ac039087e02741e281c1037a0efc1e483b70af200dc535849104e200d4584806d15aa028449e83ad04562ecc5d78b87067e43f415f84fb213900d601c843f14d60f241db849104e202741e281c1037606f40df8579006a24f41158925067e05ec454830f02162b1c58082e9210e1b2445d811900fa01dc47e46c9837a06fc4ad807d1275042e036891115e102ae564806d15f900d61e483b704e2134c30983c5038206f430680a10132000400a800f044214540858919038206fc0558b05171e2a7c12984fb1382253c01a890e8157070405586c9120e243c0fd825315291b2626981c1039e13ec1298aab03f62412055c4d3037602ac0e784fb04a6029455581fb132502ae0dd86c903f626644e0862701551b260dd8a95122602944cf410b97ee189c5cf4037807210fc04e86c9176e134c30983c5038206f430b860d079206fc03a80a101322fc400a800f04422e4c5a48515155e10dc0fd84fb0216241c01b894c8d932edc01c843f07aa02741e281c1037606f41db81bf0af223d4571893d17aa1b240be833f123a01fc187891b16d51b2649e8bd511ea2edc0e081bb000e03ec0668b6b0d922d2412682e90ab20794602880109fa2312086c2e903ca20043ff909b102a137426d82a1021a22ea48ec1bb037e0934064907705c60ba409f8b6a92370ba484388bb00fa))) (q (ReplayFast.packedGroup 6 0x30560038c1392ca09844f04be797ce22d2607c0fb02063baa605c2c31e852ce60808b38975f04045d74b2382022c8a344c3a70d1227d2603c0fb1d65300e1b882da949b08ec5e78a4c8beb1e6c2fa884098030bc47344bfd85860a82234c46108d12fee0038bf9920a12445fbc03521d92fbe5778a8b05ad2fae24e848b079d2fa62a2849d08192f9e2b58aa497cb168c4c94aa9955201925f1c5450936103256cc5a304f525160018ad9128a2bda5efc00717912f6e075809897b3040472f4bd7800e243c134849f02ea03525e7c2270beb0cfc2fa4bcda136228257dd0ed15f609ea214c53508520c925e4c49312f628aa5e2c2e916b52f061749082977b43b44d1836c97771c4c5dcc3a313e9268e21f89a313da27f25dac2ed132d2ec6213853506492ebe07d8ece97573b7407e8fb096f3040c5bc4ba9887613725d2c1011cc12e8608180fb1d5d2e7e1349002973b03ec7544b9981f63ab25cac10301f63b7a5c9c0fb1c452e4677b80ff20492e3e0818f489713040c7204b8584d21e6a5bac10316e92e0686884a715552df619f890e96f303ec0808ed096eb03ec7164b71820604046a94b6d81f63b525b3cb07216e2972407c7cb101d2d8e1bf822896bf243c13484990fd12d6e400881715552d5e15f8d0c96a713f452e4b518ada15c445a4b4d86c219d25a5c81705452d1e29782ed13352d0e2d190ec9683436c3f74b3d81d6025a59cc0fb1c492cce07d8e20965f0bf40fb4b2d9086219c4634b2b85c60492594c14b02212c9607d8ed2964703ec7534b2184c229aa58fc0fb1d612c76130879a9637104c1fa4b1785da425a0b8c00304f60db458b84c502e223c2417c215105d2c661618110962f000c13d817101312a96075800700062a9258ac35904512a9645a8aa500c92c462fe8609094505860b08060961f149c1fc4b0b8a4e431452e427f849a09fa583c52707ed2c1613181f682cb14941fc416182c205942ba80649607159428a4aff8bfa181c2a6446988d20f3a57ec5410649114622883cf09060db257dc48f08a12be600380030856019a496c45d125a21c257bc1bd0382025a579c21303e12bc610782de95df0de41b8822895db421426c4ae9873e010a572c171013d26a61d3870e934b097c0fb445b872e0b7a228c45108b5263e20983f692af1d241bb818c92a343b447b898e8a3b17f42ff851c92831824307851c915f00840fa411d9402269408c8950823700844574117823626a408b89568237047408d894095af0dac56b828292ab058c4aa4ae3874a06c2570c28b01ed2b5e2dc851c95ab14c4213888095a70e9c11748b1872a037c4584ad184c627aa125c2010d15091e125824705bd24b62ef892d02e613142554acf867e2102565c21500cd241624890ed120a0db2564c2f1132d2b1e08282b095870d644204ac1805a109c29b8324957b0a1c1384abb8b72170413d4ab98582206249ac53306d5231e1fc88c709b90f6e2ce893507b643b2558c02308560c9227fc35709fd2abe2a4851b805a0c9228cc51b0c0e1462556c76f0e852aae15281e500d70cfc0354349847e0d22343c45d1082090c343445b88b60f3a54ec49110e108d611a825b044d1e763c9879c94ff186c53f4a3187a228c24f1c41d13c52a5e3148a9c850b12fc54b40e9850a03a2086c45502191f1600787c49397097c4e5498b9232262a4f0c9e110b122d600788b4931318ac4c449878c56261a48ec02712391e5e35b8796944708f4511489d81fe22724eec9dd04d92096315882493a706ec4e9489f86ae227a3ddc6330f7529ae0158a6a92370dfc48d49fd8c7627f2540c62d15011e2e1d4878a910318ec4404a51936a29424bfc56912fd25a62688968936704144d949478676251a02fc57500bd1f3635b87cc8f0f00ac3c343198d6e0c62101c5c504052aa6006806301f62a9619b81649547131407a4aa187a6440254ec69b0c9d2a6e16a81d2952f13041b74a958006448a25ec47f04a60c9a0f6c3450db103a625e80e503da03a2547c52f07ed2a3618e87fc94d718e418681f6943716f40c64a0586ee1d1c0c6486989820db23edc5e1045d055e0ab85038a0621a43ed49df8d0612a24edc62b21b9273e1e986370c4127362928644939318e4310486d8eaa1d4c356886c938b18a487b49c1837606f40c049bd840226ee34d9104936318c418f49a18d5e14fc141499f893243b24ccc6b1218103a614280e8932f1dc437e499388ba09ea4c8c21b03a92626390864c930f1c8432749798a4a17ee2fd83f892c714941e345db849a0332258c5db0961256e22b8017110609ec53588e506dd254e1948316929f0854317894d83ea019c329832d128d252e53783ce9293252472284fb1e6d252627c84fd1c7524ee1a28228927317742a64925836e06cc2938120923f15c40b4491d84c207ca48dc0951431246614880f89227143c28883ce9223115413d490f84d208aa483c86709b924168a789ed1045240619284c1081923f61bc82d691ef09ec25f90ec91eb113c44348c58d4e1d943aa487587ae066a427c42310e91fc6001914c8f3f0d5c114478b8bde080236cc26504b20b7a232c01708c91b2608082b306520ad2343c00302df05bc04f40bb84861e6c42083d108ce005c04d80bb013d1a161168521867e08a2289c39703b2276c0eb43db897e) (q (ReplayFast.packedGroup 6 0x443c81e889b094e1fbc09186f103c61bf440c882b03660e240a780b104ee1e3c1ca82bd075d0aee31382ba914b0ea412a42bb8c5a05445d18b33057614a4174800b16b6426c26e84d9222a441c72485831c7e2cd45ef89971b1644b445142bb80ae2e8c72341519746015c0a882bb114a189c27d80071e362e1c176852909b214ac42f88671e32226c253882b067e207c78e89971e2e2f5c4828db5183f01c478948a58c4e2292505cc190bd61d3a452c1511746442a40fc00b0717027411543438c463c6215dc151174644120a8cba300ae0a6c31d90b3022a307c89784fb0c4e305434382ed0a5214ac26c885f10ce443c44d84a710560a8419f82bb057a1bf437d838b1416048c036815109aa229440f83430ee221046994a0b8c76370c5088a0b132e371a343cdc500e201b47a786871a6d44ce2948bcca25f42cc313912ea263090c22e8664a25f015c5d1829b0c76045460f8e431c8e0bb42948c151b1644b443388a309b2265c88a8a111c9144b6253882b067e2104862c06d19f942ce07d8ba30c76189c89680570536002c31086b9182a2d748598bbd0906123c86c90c50e56109c329512d8c762e8c00586210d4e189c895c623180d43164f0825f04ae18ec0038213218a0b7c3958a6f15de44a63b586eaa24f0bb42949068a23b188c7b0511b80e2371288bc6950cf144561ec8948825708540958ab0a227189c885c0fb1d4944163138e369c6b03ec71a4ba38c5a2e8a880ca1f12f643fa5e1cbc3143d30663b28c191189309e3b286e89747309c02b8007179209445d1811500ae0a6c41890fe9747015c61382511746001c5e481db21ff287c11e83b7079209c41134ba381f62e8a5accb59143d2e8e5d18b61143d2e8e02b8ba2a1d72dfc50f4251800e241424886050c26094420650df85d6420a846d08d03ad435627d8007106f219c41b81e709b215e428f827b064a112420783e0a0f714a483d84d8a1970934481507b85d241ea5e6c583132e2f3426e50a7829a048a628c7470ccd309e316829b0daf0f640058003143e08f436b90c8977303ec75f46d78c42183430b81d915ee11ac36b866695f3309c558821b025704ac57c4ba3853620c6003800310611f4e10581d480af015c31b800b000e1f4c18f86270c462e8c5d890de80af18dc3e9805717712f8e3528c509773002c313894d8c460c7c7aa48b7982a36fa3e9c29b219218dc005831e8e0b1f4c15047018006082c51e4057801622dc02b86270c46111e2ac8f4c82df188c7a640578c4e432c08a90a7116e015c31b800b00e201bc0b786210ab2111c540842b15621c0432687050a8a130c4a684a88e0b188c69a44478c4643520b7c0070c6e2ec438284fb21960a6c1ec8003029a111c28c82dd12aa0b0c5dc8ba31a6a2fa4121884108d205ba505cc151b81015e45b870509f60a6c31b83d90016001c5f189b121d6146416e807100de2ec434d87bb00ae2ee4505816d122a07041e7862719ce43f612188ee92ab0454019814d12a92ee615f82c31b852ad63118dd49523188c6e148b7a196045431b88b71522309c55a8a1e9523045431b800300de309c50f823d15ee2a4245bd0a70e0a432c14d8003029a22dc005800321d6015c50f8c17007122de2238a1f047a0efc1e288b6888f001c31b8bb10e0a13ec1ec86a50e4231445dc82b70a3e044422384d8957f2afc3f050f9901e044287ac5bd0cc143963138f48a1c7189c78a50d599162afc50f4be38c6e2f8a382c6370016188435286270c46435202bc637093e015c34d87050d15437e31b800721b20b6420690ed06da15140b350d98906123c85f83ce82e311740b84b3b9c6e2cec50f4bb98c6e2ee262ec00700062ccc62e804b1725432e31380fb219543567228b55143d4336311902e943f000c11e8a1ea19718dc00586210d4a432c3118eb2a1970a6c864c003047a08a40ec8c03942a300a863c6231d8943161e789e108b2095c12f827b05be16f41208666a17f11642c7827aa167001c00187e1173242be0388da0a1571d6433150a78c6e002c88450a38a6e0b9a850c5e7045d172e1ae85a30b9621b284fc6f101621fba84cc2e905da3e7a628c72118a21b942e18514a12b04046ef50938202392a848c1011b1d42160818e90a103040c74a4c1f800e410c60f8b04a0ff03ec718507d884e1cac3264bbb97761c325f0cbe1143a355283dc85f10ce40f425381e3100e2062839d09b16b541c607d81011dad3f760808fdc964b0404592506581f638ca831c1011cc941860808e68a0bf03ec75a505b8f62265a584cb09143a33a262ec0fb18b926d62948aed1055012e4da804aa0b301c40378ce8a0af04047b5504f9e361a9478c504d82023c32821c26313c1410607d8eb6a07f1a946284c4381f6310a81cc57904f5314639086e69887040476c4c3383c6201c1504c2f80161562616c7210e1930ae0808e38985303ec6d04c27843610ac1048af8827304e40fa4c2585be1b641a8822497cf01c45eb8dbe9423002c883494d800e2ac42158be6928f10ac439c215129908264a38652809728444398209009607d40eb8287073e2a2c16f4c1f876e0f141894a4f8a3e265a3f0c7e10416075c52781d4983b0bc40f14c1b9516010a5dcc7130e1a2ee42064b35800e2cd471f89051c8530663a7839d04a9305e50e823b15ed) (ReplayFast.packedGroup 6 0x1c1e07d8b82853b041c1048627208204ac3838e3509f6310c00186230fb2149449084d910be219c81e84a7053a20623ecc00b01f63c2c784473b81f63b22383c0fb1de10826083820902022fb43138a1f1e590826383887309f62d9c209840f0e76149c08a8107020204ac003800309a6189c10486230c5e0454005800700063c747d58c9d0ab2086c2a88fad062a1f6403382ed10162892439c1070c4e392438381150202002c0018623228e3a8440088170ab230cc4188e5a8fc31bec20787190ca5082610487e110e6323a3f0c04b158a1f82104cf1d193a086c10480668e0f041c0958c0d0c4e287c7a341078202041c38386271646287c07d8b64836f03ec76641b5836a06da14ec2b7053a42320dbc1b7021d24862928aed216120be07d8eaa8e0f248407d86230c4e041c59984fb0202002c6048559129e417c4179137124a18a4383494f9062305489b90ea905f002c313862318121564003905f0a4a44dc26c8c1510be18bc822889b131e265c4178c6c924b2c7c5bb8a1e8e0f03ec0058621000e249460a8b0504c61c1c8a24925800e000c58f8bc316ee1f82490c1070ee704ac313877290fb03ec75e477381f62f9a39dc4fb14ba219c253885f207a443c8228527000e000c17483f703ca078c09182a1024a2c2c2078413049a02d40fc814b056e0afc0cc846d00ce075c06a8c4c84d70c2413581f6823f06cc0db811e87cf20c46488bd71a750ebe7948ca917ae355a083c3af166613ec3138107022a040400587730c462c2c5b383e708da103c209855910fa20c439d487d800e000c63f894f20991dce1d78b3309f6297442f9045207a443c43385270c4e041c080800b07ee2c2c207841308da188c1f385590e6e076c39dc003047a1cec49081d88e77287c87f89a7154d1cde0038f2b213e1fbc37888951b6d0f9e8648f28875f189c0838115166613ec080812b1e420f9c7e2852909b2217c418903d11363da417886f1132e1bf412683af1f810f9e095800b0c460f762ac8fc2820f2ccc27d81010c4e188c5db852714ba451c5858b6710be217440b88a1095e103c1ee84110826443c4928107068304545e28abf21662f2a083c2ed136a1bf41508123024a0d043c787730e761cdc08380b3033e0f9c43e50b3800e000c41890b297973c6c5e58a1e957f002c2ac800700062f1c31c8abe978f2f1c50f8f18976f188c3138b3309f60404095914b022a002c8a491010ab214a426c885f11362ed45db8831228a3d028a5c6230c4e2ccc27d81010256053c880c00b220245268648f42a167253c6464abfa166012c55f50b390e6322a602cf8b1e8630143f04b3ba2923962599cb490c4e2cec5994e458b0611d44dc4c3385d230ca59dc1010c4e39143118527228e2cea722d0b318552cee4508115178a391459d9145022a45245da88311c8545264188e469c8b002c59d89c9219239128a3d0d721362c1c1ef8a5ca28b18d40038b0504c6450611581f30bab0d442ea4b339666287c07d8b308e0f1c1c4dd509f8896434484f513d81f638a289dc579132544de292907385d641cc26c4f0b8ab23c2a89ac5251121250e3528942a25f1a948444b35966a21044c985bd140944b67a68b351a692f0e5e18f16966b090c59a51158c5e1f82885c6a50e421b8a50ecd4f143a3c82418c62f1061272635289c8925b24b44c94b498256189c5a447e785da1f9a882c75902f544062ac8b8a96932d2450f8e3c982b2d8450f8ea498132dec50f8eb2976f2edc50f8f1097f71ac43159088971730245c54be796d6287c7554bd7843621fa5c5ca1f1e892d363178215123922de51c81c48257134c316812a8e7b0d6440f46d78eca1982343c7710e79094629488b6825704045fd80570016001c310812b09f61a1c08a8be70d72094436b86271e563cb45c585291456241486c907d09b211b4793869510be1dc45a646d797ce13ec3138f2b1e5a3c8c29484d910be226c36b8ac980e236da36bcc1517ae3c345648f2684a3094436b50d580e235460368d50967f189c791468797f6015c59f8baf0c4e2c8c07d825184a220c43434be78016441c5f34b3f80ae10e436b8627164504ae02b8b3f143e04aa859cb3f143d420e3118f2898530904603c34704512fee00586210d620c7c02b8be7a1922f7e31186271e512f3e3118e66977f20144cb4ae5932611741248ae497470a4c07b4b8f8bce065a45bc2f117990ebe3b789ba8577160c0f3415185a22a22095c6271c71015e31382bb00ae0ba42fa862d0256015c0ed81510536001c3438d3100da01bc6df8bc91e9104ae14d81510c662fec36b8627025505c65e7822882572f9c5c7405782a2015c31d8627075d015e313829b057604540a88057075e04ac41888b7014601c40368f4902e234c25c3c243128f01b469842bb8c4e05445d08151057521260fc8848825718ec00380030256251a59ac45d0ccd1a1e88086d6875f2efc50f8f14857b0adc0fc906a8577287c07d8b7282a3015c5d1815105760af431384fb029e0ba400580070c462d6c7b0909b0c5a079c343910717923d942c18f4e857b189c31682bb02a22e8c02b905f0c460bac0058007180e441c82082bd163e0ebc5cc90d5179243448418c28875f0bac2c1907303cd0af65eb8c2917f601c45cc42779b8e441c6e1414f85d214a426c885f10ce)))) (q (q (ReplayFast.packedGroup 6 0x31e0ed80c71597149c17482088f3b0ba45c045cb8b962d0a0dcc1b90f392b061ea90ac809700840254ab18c5a2be2557c62d20f92a7e0108aca953b00a45f444298c6e10a24eec635160926563168bb0916b007445a47918d521e42486c62d1581241e3168ab08f2718dc557410b82162772125c00f01d60074032411988ba05cc4c940c78c4e2a7c01980c700b62b940148119092243b42bc836d0c660ba421c83d50c4605c4125806d070a197c8968559153a34da125d0ed07aa370c5a185990ab21a6c486824a870b14a484f89068233016c572802905d204646e0806d0bea34ca08cc2e902e2188c01983d500b609dc1298bc120ee20043fe87ff067e102c221909b063a2054115811f05420a1c138835f070a0ecc4e383a5044206142bc84dd03ce136c1ef879303fe265408c804083ff07fc0fe8bac8f271e4c3c7867684ef0ba46e1862d0ab209dc6e28529132e228445184432136129c3f784dd164a0a925a6c18515f70e94138445188a2166457d40c7822a016c5728031018e22dc599c499165f09a448148b79e8e0ba41ea81150536134c7a086231e8615642a883151e8a14a43b888b7145d031e2d18b4306ba031c0c24a9f965e2a7c3138f11004631f254fc2e9165e016c3138b4d004600a454f8c4d0c5a2d64644849121da0db42bc859902ce101428f84dd210e217c036833f221e30dc1148125012a2cca0b3c42702cd2d66174825320ee01b419f8841186d2d3631383d500b6320c8238b499b760ba459dc06d0bea34b259cc2e91e82094c83b806d067e21046964b33833205f2597c05b15c92c962bc833f03320612578c5790309114657d858f08a12bb63138f1095cb0f540064ac5804e003430e85d4957f0f4c82a42bd83b20af40ea45d59036247409b829d0ba92a9e17485f49543096c16f49658d4e2a823a7c7650e9d0a7631c802704c22594597829c943b005460b49cb8856194a4dac3d30ab1253e4e58313151608f40e94945841621fa135c62f123a009c4b2826b04262bc2490c62f15022ac421582150bca194c2b4854e916300bc60948af87aa27c2453c62f042a22ba191c0270c5e0c8a439c46d1205212610d801103ad0d06002800922290a7648e826104d627620dbc23d045219943318459140904ae1468986820f00a45e4405b801604ac083805b053a0d0459c8baf036e13ec311870720e2149426c885f208a40ec59289730c5242b45b6483181f63c1a1f3d11707cd1dce3b28666853b0d0402d887320e204ac0db8525167213ec26c885f208a041c14e83f8836f04040db473981f63bb21a0c10700b60d0439c877309f6002c06e81c3053603ec4a7482f81f63c123b9c05b0ee51ce6083805b00161ce4313862f220e44aa3ecc69b0c991ce639c805b22251ce639c8341020e13ec02d800b0c4e037489b905e8e73016c0958627105d0d06083805b0256002c89e862706822e4c532862f20ca31748838525131e41fc41f84f90e711d2e7de80fd1dd11cf60018ae48e7708f458a4737847a19ce3b286628ba30bac5ad455d9b7a2d3464244f59b822c74699434186820bac5a491371702210c1ef87e489ab11b42fd4411a16e0fda1f3d045207a0fd442481e0875f43b43a5868a8683189c083800b01ba2d64723432392ca098409b891d044e0d4c10989d085931494175820997022cb20a7c6a7184d016e02d84fb029e041c08a820914ba217c822832316ce104c43388730c4e188c585889b207a443c3ec834105922c521a0c1150fb20d0482b8f0d00de0f9a1a0c46d0a4e002c1a0903b00de0ebc39b897317c10d067e78fcd0de20bc44b986fd0ce63f2a191c14f00b613ec083829d16150b2611e892080b7082402d8ba50c4e30ac0378101128a287a02dc1070412002c02d90930c5e42b48838bce80b7041c21c814f041221cc83085270e660bc48a3880111421bc437e829d161626e44cd84f50ba2161c058805b07290a762368b4284130a6c0a785270c46082427d8b0b16ce297420784110826217c433909b0c4e443c44d84a706820bb437e86fb0542049419180b311621352104c14f0a4e188c439829b022a082431391471676205c45082ed10561bec150832306be0b2488688a709aa15842ae8b668413053c174914716b5053e095814f10e61cec14e81070c4e188c50e806f0e7a08223bcc1011f890a760808fbc829f041c095829d09f621cc3138623029e1de431780070006284460247799f1a3e2c29482ed136a1a9c3b284d9067e217c3a8889b0ef1053e3138873053a13ec095814f17150a7614d8115020e04ac00188731d0614a417686270c4638f474087650d4e20c414e473b82561cec083800b10e6188c50e8a0b8d4e168c4b98765141643b250ec1011f85269e11e88b28e77189c083812b0016001c001873b09f6168c87686230e0e269c294814f05da26d426c833f10be226c37e876f0eae186c3538c04934f4074492c7650d4e4304505473b820e04ac0058007000638f43838e830a520bb43118e810d4e1d9439d829d853a393c277907a9243002c1ac90e9049a02745e386f11ec121ce3838106867b087c19e47d9801618bc31091070d6a20c4794473b83b618bc8838c048e0f002c06e429d8dd21b8c15b8719054241d437d420997aa2872083c10704121c1c00380030c4e410414e91150e75) (q (ReplayFast.packedGroup 6 0x5fc08180070006026484f86130c0a183435e80bf0a9e30bc28b493d80021af2498c62d21c10ff61fe836e922b147c460c0290d79185e0099046879315e448843c5802641c21dfc62d21ed0ede35880aa83830f4449741bf87a24372084c6af0c6e422204cc1bb037a2454849909f0c0a185c5988613077e15340e08099078a06f430683b7037e016c49e83c9169e1454460831320fa308c176898312ba042451248c18c2e070402d8b3107aa156461043bf8c2e0efc0dd81bd126205fc21f88c09263185c59881c100ae24f2460cbf70c2d21ee50286628c2f00d430b41c190f62cc45fa81bb037a24c42bc817f02022f4400389c10132427c3098605038225b456e806d162625ec06689bf17e215341118bb30a4e23040b8496d932221ee49885790c2f0efc3098605038206ec0de86170c1a11ac43d87750006025a498c03512622b741df896d10f62bdc00186130c0a06ec30b877492db2b34498c93117ea183430b83bf00ea2cc423549318c1a185c1df896d00ea11ac269909f0c261814580897b17e215345fb80990a4e07040de843f131a01dc4984b0192da01b4589496d877e184c30281bb0c2e2b74566896d10f62bdc001877492db2b3456e84d312d92b3656e899188ba0efa410c01113210f265988bfe877f2b341df8035037606f413d817f0206016c60843bf959a0f140dd81bd077e0f241db803500de05fc053810300b62082566cacd17e606ec0de803500de05fc0538adc959b00d413d4a938ee228ba49ecbdd17a112ee3ac89428263136c093c3f509de1e1204cc0990892184c30281bb0c2e00d409380a70ee9049e01a80990892427c566806f04f62dba04cd09f02622dec0e081bb037a12ec5b783d501322b3401a806d21da2c044df893d08da124c598817f16c2001c066824d0ab2049a44cc263044d19c633887e481431aa48444099a13e12ec5b781c1037a02845b48099113112ee89584ba90a3104c1f044bba13e01c45808a9322262e0c25d843902622dec0e081bb019e03344ac846d049a09a421e8b7710a20d841c388b716fd2a4e1e991448977427c2bc858316e6040c549413182621aec1e283bf127a0b6a1d6c46d017104c684f81310975026600a80988263427c0e081bd075a04c456643ada13e0eb45b9806f16de2cc6081859f152516762ce891092fb103c0e743ada13e06ec0de83ad16ca2456080907e875b427c5ae909f166213f430686bb0c26134c28b82c3037a25f40e0891500ee0eb456651178d5a1c4a5aec62516b92dae1e9862d2159049e84f8b6b222e049c193514587aa00244ac512d86be01e2895c0072125445e84f8b7f16c20bac5b24127a13e049c83e8b7292b318140e081bb0c2e033c4ac80cca22700d41ae89c0a21b0b8c09f480390060792880c0fb15c92f7602d8bdc92b309a42514099838206f457b8959013143fe35983d721f52a4e0dd8a92a1f311541b750eb8d5e02aa864c3d501b942de35680aaa16707ec0f0509f81f6424e0dd81bd20fd30863118c20a11b10843c9507f806a05fa83ec5270a5e308a45dc02f0c7622ea83dc4310f29029e0e081bd014d21ee30b860d10f541d631b90dca0e30f548234959849241c422e8958a0e3185c30683d9087221ea3efc6ab0fbd41862f2854e83d7186c0f582b0a0ab3c2c0fb83a505bd413651d8068a08315cc3de4f0b83ea0a240fb4f098ad615c41b54293852603e2778cdcf1ba611d46e645c38aca170c1e74e35873e0e641d983b105c20b5c35582b48b8f007c09f4587897e101e23585c70cc50fb61f684070b0d317634d86290ca10dfe264846a852f134414b422586fe0892289c6ab05a2144a621c5c50a2d309e29484d8942f0dec50b450b8a162f3a1c8c391033d116e194845a94e31aac30e800b001229c258ac4fd058643e45fe4ae986522c5457490e88e870e1c3b88742823b1aac1594117822e047260ac5b90bc20f3a12ec25d041e07c2550c267154116ce2d985271e8920261ea8809026d252e4a584aa98270d3412f822a83af00640eb4c0d8d6e04141634bb195762ec2604c2d103a51d0e3a187af1109254e007888c920b00b448247cd8f9a254c18c4b6396c605f2406c80d1ef63dfc27e8e4c901b30244068e529813140427d8f9c980b11b44b74bed866604fa5f4c5510a9e159c16c4ac78d6e2b1a0f7c02b060207ba5f3c35704490a5e14b80f497c30d341ac82008a27144c1594bd58d52001c1b5800116b12f3e35482c697970a844089045151d2f260a68110978f1a6c33286610702170c0c64bc38d5214341b54bb78c3609ec16382830b822ec62b28950975b16e42b285dd079d2d665ac912297271cbc2bb814502820e841884b8b86520cbc3724b8186e20b5a5acd12113da0b1a5aac5df079d2d362f284a8941f448c1b78565141d1f8e21287e30c992d2622b836e9673147c38b4b05849a16b2556c287169922de31b831e906f22e4556479d9b2601b4682409381260e1617480c7847a05c2049cacb0c4e031c000809317f22d7c5a440938c4e016c0ed8093167222dc6dd8b430b460d743d680cb0309024e0638001012613ec316879d106d09de31681068127188c063800105d2016c1ea862d020e09dc0b88b0500da0e142bc827b012633f2582c3d500da391c2ac899516aa114469a427784ee366257cc0911431) (ReplayFast.packedGroup 6 0x2cc659882d8a0c30c9483082d8a2ff18b4192517d8bda032c571517b8992283a8bcc7f109720dd40735177881e11541b25175803200ac5125173803228928b8c02507c9122624d8488827300b431d8139110145be0fd8bbc95c31314570516d8c561c4a865c52509b1185600883d30c291ece86581e48d8f14943d983f90bf61b1c419516b88fe424a8b4c4cb0cc945961788b5482d721c422e824914aa12640b58664a2c70f5c86051618c4636ba8a2c6b52289457e28f8148a2bb000c00086370a7e456e141915586d6103448085df0b7229bc1e7445b901a07ec4a4437186e2116a8a9c5df097e0f3a8a8c5730461453e144914d87860ed44c8514b8bca283a1d5c013120e1cc41d58a810aca17042f28285079d4526210862d0a7e1abc19284050002001c05f871f0505451e1a090fa985b18ac616480f8542203c5e4412987a210c40098731025222328a2c359222b0acc88a82b492fb006427681d5056e07e45e489f309de25f238ac1cd0e2a20aa895c5ed017144660c2817f06ea2862570c0c315c1445e4c988710bbe117400b90f9050a44842b683b9079d4456194822b0452271c02148978c76225a51ec23d147a08a411381d9142a0a2453851138c6643648a1841f0a8e0f3a870c14b007d0a4e03f829301a90e6e0bf839b030504ee09d8184909b21342d088b306ba080c0c14c0d8452089c1a883471819436601682d8a13f0d744874c0d84ae0b7a3cbc797153e3032849c1cd0a5e20fc3d88bb489c70abc2718228a0ff0c0442c507d82020acc364804294631ad48aa8a3109fd296e1458a5aa0e30cac16f40f7899e011407b506b866e08823ccc60f0ad22204255478d8bbe12a2346c3a70401119628483650f1a18242fe83fb08ca44843cc80010026186c35986af04f62c4425282690c120fec2fe8b11094a41ac4b480f90d1a0ed4100506b819a1e2c4dd50558c4a3f0a821c1fb185f0bac5de478d8f1a0da234cc0bf211e02b400083390d321af24c2c63307a61882474c567079d234e1cb8984919f0ddc16f46cd8bc216920a0c009001617b42f28140806b00d43ef46c186720b7a35fc6bf119e1b0447446bf8d9a1afc4694c25885e448a611c00306dd308639583ce87370e6c0d847f18fe209d260dc4c7079d0236265808c8aef15dc19d8230982b18843a28a1a982317b44fb4a7186e20e6416f47af8c5e0c043558a710c411d0640a88630f5e0a8c26d86cd0e812ffe131822b0c6a27741cb88c897ef1a6c34548e592de244447290f897eb14141e7486d96861eb42d1835d10d92fce472827a94fb0bc42978122920b143453e4293898a0a4a414c5251051124e51b88f70a8200b44828493091e0da455d894a962f2c5c41548cb8ae613041e744ad919612b41ca4b8397063ca25f8c1a3027d1ba626f86e897d70ba41758e3297bb3af476385251d812f565d68eb497a3189470d4bbd857e41aa5dbc51f15ed2ece2b487d8891312241e74bb188ce44825d6c6271dc92e0e3118f1e96ff3d341618e3e929325247998f550a023902162c2c51a012dee74582bf1f992dde215879296e7189c7b34b6f877a0f0c16d4b698c7627f448085df079d1c7e2ef85b90a0a278c1e788e50e3d06f60a081490ae206f25b2c025034605025b1c0250c092bf60168afc96c318b45aec02d079622742a0890d0bbe24042c683ce96b30ba45aac1e521b60492325c30d0a92192a344c34716c5192e31b89fd110200bc0fb88970c96445c34487108b6f204442f85b68ce3287c572429f85d60a7a26ac5250006204440b9045213619c2108d0a9110613bc26a420d841a084416f4b4f885a0dba598c5e506de12fc5074b138d52143456e40658856008c0324b0188262d9a56ecadd06d52bde86781e095d30014310451386e20b7a01ac0350a2529c601a8a7095bb00d45ac4acd806a306a550c0351541283e01a8a0e8b8700d42e14a9f806a2ec24a8c03512a129f601a8bd4946f00d45db4a31806a2ba2516c035182928ae01a8bac88b700d422d4905806a24124a5c0351295289e01a905482cf00d40b34451806a11421a0c035068111a601a8468944b00d488a4a23806a410a510c03521b1287e01a8a1e940b00d461249a3806a268a4f6c0351779278e01a8bea87b700d41ed4247806a091a489c0351225256e01a895a83db00d40f64555806a15524f0c0351445276601a8a7c8db300d436c49d1806a27b24e0c035144d264601a89d8931b00d45104985806a27424c1c035146125ee01a8a3692db00d44f1495d806a28aa4acc03513c1246601a8a2c919300d44644043806a010a045c0350115239601a88e489c700d42714619806a18621e7c035079d0b7e01a82de91e711341b6486588aa0004003896f22320dba3afc4550ebd211e249896e90171bc487984d88fdf1fbc44a86f08253229c54f8129065a202a046c08d1231184e00c81d503ae2194891865d0ca2195c315856f0dbe0cd4118460d8356211a0f4c0f503d22612302c1a30cd20ff60a081bd865a05a20ddc03501fe004c211854105ce0c9430d83fd2246227447984bf0a0a2d52053c46d161d02661e889c8807318e486e4035837606f401a817f0132029c302800704f6256401c40998132119c306809908aa00e2306c0350132244430281bb037a00d40bf800712b118160dd81bd006a))) (q (q (ReplayFast.packedGroup 6 0x2fec73b40c1807e217c293910f00b6134c0a6812301ca13dc2798155101a016c00581011ece0bb4060415590be443c293814d024604841c781b3208a016c1fb82e907f2105424085d9033e455c0aa40e590be443c0a6812302420e3c0d9904510ba1f2c0878bc9063603941fb82e907f2105c20a84810bb2067c0fe9157031605561f5810117a5039600581011ece0b0c1768f7f018315647c0403f90be411401f8b0e80e7001c13480cd011a089a01fc52710be443c1ff800708da01cc0aa806f00e211bc2398279049e05340918121071e067c3f587ed22ae439c8b380c1081e27cc01f828101c903060a6885d0f96001c001912306de13bc0878bc9036a0c6c1b3818f0bee030413980cf23d604046da82bf1b9109ce139803323d9093e72a824f1b1909e642f9045000e000c1fb840f0312448c17482e505de13bc0fe90632122093e13480d483fb21743e5885f207a443c1ff814d021e2f240da812106ce067c3f5915721ce063c2fb80c103fa078413c803c82ab01cc236852710be443c822815507ee10540c482ef0902093c0a681210bb2230a240d03d221e02cc05a812100760782127c85f0a4e41141fb818905d2103c0198c32831340f488781230076078a0aac46d0a4e001c0aa8e511caa220c67f806d16be36320aac85f221e0ffc0a6812302421764059815509021054259803e82ab0e3c42d407388da217c822852710ba1f2c0198003207611fc23d8471160e103c89184ef02aa01cc0c48bc9057e43e482b418980060dbc0038e5103123632039c85f207a001c0fd81e303c23074174824d049e03540398d9d1b2a2fec6c7407390ba1f2c42f83ff029a043c01e807701ca01cc3e0415590be4114583840f0a4e40ec887880702aa2d240a6812302420bbc0cf80730fd52d260018b8d1c7e2d2467e4b8d80662e34619c00306de001c8488ba5031303540678b49089a20ea0aac00310be4114583840f224613bc1b784170a4e426c019800700ea05540c48b8d2122033c5d28ba7889a262a5c6c867094e217c81e8003186506265e28c2a82ab217c42e87cb221e0ffc0a6810f179206d40918a7d00ee06240c582b706360ba4177803d03f207f40eb8155174e2e6c5fd8b8c900f000c89184ef10ba1f2c42f83ff23de36346748db5029a043c5e48077100e00f28f7c00306de21743e5885f07fe00cc00380d5019e0a2c265808d01f22d24728897d1e2533a6003800323de2d24674917319cd47be6de91731b9d47b6265879501f147ae60b8ce8a3d3016c73951e7851624ac13851e58c66146a8f1c5e50bce1a4a31ec7650c7912c667382bf19d512b625684b08d1717942f3868aa3630b0c8d85169898612a2268c4d122d147860388f4aa3bf189480951dd8c4a3e523bfc0cf09421dfa29ac535079d476e7ad86231e69276610f89d8a3b3372c3138db480b3302c7e180591e41475e79591d58c4e3ee28e9cd2305d235628d8c2bf1eb52d5e24c8b42858b46c45ab82c51a5147467e285271fad473e79f86271fcd47360fc8bbca397442c7ab4bdd97ba472c7c685271f3d472e294852f1f0d472678082eb1da1471e277814e9817302c15f82c11d01302e6058e3ca38b3b2c8e1c6271d4d4706312902ca217189c7ff4b818c4a400a3bfc48d079d18f61d383990ea1165e11b82de88d71d542f0875086a7165c876434f8c0e183c235414f8d4e1d940a786e3066a0d3c1bc823705be0d4c3a8822b074e010a289c5bb0bba0f3a1a7c7730eca198c26486a70dc60d3c885869b0e5630642dd83ce869f1d9433186a70dc6053c19a86a30a26178431e8751069e46da31ec63d000a1d9433186a70dc6053c19a86470d46075428985e117021d42289c74f118a1dfc28941cf839e0b5a8dfc6271db546f675786271dbd18f63b286630d4e1b8c31e9106a37746148dcc595079d41f61ab85ad20fa08a2184c02d12010bf618482fd05bd46de16682cf05bd46d60078abea367115487c856d224146c614d8b5705860b0467e514b800e000c8a5832497f31abc1414865820e21944798911021a25bc3af8bf90b72252a3aec01510fe1cf43ae8a54a35f01bc68a51ada35a3a940028a3ca35b0f448d5c6271d7546a608086b106ae44528d3c269044e023406848238052208a8d2c3d3005e015c00651a3877608fc60651a1805e18ec0f94613843610c43094aaf85d6078a34cc62d0842193455787270ade1a6225ec52f05e212f28cfc4c70ae610da8c0c4212301275e3138d28924f0f5c493478f87ae21341ae87ad001a061406283a513ad14067aa82c31e49102671484091c6513e627c8e311dc613ec77f44f989f238b42808ede8baf3acc75382c31c4113e627e84f91c4d16c607d81448813149471643f197d638921f7c78f0bae0fc2040c5b10ab60fbc204808096df2dbc0e9519d9c823a4c1608e6296af34d45ab8d5695f30dec57c4bb38ace2eca8cdc6010c1e15328ccc44d079d465e00085df0bc603528cac96b0289464e14a82208e9f1a9c3a7519188fe2c2a8c7c50d179d2fde3148bf691e7120c479518d821a244c243896ea3171c4c387839d2141462678581f7151629c28c3c1050a8200b40de89b2a30b0a0c16387498a76142628483ce8dd31aa43a486e88c831904331455f8c361b9a0abc55f02ad202e294880aa307121c1b65181864a) (ReplayFast.packedGroup 6 0x119413e51f797e60db2347c61b0d1d46e628291b3883e0d92852c8f3236619c424790a487fb0ff40a443e3820647c426383e3083e46e41b451e5805a0c948f2861b0f1a22728fac0ff004a06f25fac5c117e947ce00c8a3c80bb009402e51f18b7617041b4488f8026223a8f7c5050ce1147614183690d521472446c0131119300e174880e89db300c27651eda07a1bc28f5c457020644621fdd1eb0a7614c48a9848307f61d241b251eb8a7614c48a991b391e619c413e519d802e2b928ccc01515c9342e0818d0aa31317241cd51819142110c85351678c12183c28b915d883a448c1b28001097e1d828acc5a301c514d62a28534a2a7114c8cc513994420db287ccfbb0ee23ed2873c62d109542d63af88f314562442852c465079d21a64348364a12316a41f643cd894e20aa145c27506c6033c14583cca0c700b43ad890d13c5415e29b83ce9e1708f42764b4f88be2d3a60cc89d0a82186c8a14901a14e42d43b6453f8c5a240460c8324883318e44d0853f08320daa685c59f146d33a62c790ec9867246c1144c2d89b642941f046718b2619c260dc459089e0f3a0b3c51f02cd201617888050de1305e1788c1d100b201437e4bffa1c63dea0b3c1670809124686c91430a8e306a1d7c49112062fdc34d8bff182e1a341d789849833109c1e74c1789222fdc5ff83d521da0db487781670dfe09e25ffc4910bc243b25e9c7291767087c54b4ba5840a081c16f4b8d884209b21dcc4552366244489083b9231a145a5b4c57102891b0614786c096cb0d3416f4b638d760b0c8ce4b5f9f06160c7bd404384b209940218a7104510d1612b834505bd2d562f280ce883300bc20c4b49868a2cc646e82de8f07093441f878304552be657c8182958f147c33449dd8606266400489dc95770e0c0c14a9d88ee013a530c10307b528b62928b2c93a7149c09249c3801e2b92306c60d0561233e1cc88ce92eb009406a495787a644e2469c23f045103e6199816880a3014426780f891870cac1988ac6816b159c2a640b181622d5405a899a816302c442180b307f102c686880b103c90bd617a82de8d9b1e2c0be81850b7e1b32427c8f7109e09ea452c5250c0521be55d856d10b7125c1e7406b85d6079403590b08d3f1a7c09b846d067e1c52427c459079d213654c88238c463d5240ecbb51142226c403c4430b6f16dc09147f3883e14c419247ed85d20bb478d47eb88ae29823edc495079d1f665f4840c8f832a943dfc56b11691e6607d8ee48f1f13f484e408585d202123c4c29101991d7651c822e8d3f43b44358179026d19c62c483ce8c931c841b3871307461f6a306d189056917de34f89c28bdf08bc35682548bcf15b451645d98246436c0f245cb861a207220cc5b914de1062266c7210c56261c32984cd086d108e427842316610a4e0128292892703fc24945bd8b421e3a2d9c5730f3112ce07d8b62896318043064481822a16ca1d7c61b075d11ce2e587ac88532b445ff4419805e2da220bc3d5136102a631780a8882b18a45d943ff87aa1d721f5c10122b10e3e001884c86cf1a94616431b8c5e1e22177c0fb16c90b964f086708377008c0dd42818c661efa13cc6290fb10976317825c84e70d144fd404b8022012a072c63501c909b624f8822849f1abc8ae41ff8b76454a0fec5bd12ad06d6317886e836717bc452419f8c6e2a720c7c0230851042e08589d2831707ec0ff41898d4e30620bbc7210d4a1b8c1be903e82ab1c4c2f3870e82431e54233824910fe192433240d784ae2372060c9e1143e0032053c007000602963169180810b0bb47c04073a33628aa01fd04503120fda01ec85f0a4e443c01e8199024a04840a680a7007e01cc042806f01820ba40528e5081832e94052c17721d9021667f82e902023402039c85f221e149c01e8199024a0b8c039862f103501ce317885f208a016c293803d221e0664090814d014e00fc583840f014a01cc6c8403f80b6217c293910f007a06640928121010a00fc0a68e4d05d2040472e408590be443c293803d033204840a6812505c6411402d808500e636441368e73207621c4737408590be00fe293904507ee103c3ca403d8a4e217c8228085007e18bc060803f014e00f406b87950181035e001836f0066001c05280d5019e132c41d40a58006448c27780e5014a01b48c88d0a814b000c671806f21f2365201ec85f0a4e21743e5910f07fe001c001814d024604841718419081e448c3ca84ef021e2f2431781f503f200f406b80a500ee033c08091730961029e42f9045014d039600389dd04c622640f9878911a608aa060c85f208a029c01f80c110be443c293814d02460b8c003862f224a07d4785821304be30a416f40c180b601cc4358d9080e70fcc02d80a300e201b4737892d1a0500fe293885f208a021401f885f208a149c81e803300b6001c03980c107ee062417482f107f2120423681010fe63ee431580d5019e09340f081f903f6194478f887f12d1030642f90450a4e016c72680c11ef2029c1b640c190ce129c42f904500b6000c0378071207634f46e58f7d0202305c4878f671e1e0cfc4ba4073807e149c42f90450066016c0608071207603946e580731ef90396822803307ee062417481011f6a01cc3f940c1807e217c822852700b603047268e6f07ee062417482f11cba)) (q (ReplayFast.packedGroup 6 0x189490f531180e221e4987c06f19d548be3128de4955b0d743d68aad116520b61e8922e88d71d94353835d0f5a11ac3a8838f04a918f60c8928e87170d741c545bd8c4a3f6a1c7c6a70c7904ee1eb85a1105a0e3c1ae85bd027600326a8c86d1aa228c46ef4d5190da28c443c8d5098a3149c058467d88ce1e6c1218c5121ee19f43324b4196823072986c4ef15294c2e26a8818a613037480a528d90da4bd2808c2eb251a2aba77ac6250c4e3fd25b0d01116c23bd2983c1bd06d54c163128ee2a6074344980c4a700d54bfe29782f11335011612184670f2a011404d50f3a1e6307297ec6251d254bee3128ccca5f3189477b514f85d617d23becc5d04f2453c19c89e905be2a843be89ba854f18ac15344b58c4e3fc2040c4b501014bde0078a81120e01942f280f109514bd63138deca5e718946ff52f18d5a18dc87b52ef8c4a3f32976c6251fe94bae9638f2e89d31ec427450a588aa4292048c27501221fc25cec05b17392a465488db8a5d3188c7ad52e7a5920afc2f952e585d2149c193486d8b462b641ae87ad1166197c43683a70ea54b8e3138ddaa5c303ec91752df88aa2b6296ecd5d00da37aa96dcddb25b301b46a652d79462377296ac9e905be1b6446e522f802648ba81cd15320714b4e1d7802d1d614b466dd83af1b814b3e69683af1a654b36011801f1d554b2e06e8f2aa593426c86b8525118d4b1e3118f42a58b3cac2ac8bdea58703ac03152c185e214bc82b4f019dfe156478052bf99aa156466b52bd8d4212aa95dcdaf0ab236c295cc6271f654aae31392aa82631154488896f0af211b409852b7922225bc2bc92b588da42f2959cd590ab2355a958ce990ab23a6a957c5d1255b435c84d866ea55718947fe466fa19619bc3f252a989de1cc2953c6f11fad4a968f38226a54718b443252a18c4a359294fc6270c4a37ca94ec01307714a6e8c6814e97e7004c472486f88aa02ba154c86f0552005c22b8bf3110521be15490a911060a144374353891e0d4a94cc62708aa3f9a94bc6271fd94a5631386251fd54a4e6f7929180da35824e1c02313854a3e3128fd4a51b41b4348528b8c4a40ca944c625202d4a1e00f89c2a50b09a4113528385e21bc43ff84e58c36218c2725081a1021f0c5ba528181fe45c25d8c017176149fe1298386a4732d2491c83188a431484151527d803e1f1a93dcb2703c949e6421903a933b098c48189bb146a26721a2c34509c5083612f820ca4ef00bc3d487630eb6130c2f28a23095149d601780a70c1949ce01383e4a4e3233c937c69b0cc549b629489f89193009c130881b13d6271c464513385c644ca4d2c6ad0c4200244f480d7104a0b7c17e89a48bab1754935c02b04c2297c4f588c8a4d311b420784e8a4cf435c0e65265891212424e5c215139510961e78425243129e653c88dca4c70f444d85261952a143c552525f802e2afa92ed0d72075496e014875a856b1ac48c582b4a29b147c4fc45f795420b7c8a685f6a4b30afc1505257843e01821f3c36107cd495636890f6a11f1b4431047a9815a423c34c87a8a4a711d402744238026008c2114af78a4a2bda3d2cc5d0f4a09e2928c5250c89127e24f8b2ea49f11b4597524d8f160352925c24d03f226ec54b876f0e321be2070c54101c10e4e1c987fca43300a490c8324a4932ea41fc4c518486314442052358a524602610c85d0f962f2242cc2b7246a2972107c7210d4a18e4017876318421f8c4128545041e216448981768c8b005c2338644a0b7416c41f5181a302265a610c02f0eb61d8c2f284210c7602b432984c31842491e489846388c60d9242cc63905fa0b7c4d488588c1b1ac4181860ca48b08542158c5ca48714944c7504198ba410454b41cb8a4e0ba40e552418a4e0ba4834523f8c5648f61e8831ea47714a417890a721b7436c60e5239808608aa5a4c1ed069a2d228c9c6532326193291bc8f910bd48d6277903ea46726545f1523185d6031a1d1c72107460d9a916c6af245948be00f800ca45b0f5c2964bcb85da2f2a8aac17705ae40fa47cd045207a0fdc47c81e28a27053453e445f88be144a070c6a901fe00b48aa80e0a433486416c522b8d6e04ba1d1c71307461f7418744198d5e106206dd03b08ea036a4f9c30d114d13a613c8bf70e3213a22c5c58b0a151f5e0f188010816110c4f987d7214d018e2b8856d00c548a626f8b02a44f150407f8368a44b167c1b4522385d60ba477c522185e202c290fc6271f6d23a62ee88e8a43b189c6f54b938356033a391c5690e462e4a63dc1fb18f5486e34d84aa98032a140c243f197d630041f852198a62278a90bcb5f1ef1485679092138c4e3eba908c2e920ad433e2f58196a0af433c0f144a58bca415c252520f8c4e3ec2906c6251ccd482e1dc88e4a41318947f04bf98d5e0b1c54f8bf8a40f18d40cd41898e9e17ac0c452058a52001c822910f207a0fe423687ee8a131b2c3678142883b00b407f854107960b9c60c861b083a178c284836aa407150407f802d07f924f649e87b892c325bc0658961077148062a481488fb712143ed4791898625ba045c50d0f22022c1b251ff802e027a50dd08b1222286c33251fd885a0d9242dc48710b546e6332866114370e0450d50a5a37242928fdc01711c903ce07984c512dd47e61b6827b0bbe1214489427d8b12) (ReplayFast.packedGroup 6 0x157e8738056832310cc00580dd09ee023406f81910e7203ec1ae87ad121e09342af82bf26161a443a88f048d231eb412684d30016037423a92e50c4a01cc418455f8016037414d8beb0d222d6c3128a110abe435c9588b7b08ea2c3a39cc19109ee10cc02d84d30016037404680df06ba1eb4487824d0c4a1ce423a807320051ce602d92e512c61e620c8c4f709a610cc06f8191014e1d2c15f87ad049a18943a880730e711d2e2198191014e002c06e913d1d060d743d68529049a4a0c3128a111d01064627b843300b6002c04680fb0f5a09343a582bf0c4a06443a8c2e924f5064676d81911dc51d2e43c864380de340a31ed2c3154913de04684330016037c27b80dd0c8618f45bc810306ba2bac7eb890f100214bc92e8fd28c7b190c27b84330016040c31e8fbe8c87040421944f7811a10cc00580df01ba190c27b874b0a4e04041ae87ad121e093490f8af70e6213bc2fd880b08ea3f723a5c4f70c8610cc00580dd02021eb4126921f014e2f643bc8fc309fa202a27bc643086604043128b6c86b3103c986408d8866002c06f886d0c8603741ac91c109ee001c00182eb1dea029c8ef8b5b02e2435c221874b0a5e07345478a7d024a11b4207814b0332308c06a80cf011a0994033821f25a91d2e3128b9089ef002c06e91c100060bac77a80a723be4ab45ad4359886621b432183590c4a3f34082902486b3002c06e91c115ce029c3a585250c4a002c7e680fd215a0d6487484f71ded1d2e0058fbd0ea21d2a573c05b00163ec45d58751a15a0d64874852909ed190e219800b12e64a322afd30b226e0adc277855f0c862a5227bc24d250510ce06f813b23da10cc57383d101ba1d4427b92fd0c4a3354821903489ef2b9c1e880dd01be0d7448787ad10da47b42198751049a28c48b6887918522a1c27b86910c4a3a640fd8bbd00de474e17591d29d3333748698cda8d230fc40f288010ffe435c40a86911c623a643e18e9e89ef037c1ae88b308662b9c1e880dd02761d445e8887918522a1c27b8625203a330c77681fb24752f46014862d08422f443d490610cba29bc1b2516da0ca189466690432059434e23a896295cf037c3a88ae70c4e189443c88c580de35923a8c13b00e5179e86981c880e71a9c09787ad04ca0d74487887918521d940a788c525aa11ac5438b8b00e61cb48b64433a3da037c1ae813b0f5a21b427990950866179c95580df09e61eb4126835d121e4a543138625200611d443c8c2925ca2a1c77145e7886613cc77a44338d4e0d743b2814f118a46d43a884330bcd47b63d6824d01be0d74487813b146221b48f683d109e6037495392ef241a4a3c57bc62519523f6c57b8fdea41b04ec518928f07a203742798a31241a18946548fc31fbe07ec5e8923b1da94a9e1e8928d81ba11aa57bc1fb08ea2bda8f6c86d0c4e28c47d8806f10f235328dac7ad04ca0d7448792d508d6087c153516583460bbc34481590db1425654091b501961a2460044258c5a14ec2125069a5f607ec5de82e925f141963128e8aa0231fc42e291789aeb0ba45de47d783f60ba43eb4bd180520f9421083d10346418c2c891190fe217141b2428b83460a2a5c0c1c703c52dde2e08514961b357468c8b771acd2b9e4368ef491e3189468646178c4a3a6227bc6251d0113ce1e8861688df0bac295443b8c4e2e021f7c02907db005c052439582b2495a06fc3ed08fa03ec08081030016037c6f08d971b5a0afc17487ad01ba09347098b270de1037e23e805b07da21b407d800b000e000c06f8395014a10ec6c988f115cd0e566c88da7057e0ba43d682a101ba093440891ed1be9037e02d80fb0202002c00380031b4a363c84a8b0d1bb602943d692d701ba09342938de722ca2014178880b072a0c9c27984f701be11bc1f74b7b8016037483243ed90f20fb2575c7ad01ba093495343ed90da11f41f6810316f50fb6436847d15d62f440038003014a0fb46a8c07100da35aa5e8c10121a92bae436847d02062bac5bdc07100da35d2575c05b157301c42d0c06d1abd13963ca84670b4111f655c847d251a3544436843b09ca01bc09d887919e1139609d8e0488770f4443684e5087601bc06e887919ed10ee175852500de10040fd81c715d64aa4834440183c6415c400843b08012bae43c8c3489cb0d743d680dd049a382c175852503ca18943ff8e0909ca441a55ccd51251a11f41e88ab915ce18b4884910717a12b9e85b8e00957323c41e88ab91b2607ec0c890111b352ae662583ab1b2523c617582bf0542204481e93188b4310b4478447d90da35449468ab907da11f403883d110da076c06e85a1204d11f603882eb26320bac3ff881505420afc98a43ed87da01c41e880dd00da21e46bd43ed8e6614940388b7b21ae426c03687e502ca19bc86584dd095e11f400b855b0b522bac57383ec96f70bac4009318957301c46a8928d07a221b455c93090c5a4bc41e8910723812ae61e8829b263a1ffc40a881915720afc73d862d220e2dea98ec2eb2633079412687aca51b4a34313887926324c6e0378ceca51b4a3498cc87900e24c62578c19915e14c66436931780da189c6af4c5185d2314298ac1db1d0e16862d090c315591df6207877ca623189c73852e187a24b826a8ca3126223542989c0711bc127463b283670e9e26244e88660a43f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c1cd41098212045a160c0ff15c9042616081090206100a2b8c13515f9100e1a18d0b15ca00b4584434384a604541749077067e167c05c8185091e2b8c11541098212342c84486a906850426787810302122cfc754410984a62f043fe831d02123ce41d6838685833c7408182c1167e3ada160cbc10ffe20542cf888713423d94415833f1866060a050c1030141045e09a88ba8143189c4188d0b15ca00b408b862501423b8a08bc83115ca167c4d08add005a0c54685888721da422447b8403091e1aa44b18369073615c416e891b044e45f408b82c1057e39d259fc02d15c92c2684486a915f92b764188103005e2b92418c10310612a4659f8fb0906304144188a911365227631381050c5a2272548c10510624bd40829316906320c408283d315223c8c7898aa715ba3ab2548c105241e2a44082862707a63b7456ec02d00192a4641881050c4e2a9c7bc49b39a5e01b46de494181c205ba461c627113b3b7407092ec906300bc413471f9e463c4c5e08f4a8a8337b43138dbc88f3373c0468dbc883b0b0c78c43cb9c6e0b0472b43198a82241a173c2811061080e3dc865d0f51041610189cf0209080e10186af00e21c7c31b8b5d08f201bc50e8ce4840701bc38f807108f2080c21c82e715ea11e41e980ff005a003400c83ca85cf36c46728da5002a08ec17582bc820b041423c8439113a06ec173803505a2004420e8318913b01c410184790d6e1c7c44e83bf1b4d227608281db0c4636bc3ef82d106320e5c18b88c3047a30221e5c0710e3e18cc42589850d520f2c8b08da68e3f22744e7820303b6045438f489d840601c423c838500de2874675441d8d6e22740bc918685cf041435b8541005a26cc56b89410ada2db417341bb805a03fc2a0801903760f8c30d8283083a2b722c3c23d143a161c52049058d361ea2140c6a90c5a0a023f9c3d30d5243ba140c9050fe60a0223cc62d08f124f60378ce688f324f41e9819a872711e4129839321bd0f2e1e5890d01fe15041e9869b091247c44768bc70cc20e0460a9226927b2a4403888bb07f624f257ecafd0c4e4c1257eceb30c463aa2573d21f17052b5617886f124963072548c69b0d32253e03888bba53e2a421f1c3cb07c62bf23e6c6251fbd14fe30385ff0a6214fa3ccc7a9017e126c34e874889371ea434e849a85030a04573471f8d6e1f3220ec71f0a0a10741fe42318f323cea101c43904062c240f9c6150c5a0f4c105802f1176289412781f30ac6253a0f9c02f0c5a07cc56a8230939f1abc4e749d590ea188c7b842318f0e0f2c070920304622754341864e929f00bc45d862d0416253a5d5c9e115630064052461595621852584c20300de01c4584428b804a0a2a5b6c54123c91926315864887f70fec5b64b9d8c7649d25b1c29b16c52e468fb836e9437115450d449389263062022c00f00892dee5ce8ba0934b18bc4d24b79805a48023d4c62d0f5121a6226886881e747ec07947498a0a1d225bac59f23d5277e26189de8b6717fc2d942a9802e0aa2306c6390c192d062dc922888a70f5c903427d88a609f20b5c3ff02d52bae7e686a51f9d2b9e0818aea884b080c316802902062b9c354850b22b614c42124ae794fa0d0c78742038872080c5738b4116db452431688310f5214ec5944b4184062b9c49e48318c5a24144184b29965200048b4875a965310848bd87b8927b10840538439097f24c449e84bf18221e343ca911895cf080c34d8699814e452431686990f52241435487bb15d5126e35e8931127a000424d8bf5017d272e8d58ea48fc7210469d420384061f8a405c6271e391f8e03891d8840710e40178ad504064524405876308421d6c3dd84890e92118a3dec62d13951e66312900a840718b421c83d70406188420cc10308322b54017862d0f31080e01783d702060034511862d0a82450c184878709521e3460681a702fe080c91347998d521ef43f189cb07ae040c00687990a762b9a3ccc3cf0f32006a593c62d0fc518662a0861922850b86170837904512bde475907d073e16b23e6c35711d6271c3e64aeba37616348c2461986122baa1f1c02d0a8206ec3f983e3240617b430c4af58a8218b418483cb005a1af407f8aeb8f1a1474254480b805e18ec40547bd84621ef410988968a17040c28544658b1a040c8c4846495cf165428e4a7d8c4e28463128f7e92c70f3c081858d06d217141cd450b8b1a142a30cc6190b1a1192418c6bd0eb6143429d915d0951202e3b1875b0a7629b44fb84a90986022c3d44799820617f40ca858d07351d868a28d288ea30bac29780b086b30d6452e474b88ce1e54890840f09de229231ec48b0ec116de00380030c79157e41f90450faa16da06fc55f01bd04ee081813a8e7313bc59446859a9a068464f455f987e45c465744f78a4e0ba423a903b242220fc0e38af4895b14a460b84ad168110ce3fb881703921a14151419185162fa206fcd1b034231c2046c4330016037427b829b032202345ba810301f61eb415f91c9049a49ea046c55f032210cc00580dd09ee023406f82e906ba1eb4487824d03ca200459390d7057e4204842455f832210cc00580dd09ee157c053873905d2040c3d690191cfa093437882bf164d1ce60538c0e8abf064427b843302061eb41268691057e1d445ca855f181d1a4673e80571ce1) (q (ReplayFast.packedGroup 6 0x2a0483085e50c1e15a42b5864d116a1a6c25446c5857e206234cd14f1e710c6631e861507a618b488489070a3e18b405081db063202341e98f3905d6441c79b852b1c7518f6050869900ae18f401183d30f8e0034008806f0c4e349a34cc63d0d32063c01183d3120e10ac2a4807100de372c69e869d954a1f1a34cc62d0c7a1a6430a8f0e8d3339340508f7b07a60afc483851f0d322d7c26e886700de129c69e82a10f8a021475d4699a20e2842346c4fb1c8d18f602a8619920e229c38187bc8357028402e840d019e06ac5f445bb80e201bc678453f833a030202ac0550a7d168616f825f14bd15c62dd85bf17b50156483842b1502015445345638c4e3c922a0d09923923b0229fc0a1120e10ac54092451242229c10a81b502664bdc82643199ef6023479940c18c46189c7a640a18142030418c890d0346480a232c1a304ea0bbc3348159009a0c441cf807e884b0bbc334841d865a271c1884319863203064e7922b0181100e3138f4e870b34f415ec06f1ef10ac616682b084070bc48c041f38c4e3c620b1c7711009030e3138f1280ab08540da8055018504d669386271a7903060508029018204d40b181f315623ee20f9c3d30c463f7c316819a82c704d405080291562028409a88b1062a100c01480c1093e287410186150c5a14fc4258163057a07cc7e58ecf194639847e882f108c907ce30a83d3014200a429f81630c5a212c1c28ecb033607ca1c2c0a1093e0f4c17883850336188c1f1c06f1aad0e1672e8c9f21f21072101cf670c5a275209ac0c1070a080c09a438584060e1209acf1f0c4604d47944385818204d490f42c1805218ec17340c187a60b0421283e3070a030400c8ee50c4604d478343e3840604d457e82c1080604d41f191c11e9d0f8e21281350806080c17485f500de0f8a29dc2e902e1109616080a107a6109445880c100323e043118b088a6301bc6a44425814222c42018203058210947cb44bf8c4a3ea2160c2c1246212fa160c2c10142080c31683d311623aec0cd90c6897f0b04101857085cf09848a0881a8583080c17682e7018e0bb4201862d07a6066c2fa83e300de0b040b7c16f1e610f8e1a192a109250d0e31186271a690b9e17680a1093e100c10180290a7e18b41e983e30c2a22c44258163062a0af41738623068628740cd849b80de351a173c2e71c9a107464943e38142127c101862d00520f4c42582bd1162066c18a82ed08060f2c16e842507c6280a249cd2b00de3cc223ec9030d1a2fda232c771083b05344af4203814200a4316820287970f2c15f841c8407041421082030d79100e13b80a087c73e4c3b88f9885cf3df43b88f82857b2e3c867840c840748643a4846283e7188c76a41bb9b0e01bc8174105805218f2061c0c300d103863b88b168143038424980e10142167c4438d0b020602e447b848f073617241e789e10a6229bc91240e1a456038408281bb1c16452407081050376382c31b83d307c637b20ddc0e1020a377c05086ed080606ec6d582ed01c20414050801903e60b9c6e782030579100e08280e11bda0f4c31683e38c46066c70440e181c22eac05040e181c2028450e869b13c208f452087bb080d038631683d30ac6100c08283f308ca03845b086a90c4640aa070c46508060f8c916862d020a3be4070862320590f8e1f182530936119431680a1020a0f4c23e82eb21be1ff43ff831d0f620e1c4cb846d0a3e2784206449b88ca100c873862d020a3bec07090cc88cb100c0828af51db9100e31683d30ac60f8c050862d020a0f4c201846508fb188c0cd8fcc88cb041405083e3080618b41e982e9149a188c036819b1af1100e7d882e9149a16821fdc6231f990f8e08280a103e63de41a1c623026a3e52140c017049f01b469740a18142429405091490c5a0f8c127869905021e6424d869d000214c429d83cf08ca1d6a127c0a10842029c1fd84be822f22044fe848f12d9028691580a08167167c3cb40a1820a02841d78a9101420ebc082854101420ebc3198105022e02cc75689411e61045e05083af020a02cc5118f1305d2042603685f51a5d02ce08280a1075e1fcc77a40a1821202cc05080030002041408b8f4b049e124c758424f820a3d2c08a859f110e342c4ae88f7091e258a08bc0b30c4e189409a90028167045c05080b3049e2b741278003020a3ab43168618849f000c20183430806093c1e9847d1e363ce431d86230c421aa47b0447d85da11f478786231a163c643548ae888fb000c1ed847d0ee2000431d895912ba4224126846d0d5219ec59a888b110a129c3d8806d05421be43628d3488fb3cec31181351ec5100e0828f310c4604d47a640b381662b7444e40b38806094c050800308fa076c127811517820ba418a87fd00da0c74313883120ee0cfc0b8822b050e09c41d283a70166230e2fa8d6681671dc41c380b3135d100e461840315bb15c4249c59f0925230e20181050832041431d88c2880704142018add08312c2609a8fa895bb0f4c31386251efe2686685819a92c70e6c2e4894b079e14c41b444198c4e3de2201c4030c76045420c90889063189c31281352015100e31d810507a60b060cd8ef481430284084c13515cd028656e883121ce02840848f1708063ac496982c08807040c1f992d105d204540b8806d259e167c44380b9012a) (ReplayFast.packedGroup 6 0xd9248ec2ed23011f1629289968f733cac95b8f248f4f0ba458385270abd1e86390918a8deb06f41b245a788fe094c1f4455788fe49fa0b2c47f02c909f6001920a8117115413e808a8a070d5c42043c187822102219c4fb1149102e5508b30878311744c9824303fb07f433342b1a35234da149c2f90561022e045896e831f20ec02e415390b6306c1b640bf817e04f404681530c2a063c0fd807100de0a4c00080290f72119c67b429380de029c35e83e50a3e362468789f9057e426c219418f814e10e40c7807100de316c92f8c46817f04f4175808d02a61854038829303f62abc5de880100de426c1e08001005200b405f84ef184e44fc6d943c1814e1af41f2851f13f23442149c615027a01c41758153011a10e40c7806f0526000401487b908ce30d2149c0a70d7a02941f2851f189230d45e68b8d0f4104f6149813d02a60f0401480711bad0f0605280170a6104f60a9802f014a005c3b1862d052610e414d818f00e204f401780a5002e0ae60378cf68527054c30a8293000200bc014802d017e13bc15c80711b190ae615f912700e2368a149c153014a005c35e875b0bca11b428f84210c5a0ae430a82930816160c4fc862510c201bc82c88531a8e041421e89130781102e052801705cf01bc6a5429385260afc0a980710d7a1d6c2f2846d0a3e029c210862d0c2a10e40c780a10c4a0b9c2c189f910c2219c42984a7087a0a8422482e306ca225c537821320c205a43d38c29144d0b9e0a980a5002e1af431684390536063c205813d84c2206c173813d0f89102e00b806f12990a4e0a98071014a005c316806f0526338a160c2ed24690ae60a982b90c4a0f4c31680a5002e441c24d42b982a610e440241538c4e054c01482c10c2a0ae4192c0711be90ae6014808d0872063c4af81fb155e200484d80710dea49b46fb41538c4e0b0404686150872063c0a98cb9201a07ec0388df51cee0afc5de82e305d23b94334891d0865054e30a82c1011a0bac31689d503f618945578bbd10021ffc205909b00e2205440c82b91b2239e489f89f90aae147c2948325081a103c21389e30082169c281815293ab0b04175808d0c2a10e40c78cbb12be127c65a8251179a31bc28f890d09650b0631389631f020b044d7c06f1a790b0630a80a1135e2d7c7c180711b96210419f87e705823aea4d7c19d1421247684d914c8583243430a8439031e393415f82a3102e426c4d789f8852710e414d818f123a098416081a30525273e43389f892c7189c4b149af8a3e12ca4b1ca230c2a18b4017862512c601c44588c2901ae37dc6f88df512b2097c16f82130f0e07d48998da692c70c8c0ce80711be5257e0388c52929b33d44b28cf88c2b02843cc8615014e01c46df802912830f942a2489d868e039c0bf461581421e64799862d0c2a02841e9894c8c2b18543cc80a11eae0bac3e4c5f50a891f1e2ac88228f331f243e380a100e222740fd8799211a48fc3128eff05d22ef474947998f8e1f24038889d03f6028421081db0c5a0a6c3cc8e1300522304082875b1d2a17945de85410c4a418c92390348f331f1c3e48071113a07ec05080a705d62ef40378799000200a43dc84670b7522760538439031e028462c802907ca01bc62048858ffe10943d88a4e8f93189c3e38885014218b41e986250f91221605086271ffe0bac418c06f0bea35823e4c31f1ff91f1e05087c7093e288c0388dd08f8f185405080710f921f1c05080a5002e204e0378d428f8f18b421c829b0baa1af43ad85e5084218b405087c6900b18b41e9832314ca067493b44078d36101c47647f3814200bc51187630eb61794210862d0f8f0f4c4fb8b2909520d94024908f22cd1f1614991a08f833a444d88e948f330f946844797a4ca23b230ac29b0142185487180a10c76189c03885d51b7d18560508f7b0c7601c42ea8dee88cb185423285631e46158c232862707563ec22b1c3ab0c2a158a34ec5831f75158e232869d01f6158c02d8907085601bc0388d4d0f82376a2b1c4650ac51a76232806f00460f4c3e389d71a99158e05085631f6518f6038930e88cb185402ac3ab00aa063c232863d1e6238fc34e8f4f120e26d428f85491e9a204c756469d831e38fc27d89070a3e41ca31ec627031e18f47fb89b51de918f60c78e6f057e01540468ff905d6206440889070856226c28f89970df63fcc38c827880ab063c02a863d0d3a18647a7469d8c4e18647fb4055831e18f437680548c7b030c7bc4465814243947f8418f8756063a031c06315510c6630784cb15510aee28f8464831f185434e818f063218f401183d30142015c3e3806f0c4e0d0c15d89b510be219c69b903d26010aee67e82bb1a711c0e28f84248d3b185401183d30142063c02b87c70142189c2a2c06f1a610c6630a818f0142015c038835d0f5a4254155c19d1175063e30a83190c7a0aac0c7869d0dda0fcc249806f1ad2340c58689070b060afc174851f186213720c7c02307a61f1c00787c5031e241c2158a810a8a2aa455280f1095243f41e7469d831e008c05083d3120e10ac2a4807100de37bc34e8d6085570c6431e87030f2e1e64038806f1ad2359c67689070b0630a41758a870a3e0aaa3ccc07100de35a46b38ced1a32127c1288d628f2f02843a4c06f1ac11c0e1e987c50142008c31689070856))) (q (ReplayFast.packedGroup 6 0x19a417185f48a0303b410890b70a0233ac4168ba79892296e00b84670f2a090c3cd8a5b01352e6e0388c848a031404756806f0176344a280c4f322e2140441dc5451e91140628083f3051615e485d851f0966181c2ff85a48a0300941e8846d06c60174258883b0c1216948bc40ed90da08440768f331d5e14045cbcdbf23f6251a280c82d07aa0a6c14e91711e2a3904238846d090e068c4c5807f049a18ac2ac83e70a022044151833f150911c68b8882d0a1103b610884711d5203b46dc83d50c5615643108b35966a27d2592c92d13eb01b469540ed87aa08444fa81a1034603b42438497149a0f3c2c7911904f529360ad853905dd03b6876836300ba33a42cc916501da14e41e749f584220f54824862b0ab2188459a801a88e311c41f989810eef25bc086876d94361e4425543b187620ef413889ea8e83005c60a47159b8e01b469c45cb965a17ec25386cf054506960d2817904562af4114447188e20f1460285cb0a3e24442c785990eba054c3158727085e464c0a3832b0e2115868b883c503461a24284846d090e125c4c5807f0db20bfc334851f0a7240e485d450986da2e9c02e447188e211fc04c85611d6e3acc38a851f122215e42cc875d0eda0cfc3a08509107e42741fa84ef22ed1db614e822b04ae097c571868905be0bf439487108e2b11fc2e5c3c9217515861ea888d01320c34015919d0ac2147c2e58145034e25ac3ae87108ac311fc1fc883f00da218c69a876d19f911c614e83d5111a02646d08dc3061a29ac015825f1b1613f44b7846d13ea17ec28f91950e2108461088a4d164a11ec2388f391e6211d4578447b8e663d5c7a482ed0a5e11d43e1899b0e2a20fc40a87b105421bf41af877700e201e2238c4711e9e11d44dc806f00e215e469b8dc506ba1eb40c280c507c911c6293873305da2bc423a847b08e22d1c5cd8b971b123c4c981884310ce228c5838a5d09ba1bec2b0909095e31c5419f8af0968f11d423f8dbc95e326e45788b469b1349cc6c44b25964a3f767ac8f571e9211d48494b25a0223f74517c11505360c5480885270d9a3d4478e847513724bfc59287148d9b0bb41f981150aa21dc40708a2f067e1b32808cf651c8a3d3a7eecfdd140604dc19f80e10e2a11d47a84fdd88fe424c72bc0711ea1293643682111cae3ccc5268f391e763a665da92c91141395e72b87ed1d323d647ab8f151e0b14bc4cb8efba606228a74cc7ed0a4e2cb486884a7054a0cfc115824d03ca4adc78d4e579cae3d647ab90930d3e11fc6df4e579cae4adc6e2919109de42a45fa4e57853633c631785d4842308446788a4d1e7221b4798847506ba1eb412683c71e1e04dc723c0711b7133c61088cf110da0d747238eaf1e922a145134e4786ba391c75a8f4f150a446a723c7ad049a0d746f98a85155a15e441490bd08ea11e26f9cea521a63ab2542d171034612e43448a8499e333c41084d8986463122678c86d06ba04dc6784cf7944e3d22678cc4907ca00ac675d0af1d5932e67a78cb580de34da624cc1113fb24f46de421184223ccc79c8ea91e76494c79882c91e1e00ac79c8f3324a63cc41f992c911421f141718c491b7211fc4fe8a6e98930e3424b87fa986720a45014c319406371260cc5a71e252fae5f58eae982b0f4413a8457110609ec1428a56842308446118c191829308e6118eae982b30547ac8f571e2a3d242ab8dbf22e2151260ac29b182a3d947a784750b0601c485d87031b89305660a9171140601c47a885571e2530561e8829b07e630542128c3322f217f46184c338bba1694618c6070a95306660c8eaf1e9200ac4a04c199832308e75a8eb724a63ab260cc3d107e600ac1f2800d17b6303c60acc111407280c6de4c1180e2093a5edc26105160e340d1807f232e1d32108c2111d5e3d5c7ac829b17b63c542ab82eb260636fc4518703132d2f6e970802b233a34c40368dbf071a068c2438bda981f37145fac06d1a6d2fa66da806d1a4d08461088beb25c24adc88b8be897d73ad41648ea497d30a6c1f98d3700da371421280250346147c3448b2d150e129c19f82a505c61fec2f284b084230a6c5f48eb50a4a08443178d130baa01b46d04be987a22234015919d08aa4adc69b806d1b8a068c8c18bdb931626fa5ecc2e30ff52db61b690ed0b32454a5b0ce3b0abe2c3c81d846d16863cc2546c82522a9038629780e08aaf437c5468556926b2d845b645078a0e24d25d5cda11b8e36dc8498dc4971f3aa478f8f3b21263ce2163c52f07d10a0e1f986ed171e167c16382830aca154c2f280b8971f1aa405c846d21262bf25c1c3d720220b1a54fca9f05052db62cf81a32232221a5b0c3d70b3e02444434b5f9a6e06846e24b5da4a62d560388dc683bf46dc0ef4b0983462c2259fc51f0c052cc67958b0d93022f7a584c01f0b8e29cc0ad804d16aa152a57ac4fb1c85275664389d5191d2b7627d8e3e955318bc54c47fb804a068c3fd8668954b38dc78d84fb21952a461a18d2a94df29341f48f38949b3ccc2928f3889970d940ffc4cb03fe0172413c027104d080e297820289bf14148b8828b09be12ca513c0711b7d280e9298dc693fb0934892428b81f60f4480881a3223245e41b2860916220a2a4ebc6a72205275664292531919257e2ce8671811611544888a1b0f2219c48f7894d885e) (q (ReplayFast.packedGroup 6 0x3d4c0f5803f1e6a135431c85d489ab3ac47938f5d05da1354152833f026d07ae028803f022a2c7a03cc03f00a209f479a403f80a23d4c79a807903d63d2c26b8eb10afe0f448a284f31ebe322401f89db1eb900fe29389f910be443c027846d0a023c5c178803e8a03009c130886b224a066459544d79e96142433641eb80a207ac6e08f3523f60c120f5c0511ea601e479a84f3191207ac75885010a4e3c5c5fd8b2d1eba112c17884d683d7014403c85cb1e6901e60288f351ea607ac7a5856100f215fe0388dc080f33ac42938f27014613cc64487411e2e0ba401f881110be0a9415089f909ba0d7c7af857f00f21eb41268b588e8349cc158456180a207ac2b0866da3c237022b0c05103d63d2c79a8509a2e20ac60378d3283d701447a98f3503d60ac226bd0a71c8507ae02881eb1b82014479a83f30e820c160368d3283d7014479a8f5303d60ac61e48eb083d7014479380511e6a45c42798f5303461424243898b137e3c5c16485611eb9014602881eb0562040478f42b18202000c792827d1e4611d4591852713362c3c41e883f10a6218c6158b5306ba1eb4794824d0d4e036c3b787570af2135c336843c83d701440f58f331e3e0ac479891451e7639149298ea91e721ac418288ea856301440f58f1f1e660f548a28f3b05623aa440488ab1b7211fc01c876090133c7c787860d17f63ce2306c2f1259222843e242b183d6014478f91451e760ac46dc847f0c1a3c3c1298bfb14dd18368a28f3b005618343b0cb0514dd0ac60f580511e3e023e1ea904b06ae1e7c0d1817d0d12023c54341eb80a207ac15891451e4915160388f48856301440f5914500a207ac4368f23159207ac4368f2308ea0f441588ea7161e01bc421876121a21eb4939824d1e1a1bc496542b183d621b44468f2283d707ac79282b11e92289c4048eaf1e923d6423a85451e2a07348d48f56839b14bc178905b03991516939854490133d245139171107512f60378f48856307ac79282b1101236fc4808f15097a2fec7ab4901920218e40df49019b7e11fc7ac8f57160a0b1a404c2b103d63d6479284f3190e140478a8bfb1eae080c72045018c5e2022158c1eb172e07ac79285cb1d5d07ae15881eb13360edc48082b103d6266c808850109e6275450184751c8a42f478e857925fe066444f4a039ea23c4c1018e3e92030ac40f5899b12020c0e358830311d5266e7968e451e4524060f582b10f7222ac280c3f3022a154480885270a02011c5a38c331ea215e43b8889f0366298a455c2610b5907ae15881eb23523a9c7918ac9111b45c440fc06f1a5107ae0f582b118461ee441685cb14b632e450181ef101f14949298c1883df206c7a841eb85620f440f5863921ba3a9c7918b21159107ae1e88c2300561ee40068017189204dc130926b169207bc19881ea8f733cb479592531e450ac61e482b08e0f3cb478682f10f890ac61e883f30562156431590dd1d4e286c086896f0f22158425542b1a22e1ee495b8eb505620d5c542806d1b89172e1ab8a84824f3c342d38db681a31aac57b405180a2002c0938f3301a23cec2e58f3108ea2dec2938b0f21ae2f145b08f0f05da299479c45cb901e034679980d11e6239145bd40d19e66002c5bd8527165a43441088f3901a236e48c88bc11e1e27244a442118a4e3a62093c0510422049c2e5870708f62e8240ec0d70b431e1c31785a08b97049c2e585270c8a207423a903b161601bc41f90d709de312467e8863178a0d740a7813716a63c6240ec00b01ba3d3c17684d505420a9419f881f16fd172e093800b1732037423a829b07e6417c1ae87ad01f611ac292824d0aa2175c16e8df3140e04dc023435991562a52093c3591e92049c51343818702250a1acc5cb0a4e19141ac8e45103701bc69c43598a4e3d4471f8c490e3e404414e8f13178a1e9c84d83588e3f0bb440e45cb973203ec03780711a2602ec6d0455d8aba3c4a108c27d00a107168b58dbe81db045414d83150fda149c59690d1094e0a9419f822b049a09940f281c51e362a4c78e4051842203b4028871f1e6636e42e580711e61172e6dc847f0a4e0fe442190d117823c3c85d857907e643b447b84ab0bda172a407c86d1e75172e1ea857908fe27240c28f37067e172a38fc0510e3e33dc0288b970e3f0f4402880ed04220a6c1e48b47137215e438f8a6515591c7e5a38b0f108643442808dbd0e3e0f444468ba68a0339145aa405181da08440288f3301a23cc423a8e451e761eb414e824d25ca3c3a068c527165a0a7486884a71e1e0ba45554051a16e01442798c8701a23d24093c0bb0a8903461e8829d1e2a0ba45ad90d701a215647aa40d188aa25bc7208b6308da049c407405189e60f240288b0f107e20544dc85790a4e028c11280d11c8a15fc78e82e913360a9489682a081a332142808f1280a311b423a84f3190a149c08a829b0c561404789826124e6009c562826b103603441de82e31c7e25a4028890113123d32280c52705d200fc408885f0542297415b86cf09de40fc7a6422584c209ac1a3822503050f264b7846d079226e2076c21101da14047998ea91e6230147234b3984e215e41d3830b167242ea602cf3108ea301460ac35d0f5a068c25c86890af21b64563d0bb05fe2b1a602cf3108ea3cec2c190bb0a3e01bc6958b211e1e) (ReplayFast.packedGroup 6 0xfc0268bfb228a11fc157caf70b5a1aac126911d0a4a188c1f48f62825716b43cf8357182600ac1808acd055d013601b803f009a188c0688dc2809b00dc5fd80371156451401f808f15ee1aac3118eb31ec23d8c3068f18806f00fc01b804d1b7e15144368f2507aa08946df847f1eb2155c8498f15064e3aba026c037009a21b4095424b80da34a2095c03f025621e4608412b968e04ac58584fb1b1504ae09586ad168e368412587ad11662ab431582871671092e6d08a6b04ae27f41a485a082570f6407bc46b1175013601b803f009a36dc79680f7024f01c479140f79b6e11fc0938d2901ee3a9c89d89b8824f01b46db40f7966236dc23f8525024e0fa41268088809b00dc01f804d168e03dc58584fb025601c471f412b9b7a39146e340f7807e03dc624812b049601c4222c0c11e260c3635287210c5617d442082e32315092e03886391d5a030418686a50e42462c420412b9b42188c6e1824310821e6c495824b04e20a24095424b8d4a18e4186918b0e4a303207bcc231862312412583df101e03da1efd1a31039092e7a88b5d1ec903de0388f4e809b00dc01f80f701260f541f98623009a092c496809307aa188c12589c907be01b469a404d8126013478d82111e3901361f9804d125a1112026c11500da01345d544459a6e084469c40f7806e00fc07b844507aa15641e0444587aa15641ef834380da0d0a1efc3d9117503de01b80f6837317fc2f285ed07f903de07b81b9071b264c121845d0f36479c0b941b983722fd41648be8837336d41648dc481ef00fc1f983270aa2368475b8eb5259211fc41485250ee2222445085790af616042fd83e90cea1f1487684f107be093417190cf0372294c89280d701ee24ca193c08904ae30a42d040898f0e18bc52f899111250136236847f06da43b46e38dc50af2149426e913510be0cfc3179045113608a492186f70cba313438c89b6806f00fc01b804d10da02247a48f2508f60a7478a82e908ea1eb41268585081e104c6438623236a3d52044c037009a135c757404d806e3c9401f804d1e9202247ee862b0baa3c5417487c885f711d481d8783064d022601b8eaf05f600fc31586231eaa1a9404442fb806e00fc0268f491eb23c947ab82fb1e2a0bac3818307a0b640ea17dc1a307e60e344df84c5094617942ef866909720c1c17d834701ae0b7a026cf591e4a0f54026822506373abc297869f176a3bec78a42258f8e3d5a026ccf107aa3d643e38f151e4a0fcc7ab82eb009a11b424b87fb138e0c4419682ef0a3e416c1fc404d86c6093444281e4806f00fc01b804d1e4611d4112831b1d4e2c3c311883d1e520c74353835d0f5a093433d876f14d10c6e18d85011e450c6e791847507e63cac292835d0f5a04dc25c824d1e1a166c5ec8326844b1ee44cd8ea70c46135479440898e42116a026c037007e0134293808906ba1eb409b824d044a11d406d89b925ca188c3b785790e9e3c62112c7ad049a0d7409b8f1305d22d6440185d90332103c209814b0d1206140be8c85116a2a0a044c037007e01343118089044a11d47228b0b09f63922112c527022a3d343158721044a3c4c174826b91f2204442f8859054108961308ac504d608940bb91970b721692044c527022a28bc808802704c22bc4236847510d63d440d486cd06360c4a026c037009a11140448ead10f214260378d128a0311d460a44d793d20d7443c8a86811300941ae8c151166068c25c817d08da1a2406785910112039a222c03f006e013414e84451d5a3adc23a85830c4642ec759851f0c561a9439086491776238418f4445807e135c0d1868908ea188c22285010cd2147c2fd90bb09f6160c724450185c60bfc185859702e11116376904f1e32092c31587210889135e01b803f0182135635287210c56116e2ac844594f209fe614827f0456462c20ec35105fe0b7a13fc2650db20bfc33490a10e1d07ae2c188a8809b00dc01f804d064607ac23a87ad04fe09346f98eb484ff0fcc0d1835d0f5a1a2425c86d90af2166c85d87fb0a3e0cb417741eb9e9e3c4c03cd3031086219c3f283df2195013601b8c2319e2013403c8f4f08ea160c076c703217501e69298f1300a30bac98188a30f8901367a88f1d1eca14949819278806f00fc1ea8037009a4b14964886d114233c4383404d806e0f5401f8093009a0a74311824a809b00dc08a83f30aa221b467880ec806f00fc01b8ea7161a3cac292886d1e5a0fcc9648078806f0f5401f8cf1006e2fac020c3d90ab22bf201bc86d00a2068c34480370a3e19a44e382ff05be1b640f58226806f068c34483d5209200945968623088a129c01b813f009a0f542ac814b07b2322c209804108b6180a125c5591e3107ae148807e809b056402686d900fd00de17182ff054a1b6401b405183d63c6c01283f303460144125851f02921074177424b83460f5482483f3165a43441fc898f08da32344ba827f1611014686b805116b507ae1f986ed0a4a0b2478e81eb21362a920f5c6ed00f322844cb805185c600940d186690ff642fc09f856b0b32254201fc03f0202014403c8f4b0afe014479381eb1d6201e47a9803f1e6a0f4426a8f1705d2135c7ae80dd0a4e3d2c7af858313f201bc20090b9007a34cc0fc840f0496322226bc2e90a4e000c9028e4310be157c33744d580a2)))) (q (q (ReplayFast.packedGroup 6 0x34b2048c3ad1c7a3cfc79783d51e4233c478880931d5609d400d809108e315e431181e71e86219c98185591e8902461ea809104f5009e1d68e3d004e36ec130859908af11c422b8d2c88e3005c44182850955115e1d682a980da36ea130c27b026f115c0368d2c804f0eb47908c831e7e009c78889110b1e16643ae81371d5605341748b5b162a110c7a190a70a3e0d9c240413781f611c48b8802503462a14243885b0d120cfc4c5807f049a1b6483b815d2219009e13080270baa04dc15487e9090e262c4df81791221137e3468f3889ab16fc2d244cba16a1af225dca810f7a16cc5104497a16a1d8a222cf45056e12ec605418f831e0d8a1d6c03f006e0bde35b8af685c30ecc17b416d86ae13fc36482e0807f00fc1d6803f088a3c5c793816d1e9601bc6998497154e3ac224bc03f1e4e00dc18d914f1eb9111601f82bb075b370401f816d23c10a0e8d882a282db00dc081816d007e0a0c78b803f1e4e00dc49a80e101723ac47ae846d0517499c2e8428399e205b601b83f300e500fe01f813b006d00fe01b8103007d01060208eb4807f05b41458ac9051605b401f803705f60a0c0388db50bea0bac9168dc4850701c4141428b806e0a2c79183ad08ba221a1d6c16d05160da61258db6851705b401b828b0f3621041cc836904e20a3489884451ea10da601f803707ae0fcc49683ac851705b401b828b0e2a11140b6803707e60da2222cdbd1e26155c24b428b82da00fc01b83d70e2a0a2c1d6c62f03360302145c03f051600da1b4cc290172167c44388f5143205fc89584aa85170eb431183d71a160384614819b1ec220748498eb285070f640dec3d70c5e066c45d416d807e00dc1eb828308ea05b4796806f1a5206843cd8c7f049a2c6c41e831d245a0e1c795416d850611d401f803705760a2c0b68369037a48b465a436990820cfc3cd824d04860da491683e99d6a14ec78d4369a12641bc75241bd88ea424c284416d806e00fc14182bb051605b401b922d006e0f5c051844500de2d7a0b6c037007e0a0c15d828b099601d43cd8841049a0cfc0de831b004a11d40518c8d1e36104c58d8585107220f417187b5063a19e40d1816d21c204fa0dec02508ea0fa43a1851f0af2068c0de8368899700dc9168037196a1116012847508720fcc21281a30a3e14f41f4824d06c61d34066428b88ea0f5c78e8445191e2c6c4219303051511160d0881a85070a0c01b803f1e46116c5ef428ba45a3d92141c28b088a00dc1418f511e263ab423d8497a45a3d3a23dc2e91e090a0e01f803708b60f643118f63245a0a0c7b0445b87ae2682222c0a3007e0f6401b81db04c22b14464879b003600cc685855c878f14bc5da428b807e00dc145893501810aee31788c8851700dc1eb8025001a00fc0cd828b1ea218bc1e3922d1e260f5c7a7877105d64c0c45182bb0df90f1e78983d900360c8e2fa82eb088a3d3a01fc03702760c8c01f431b82060f5c0d080838a8625c40d191f4809b2b4c115403f807e11d40268f1f1e763ce45c780831b72155c1938f0e81073c7c21c803707e6124c04186991e1d020e0d183d704ea21ac4df84c50106128c2ca87f0809b00dc026810308ea01c417d8bab105a296a17dc0711279013623a8439006e33c402683c708ea02ec28487ed06360bec2978cb4809b0fcc02643c79e1a3cb479581cd1d4d0c6e78e90931e3500fe01b803f063643ac7984323a45a00da18dc03701c200fa157cf1d05d23ada070c1030b3e2fe201fc2af1e623c8c7a88f4f007e2d1c6de90930aae3ab41938f12807f3d3c791803f1d5a0384297833f176a04dc45193031e2500fe01b8f4f1e460fcc01f804c855f00dc1f982af06363c7c79d8f391b72155c5928f0e8637022c3bb42af806e09fc14e83ad171d0a7607f8934851703fc1eb86a9033628dc2c485930a0e054a13fc911021a11542c481530a0a2532039c1030b3e02e444388f7095644ac2f28b750a390136447810322e20a2c21284df0b2a163429983cf085a132a01fc037004e38fc1f98103104e223c1f28c8517b63ab4297891c806f00dc02682af007d013601b804d1e9615fc13f8037007e188c0398f5a84ff00dc18d8f5d1ea63c9c0268f4b1ebe0a7478b803f0c463d6c352862b0ab21c8453c83231d6209fc2bf43238a4e0ba491b89f8853b00dc0268f4b06363d7414e857e863700dc79383231e2e0c6c01b8f530a4a01347a587ad260609344338ba9078d0c8e01b8f27063600dc0268f4b00e20c8c6e0431b806e3d4c292804d1e963d7c54e89f910ce01bc27a93031e2d013601b803f009a0abe31180d11eb5071629c8668809b00dc01f92e9006e01344c08f5c809b00dc793804d08da00dc7a98525007e2bd42fd404d806e3d4c1648f170a4a00fc1b690ed089215e42cc84dd10be2174822905124863224721862309f63d6c1f0862f036a08542078c2901ae306c12f86530e5e0b7a01bc037020200fc01b81c5009a00fc01b805b1e4a0f641578fdd16f50abe01f803700b63c9402683d908f62dea026c03f006e01340e2c05b00161f1a026c05b1e4a3d5c4368f59009a3abc18d81c4809b0f6408a8b7a806f013401b82af007d0bde1e182f703bd0d2611382431a610abe57b86ab1045013601b9145009a00dc01f91a90c460d2423a82ae869303447a6404d806e) (q (ReplayFast.packedGroup 6 0x3cbc1578023235204041d68f111e8a172c1288eaa82c7058c0d28023055704043cf85ad050e09c44e38e3507d5058e1d68f3d034a3c4479f8f47004604040478357235208ac7558f45049a12040b141a5875a069479783ad0046098657b86ab258d06961d68023034a3cf445582ae834b0eb401188ab1b7609842cc83ad004622ac22b4023834a04ec01141a580460aac0d2886d08c90c6e3de8907115e25fc45342af80e236ea155c023034a0aac1578f1f033a420a157c2af055636dc0d292a3024d0aae15781a500460c6c1ca807105550e5618d82af14b60bea18dc1a500460e54436831a872b0abc0d28023058a0f4c31692a3033a36f471f8f4d1e2644241618f4f21be41b440c42c5a5462012157c1a500460abc1628323833a2b9a162c32300450abe0d28023058a0e5421c887900360aba1cac023034a0c8e0ce83bf014e1ab45e888b2858b0b1413b831b8a7e3cc2162c2c522b238fc45891591e260f4c316819d118244247a6851f08de3d3a162c86d004d0aa60659118834b069401141e790da067a0d2c3ad10da3cf403788791a59038627e8b1880470eb401180a1034a008c08180e1075a02841eb84f303423cbc69681e700de3cf20f3c0a11a16422435492c681c30eb401180a1034a0eb401180a11e42079c7888f4701420eb46418e3d01c23cf40b382a9154e3aaa154c0a10636453c7a240e1820602840708d0b126a3d148448eab0ee20bac2e893030d52053422088a31e862c6436186f883cf0eb401180a119e206966dd80711e7a01ce0508072833f01c479e40919cae371a013c6151e91008e0138091026e119425d83b108ca42fc011862d150210ac483812f091e120c4a58a210ad214d435c864d0ca6087c4c682d70cb61baa09bc27708c9024601383ad1e8e0eb479080911e7a04dc7888c2900de01c46968dbb001e03ac121879b003a14ec36c83951d55059e0378d2c826f01bc0388d2d163a36ea048c3ad1e7e3c8471e80911e5e016c27d81371e22024c75592cd250e34b41548c29217e4a1c1ea8a8722f20cfc2bc8599028642740a98759056e302c52687230dd61594212413780b60f544a98d2d19e20aa2048c3ad00264a746dd81371721009e04883d3004e059c7928e391e5a2b242c1819f1e3e016c0f38abf10c2006c45c8841067e1c6c31686231e560c7c794419f8176207a0b3c091004e18540b382c506460f7c0d28071033e36e46da86231b8617d44da82eb1b8906962c18c5f1902079c3118861191622e442089b5067e1c6c646419f804e02440b382c506460f7c1f78841067e1e6c1268243005218542c183d30c5a06940cf831f132a11a44a486670eb2050a0d2c1a520de0fa21f7c841067e090c30a8583121a12cc28f85470a92224423484df220a199a1efcf3b1e3a188c2fa8f6305d626d47b24323858a185419188b106d3160c01780711b72362c0f3886111722104121833f181a1c6c4128dc4864722c45aa42c580360bec21c82af957e015c2494167804e02440b383ef14b5069671b8ea505823c6a0b3c16700de30da0b3c2fb02ce206c01486150b060f4c316842111821d6c28f846d00de27e467e8d2710c2217443388530f964c0c21e8d370892423418f83651a260b142778bc882cf22c417d4091804e0eb471e8f211e8e3cfc2c180911e5e13ec0f3886110ce22e4253806f1a5a210419f817b0e3611141514091875a01c46dd806f017634b2013c0270122059c7918f511e62015c0d282af06463c4a157cd2f003601b455f8dbc834b38fc7a48f31190a0f4c8d2801b07be3ab41608f4f139203020b3c1a502ce09dc1c6827706d1059e0d28277071a09dc1578167128e36fa0b3c1a504ee006c26583b102ce123c38a841f0c6e10fc28085070af214744a484e709b5147631b912e8a0f09ec50c839a8a03015c4fa4167834a09dc00d84cb06da43b42bc85990e2a107c31b843f02ce1374273c85f17d201b481e8bc11a25132e0169100834b00bc458895913da2b8408c801b034a2b94792805b1e3d069600d91a513ea36e2048c02701224a8c79140918122009c0d28f491b7e01b44ad8d30834b02440138507034a38fc7a88c851e2636f40368d2f002e139c75682c1029a0ba42808f4e834b256c0d282af989a01b461b41a5855e069420f863710c910fe6c58db51b4205341748b15225e370a20fcc0f083e10fc16090c4887f01b4689441f9b160b046d041a59222132c24780fb005a23cc2c781a5087e0f3c20f85370de9132e0168b6d083e428a157cdc71e3a132c157806d02e2090c69c44cb805a132a283c02f022e0fb44d9450587ca093a27ac5df0b4911c644e8184822f00bc31d88f312b625644ae848f022e45f4238858f13460f3c4a591b288e3123c479827b223225b48a541178c7600bc4ae848f11e6045c13d858f079e107c29b8880822f045c29b91528123009c04882771e450246013809104ee3d22048c091004e11c413b8e3f190a09dc78984f5211a3ab40a682e90a032c5491f8f4c89eb09dc7898f4f0ee20bac1608b991d5a068c21284f50a3e151c2bc85a50b7e1a5c44844f58972109419f851f212e0a92238c8471ea102464588027875a38f47908f3f1e7a0f540138f2f012213d47888471075a3cfc797805b04f643b447b84ab0bda264c88c44f5875a13c66dd806d125a) (ReplayFast.packedGroup 6 0x189427883c10c4e16ce0368d6489e304641f9839ba5be04f2182c66511da4af209cc6271ce504ce00088e4823304e408c8dbb033e04e42788119826604e401781190852008c336411982320c12099c13308c90c1609c82fb02720c141d789b2860b008c1828dc084ab15e41cd417f8b3e16ca09cc13902fe37742dc819b80e23ef20bfc17f027209541eb862f0c4a066c6ff4255827205fc12a81292439095609c817f04aa31546fd8e031b2618943138dff1bd630a404c881d133a38046d482c11bf916e609c817f04aa189c6f58625041e37fa0dac263036905fe0bf81390b7e16e40bf81390c4e01c452d8fe48b7f189c03881291fc916e60bf81391aa116d6038900e8b671aa454f8bce88571a4402d8e6c82ff04e4496842a812b09ec04a817e8a3b01b46ae442b82720954036862704be083c6ae431387860c4c12e425f827a4a5212bc13d041f0f542ac862f0c422674086896f095621a421687910da2193209eca1b021a25bc3c8921a827304e409e92e3027204f41078ddf005e0fb431e420f892e4b8a09ec627027a04e4017820f07da0852107c13d041d08560388fb0841f04e486a413d827a04cc08cc02f0c7625644ae8ae1023104f609c84970c4e4b6209cc13904ae189c12f842b1446076c09e8df1041e0852215ca231c0d097e313866b0c760f4c10a831f0cd600bc31d80bf1bda1d8c3ad85e5165212a4024925522b9085618d88ba8273189c09c85b5042a01c45118ff2842b16d409c805504aa085412f8071014216142158ff70c760f4c18f92ec885739bc16083271db90a5e2948bb484bf18ec1e9851d0c4a0c7c805421580e232c209cc5b50266097c31380a1026600bc31d895912ba2b8403681191ac104ce0508619120e0854453842b124204e4099806914ce4a1c14b425f8b6a095412f8627075e00bc31d895912ba2b8403681191ac5097e31385b884af256412b825f0c7600bc4ae83af0b6516e603685bf0b7116ce5108c29084e16cc16f82130ca516fe31d802f12ba25645708bef023200bc61e8d0300360afc57285bf01f60b0468c45bf805e02841e98c3d1ace192c4ca85591a32359428c84fd12a916e631d802f12ba256457081191ad116d624b87f28b43296c6bb44a594da1292244c4892225166e00b8b128b2b1c6454b44e5802e1e5423384e5085e310c89040878c6a021a239c02323b50d4e1e980dd12090c8e0118c88863700bc31d80a10ec61d6c8b38b4c858b378402d8dda84ab0954162921504aa0b1418d89d71f850c6e3128f20858b0954162832284ab0c6c12a835301ca15721a9c0030142469405380e50a6d095618d800b04aa0d4c4f8929486a70c6c1a98255001611cc317910725e511ce00586250c5e441c038901286a7167413e42558016299431d80bf220e029c77a80e5001629944ac825f06a6095412b8595036211ca18dc31b0b36157413187ac8b370b1451180230a6e188c4b28f5a8acb008c721431b8aca0b142b2859b063600bc5728be50035166e2b282c50aca06741e981db1dea037409e45658aca166c094862f010e189452d8d6e8b371594036862f010e4bca2b2c5650c4e37ac2cbc0711fc916564f485a0870f11d41c34591834605f22c6c3d70b131aa487d403f807e3cf22c2cff10c2a3eca2c0c0231e9515fe3178ac08af7002c2da4565915e4a522b0c0fb1dc515760118f408a8f0bb441987c28a7b008c7a9453780463cd229ad0f91f7114767fc89631f75143e0118f5e8a1314942938d228a0f3b7477092531dc914160138f24806f00dc79f45018c4e0eb227ac5251e0d139e58884f48977177c258448f8c4e39e2237c6251d41115e85382bf0e091116075800f02c110fe075800f00c10fbe822924287bf14bc3f08a8e86d326047fe42ab8a1e0d920f7c18511c605fa048c5fd0c0e152c1fe4023812219ac17b802282db107c3104163977e0792048c09102da3d24513866b0046107c0b1809102da3d241e981ef04c3213479941ef805204044a0416d812219ac0b1802302da3ccc0dfc623072a3d52048c66b0046058c5b5866b012105b63358260822f0f4c01c40918046045c0ed82ab0122008c0b183d300521734281801b06ae040484a85ac8123008c08b8163037e4a8c0f7809106d201c46d0825102da37121b4c101005a0f9417d41ef82c6045c0df8023083e108c9518091190a38fc0f7802d1d5a0fbc7a7816d8d6248fc0b641ef8046058c9518dbd020214120dfc023083e040401483e506d207bc1ef850904a201bc0df8d36883f186c57b43df804604041b482af09e6321471f8ead07de0f7c7a743ef85e248d20f7c02902020f9415781ee87bf18dc0df43698202172a157c3570202445430d8106822f008c0b1811706d20abc787436980460f4c31d88ab07de0bd41ef836905f50f7e7988a9901810bd61ef802f0c7604044ac8c130f3e257412b8acd22fa0fac34482f487df008c1ab8dc700da210469c41178046058c08b83ef1b6a4a8c60f43ef820200a413b83e51e260fa60378d26822f008c0808163005e22ac1f282fb022d0f7e1ab8101060241fc44b825f09c5045e011810102c600bc455811707ca26ca08bc0231156045c0b143958d5604ba157c12f0c461aac78c4261a546058e0118a3102c5069635a910282c70eb479f8f47034a058c1d6802304c2))) (q (q (ReplayFast.packedGroup 6 0x45c12b41279462008201cc1290071042e5fd802080730f4401080390042042c072899c8217021c010862f0dde042c09381331c3e38647058e451b6203f409541338c5e0f44010862500e22a648164127810e042c010862f0dde0f4409386251532382470e92531c2d049e043810b0c4a008431783d100e2296c54c85b88217008431786ef07a20fcc0934087810e042c6f583d1004218945548dfe822f09f48a2410b9446021c08580210c760f4c54c929e821700845ce8497021502262f181b0810f045c0438635004204cc04485968267008431a8263138a2b44115834d055a09741934127953204f208bc021022e021c010812700e20ebc1e986350231049e017863508421d8c3ad841520c241fc3d786830f51021e04381270042189409981a58c3e2bda099c62f00e22a64809408987aa2a6494a408787aa18bc093808700422a6412f402b982618bc07e802b060202243c3834503e9049e01083d30c76437401080f7021618ec1e9807102332a6477a410b805e1d6c2108763063617944fb82ab0f5e153a07bc2f5004103962bd9144810f0104010808716d6165a043c1a5004101062bf8021810e0104072802102320eb42298bde81cb021c020811900423c7c1d680d7075a2714357899c81af1acc4e24021810e0104792811901ca00ac0108ea718fe035c78f89e51601035e04380411b6e03dc0934095a3f6092a020c041010e02546de8119075a098c3cd82fa812b0464020808701ca008462680f71b72104c0158da1075a098c115833f012a371406b89291b7d035e020808701ee36e4072802b1b42035c08c40e58232021c21483ac8083046404383ad00820f5c31a89230232021c1d682630216039402086350b1a10a4344802b04560d4418982df042641040f840418232021c1d68041037a04cc21480090c4601c422341338232021c1d68263008206f4214802b004208ac5cd833f082601c47a780951d59010608c8087075a0f540de81330852098c015802104560cfc0208eaf190e104c11280958a5e13ac4154041875a10a4010802b1132042c07283d501ae31b40208525248620fc03688631a2613742bc809481af0eb4131822b067e10a40108ad10c6a06d40fb835101ad07de64684df160106f6043813302323ccc1d680711e6210a40158ea9075a18d41318ad104560cfc1a881b51e72035e06b84f0836b0f3451641338252296c0388087049e03de08c808701ee0eb208dc49522a503de0998428810f021c08d820f0379021e3138087004210a408c8087041e046c6f78df103ee37b407b8df724a639146fa89f31b4d03de0da80f683ef083c08d8df1041e046c08c8ddb041a37dc1ea88bb0bbe30a410881f6841b22bc45d41f7903a369a0dacc290369046e08d81f7041e189c10a41f78236083c313811907e60e6a0dac0d70c7207da08dc1b50b12083c0438627023506d604381b5041916863908a96841b189c10642fd8a4e149477c41f785fa07da106c62f041e162410680711cdd083608c8087041e162415f8c2901ae07dc17182fd054201c44088ff11fe63fdc822816483ef00840fa820d03ed162604381b50c4e01cc08c83f3125a083c312806d1ac2359443685d08237046c55c420f8252021a04cc01708ce2f1c8904087841e02649718099041e162404383d10c4a17646f24087810e48ba2c4c099041e4b8c2d081030b120264107922f0b3618f22d0c099041e4b8c04c820f1bc216246f181190c9637a47228da5005603ec1f2863c8b13026410792e30132083c6ef858902320fcc2d084850279168696f8dde8b13026410792e30132083c08c86250b423792107c071041e0264313811907e63ec41cdc92d25b1083e038839b07a2162408c8099041e0e6a2d0c3f3021a25bc25588690f22422c36a9102841f168452d820f21a916861e883f3010e22bc0a78a650b423f247e784ef12f1175642188670cdd16862368b4314950e6e038809902320fcc312839b1f9913c617e832795e60b7a04cc11909e216842ea8627013218bc19388751bdd0c9e31385bf1bee160c1938df10d36186495a88fe864f39141938da6813313c41e885890baa168427881190c96026232dc89b24d102661e885d914b6026415c865b00de33ca32dc06f0b76494c67c464b93ae13c230cc4290012177a306c69b13a11756278858d0ba9177e2ac8df48bab16842788627023217546f68def10da30a44c08df7103a37d46d3899d042237c22eac3d10b7e175462b8e051c1a18bc614831f103a382c4ce8dab1c0e0b046ca45d5841e04622d0c4f10b1a1682242c96f08aa244408684850b1e0f3c2e6c42f0555168603885a10c4e13c408c83f30b9a3fc449692908b9b04642df85cd07a216fc1079029204618bc614831f08fe207481390931de5168603884f10b7e16842ea8429001217664e4899c8bab046427885bf0c4e17447fc8ff31852207423f8edd2322424c2778ff7151a00244e445d18c4e0fcc1ea89c9125a30a440e806d1ad2358c6b382111a31168608c84f10b7e16842e6d263133916861e8820f139201b42d085cd064e296c68e45cd88fe2c3c41f87b114b635ec1e38d7c841f0fcc10745bf8f5a098c4d2846a89e313c42e68625253e382452d85be8b9b01c427886251dea172e52d85b88b7f01bc67a45b980da35e2278c4f11176) (ReplayFast.packedGroup 6 0x152423f8792869f0d3c5bb44598c5a243422c447f884e12ca22cd13914421164248447984063b3a234c46906d911ce24c847c88d3113c0c740d38f1625a406942b980e20ae2230cd5300da378217acaa105e9114e1749078835b1b6416f81ad00fd08e611c8c0688a31b6417a407f92ea01fc262898a85eb08ac17a8226888f1c5c0c28727127111160c6866282d743cc93640bd82d61cf48cc8871017a295221fc465194510a662e9151152d105e7d883af1f690f3621c8ab926350e6e175900482d705ac4388a5514b2264a1a9c469013d0d367f2862320250d16119821716dd01a6329857700d10d0e0378d6c864f11d41fa905308790c6e86a8dde8627240c2f589ba860707ec667423b90fe08ec10b8a04860326e417dc57d0b550bd6119835105bd0aee00e8444855b02842c2429381f62a12140c0fb170506ae01481aa84c70a6c2a0426187a245e212fc0a122cd097600c84ec84af1a94324424f81f61642013c0a1004d092e050850483ff183c0ff408f81f6023a11ac7eb23f5089600e843e817f070c05f421383861e62107c6a50525079e007857083a32324010416f803a2d42093c3ad1e8102560438f14812710e42b140578142015a043c2bb0041015602a80931b7e02541eb86b3010d045e354916281cb1aa48604095812a01540498dbf07ae1aa4043c0a1010e36ea049c05501ca024c0a784ef022e36ec1d681271b8a1df4452412780aa03940498765022e36ec1d686a70ef6074208bc0e5033a024a072c055117601540728dbb075a0084049886d08f219f417d40e580aa22ec02a809300460d4c6e04093804201546da80231b820254072809300aa008c6e08d8b1b8e045c6dc84fb00de339c4208243067e1a6c855817a822f039404a8055004637046e392631b8a14944fc885f208a1f94207879505f5039604a8055004637040108db51b764b441e986331b7a26d454c8dc51b6e01bc17585f519cd025602a88bb00aa02546de80230266370204ac055117606f417d40939b7a0f5420b80951b8a0b246db40798a4a4c0c4e7405580aa039429e80791e7e0f4c31983af0a0a098479f853d075e141404c8f3f0a7a241429e83af076e141202ac02100aa01e478880231e2e0ebc60f405580f20154049855d00e23cf41ea80951e42105c7a282eb1675042635389c48127042402a807901a2008c79381170a6e016c0388f4b01263ac40b789c3024d05be265801b121a114208bc02323c2256c093410980aa01c41d783d3012a3c8c08485591e9d0266355898480ab01e404c81e700a9026602a886d00e23d3408b805500e20264436824e813301544368ac308ca296a02ac07100aa05bc04c805580aa01e41078f3d1e4608342c0420fa54601e4099855c841b0f444cc890480ab01540b7809980f24bac1d7847280ab026402a92a300f2157204cc13300ab01e479e805514b6093a03cc0e50042026403c8f15041a0344792420d8a8a0eb420b8f5705d62e1c0b8407980e201e204ac629153101e601080791e26025410783ac812b00845f4407980e2026404a820d00f2084c0688f2284270eb431483d5153201b41078d2883ef06c40cf407983ee3cc403c8f4e83ef0eb40fb820f8d3644c2106c3ad01321a94106841715ee3c8a106c3ad0c620264352820d049e08d439085590d3617d41218a970cca198c171892b0aaa118438981550b8508361d68417013108061a388d283eb426c86b88c6812b02641d681f5138a1aac7918099075a2714355809483eb02640fa82011e9e4c0c14085d4840347ec0fbc2c917e907d61e889b1075907c63118f0e813301c404c886d02de02640f880e510da15120f8c07103e2005c04c886d07a20eb4497874b1e9d07c604c886d182102661d681f1013201b4548401f803e2b920f8c69b1082090c476866306ee26aa0dec01708ce2104121912123fe199c2e28375031906d635c89c48363125434d8a9718ba15cc4658c1b21ea213a0cfd0ed08fa17845fb41178c463cc204cc3ad02660eb40388099049d03960728117033e1aa405089c50ab9067e08b819f014201b41e08d2c833f045c050819e822f039408b859d075a045c072813d811604ce34d8a1a822f00841d68927022e01c47898f4f02130bac084412b920628d44dd411781ca0eb40388f230d6e2712072c0e5022e02842ae866b0b3e264c093c06d259d045e05080e5033d042e48189bb092a28e410040e5821603943548071166a3cc2085c0e50d520eb41a180f78d36210412190fd10f503968b183ac810f43041d640478b0616aa01cc3af0c6600e42034021822e008402380231b81011e01083ad0aba03dc01091e10042008a015c3ad0ab9008601582f70041010620f90f68057189c015403991de24343cb402b807200ac6f7804100e23fc2015c03900560084068929e805700ac18180208057008407280870072010409383f30042011c085802b0253141c773410b87e60454293855100e23fcc23f841f11be0462020c039004201041ea8aa9253d0106085802101ca021c01c8041004218bc1ea802b153216b41268625201640248018ee308fe0b1a01cc039022f0084072c0e513ba267201cc039010e0fcc01083b7022e04a47078e051c2611d40938e15005616b46d6824d058d04a601083d107e6045c312862f153201c481241178042)) (q (ReplayFast.packedGroup 6 0xbd61198239003e08f418d82d3844e0b46114826584ca09641a382df05030b4c2bf4239a3e6007c1198239018e0b8c175806f05a228f40028011050215646c082b923a6311c27d83e30cd10a061198a3d0022007c17582e313c2287c354922d0572474c5f8828112d63c2407c86e685a3007c6b3829f947a00142ac4239a3e6007c11c829f036e01bc119823d003e1aec6aa8d5b08ea208461d8b1b107a0c7451e8227000a09341c392b2853f47cc00f81b7047a1a6c47684070b0e1804263898908f906de11e814f036e13c211cc23323e6150a0dbca1f047a1cdc2c5837f0ee5069e1ae84b9155900e63ee823905e9007e0ed8233003e044c50e81a6803f28740d38039003e3a0424881b6803f069c01c823309220a7c7338d0d1cea0c247498acb00b638c400f89e1018e01b417182d11b35007e008801e861300e41198e67047a48b411382291d3e0aa6126833f20dd0a7e0d3829f147e12441548acb0c46124401c8d031c4e287c4f080c700da0b8c6c882d197e242fc2348c2908a2057442d42a9807208cc2c6429f8072069c24885850406069e0d380391a1a09760378e8a834f165c01c81a70c4639ba0dbc6231cd9069e01c806f0ae501de0378d008073287401c823303b601dc089c3af047a09dc03dc22704520e64138828916dd01de0d3803907aa08cc0ed8345047a287c4f0813f044e08a4410839904e201dc03d8fc30a763bb406382e305d6407429681b70d4209740c7407b847a08a419f8227143e124411984fd07fe0b0c84e857921da0aa413d4077807208f4113813f03b608cc1a28229073209c441089e1143e12440d384d300ee01ec56580c705c622cc08984f908d209763348bf1217e15ac42d4113846600e4565823d044e04fc0ed834504520e64138823d04520cfc41089e1143e124485f8c2908a2063410c8a2903a6112415b833305462fc440b8ee318f220d4428407b807208f4113813f03b608cc1a28229073209c441084911f6e32a427d8b0108263b5445286031fbe147c614845105fe19a203bc039047a089c09f81db04660d14114839904e20cfc0d384d30922146427e825d053e0b0c151909d102e15e422090ed022628ec03b807b12150a7e01c823d044e04fc0ed8233068a08a41cc8271047a20844f08a1f092230a4228821903a60adc194833317e2188c64f85451d95097611e8229067e278450f849104660b4416188fb018e188c1518d1905c6205c0fa81a322bd069e01c83d50466069c1a2825d1afe3f5411e8a1f13c228f406388210a760b8c175806d1dfe40d4708852d099613146148a05066e074a12ec039040708f450f813f044e02e605c8072834f00e411981db068a124411e8227045220841cc813f04e2069c3118229067e089c1268fb3058641dc29d829f05c63b7c7ff866908d242fc29c885a834f08cc1a28039047a089c0ed8229073204fc1388821143e124491683db0c46069a05cc59f110e0aa405c41a784520cfc113824d034e0b0c29d829f053a3b920d3c2331f5e3eec7dc8c9f1f6a080c14e8eca827f0f54860869b036d00e650e825d0466165c0d3813f1f9a40946bc8ff500b613ec2a09013047a031c17182e905d63bdc816863716f224fc2a483090bda068c01c84a88a8308cc7e680c700da0b8c1748a3d1c123bdc0088669199a0f8e28f84130c0504fe119825d034e165c311823d143e27841a28fb11fe20f8c47d8edd018e2ae41718ded1852068c502813f0a0b086452243e384663ec47f28ff108ca13f465885d11dba031c1758ab91fee11fc6f641a780de08cc12e85970a820f8c2828d6f1aca024c02b823d018e0b8c17482eb1a42361449f847f16f2161c0d389df044d141603785c31afe359411e80c709f60b8c1748d211042311403884130a0a33d22e1c23307c515062cb825d00de08cc31185430586358411e84fd045222cc19f85410b0642722a1c06f1a99141e7d78093193d09762e185070466176450f89e1018e097417182e905d63bdc81685430d5e17122ecc5c30a0e165c31180c7245a137a2e8c2c3180517164b88b6915ad097600c825c8b87287428385c3018e0bac037922d1b09170e2cb8507018e0bac0378623245a359a283ca1d0466141c6ab806f1f99141e2cb82330a0e08cc2cb806f05a116860388dda8b2f0064119825d847a3c2c12e8a1513f60b6a2c8c6231aad16363118e5c8b133ec402d8fc88b0b188c73845078c463ec21ffc6231f5d0b463118d4c84671cec11940bd87fe02f2139c9c720e108ce13982d1046608f450f8c091276047410c8b64859717f42f180e709a109ce11e8227045209cc16581d304322632165c2cb0a0e26b22bfc21903a515ee623806d18b513461ab810103050d0e1a1900e8493466c05a8a0e817b005439e80bd14aa21fc1248abf09a22e8a2bbd1790c0e12ca2b9c6231a0515c61ea90c08ac703ac00e826f035203322aec583227e43c421e454589fa30845a94281804a0a040d18b41260d15063118d68846708cc10b8c088a0f0a3453840db8a3e036a282cb3f0cd113c61a78772866b13c4008821b1092283416d8335152d13c610d85a089db31c413a8c5489d714a438f44df85d63fda265c1a30cd21c242b580f8898b000c00081a30e11017e4b5827900be2a5a24cd1531226309224bc9f91f61124622a891888ff) (ReplayFast.packedGroup 6 0x3e8c7c981651f3614940388dd306b2205c151833f05250d6684d89f908d63e9a0b2cf9301fe166c04ec06f1a8901ae31280d90386021c04e83591ca23e5415f806b1d7e0bb429782a11022226c4cb846b1f3101ae72882bf00d6059440b82a3067e21046a0806d0526373a0b2cf910a4a0f4486b909b02ca432c6e784ef0e62053c32283c581f60242035c0ff0b362f0c8c78d410a6614340368dcf0a1601aa1acc1c3010e036404e8625078a0d6425f8bdd24ba205c45084cb0542265c15f846b1cb5132e176826324a611ac76444bf8386189415583598796151c76242ab86b2205c08186a90a1a2f0c8c785dd0aa615a42b382ab0dce1b8c15b865f0a410d66286847521ae0d6426543c58386021c06c809d0c4a12fc03883c50a5a3e749298fab06ba0a4a296c625013a01c41e2851981f60f448b8882d08d602421e2cdd508d60f1225fc1c3010e036404e8625097e4a0424d862501fe4a0428c88bd102e2f0c8c7857905260cfc151871b056e0afc3748e5a8a33126c265d0d70f9e2f0a25fc0ff0c4a070c04380711baa0bce2cd9058813b189c3128f7f1ef2393415f82f31ef602742a38eba85e73de4929846b1f0502767bc83d701fe01c46e5904905e6205c44482a3067e08ac126809d070e3e0a179cf7908ea435c01280ff0d52068c4d7800f05e64c1a1fecd3f10fa45c21e2cdd924a637420cbcf8b029e3e3a06cc197254603640e180871ee6065c7b4808b256e3db20cbc1c3010e03645b940f39bae01b46a440ed85da4b9a06cc1c3010e03b406c80a10c4e4a8c7bd40d981da070c04383c501163e1c7cf80d91f35022e4b7810d0b3a022c13f876c81b3070c0438173078a03b41fe862508aa25bc0868d431f3a02bc64c84bf10da12ac6e880f3032e3e843c8886901b21dc43708916897f1154057827d12de11b4086929b231a0ee47d083650002424c2178a750c0a3b021fec1c3057e0f2c0458e52878b070c04380ed0c4e3dec312845b1efd0e366148a8681db03b495180ed0386021c0b981c3010e09dc28c40ed8386021c07683c51f123e9495b838c878b134c0b981c30a3204344b7891108aa23945f984ab0af20004304860f0f22130443484cb0a96286c330866509de1b6c116823709b6217432b906703f2088483581c906560afc2d88e5b1cb2393c1088e2281db070c043852d01da3e2495b8fa481db070c043852d01da4a6c25f84e881db24442bc896f08da070c04383c51f1a26e40768ec6878b134c1dc800104fa0f1422a810d0386021c95b8e4f1f1e325427482c1231a3af41b281a3085e29d41fe452d871a21b40b983d50c4e3ddc7c18f8104223aec61490bf150e45e419f8579226911a623481a308da195403f45198c4e145e69e806d1b9513e669f806d1b990e363138f7c82e71e6c22e899310e205cc1c680eb15c112fe95b84be89d318947c544cb88aa183c3c888690dae145a263c5f9071912ee08689130ebd126631288c488fb418c210844d8a22118a21bc05501423d4c5c68f328867007c28744278a4a432c45285fb0cb6217a20ac9c50d5604ca203c62500a90fc634d862907e10ffe31587a087e31054345854a86eb079c06385a4869f0dd459e42658a5e307445692c10ffe103c23684e88263435c84d8130812300940d1809122f212ec2d241cf885e1cac15586e30dce1dac32c81cf0662195a0ffd0db0a2501ae2ee83cf0aa607fc8fe401f80d602f400f4255a3d23a4200fc06b003e076c168806b003e260411e822704520a0412d823303b60e641888255104225ec4f08a1f0a7609941d8827102e2263435182eb03a62904331844f0dba195c21b89671b6201b48e942d3847a0b4a12ac01f00d6076c12a82d1875e08f41138229073227843168277050225741d88271131a288435184270ca1095600f806b0466116c11e8227049a20844bd8a1f04aa340472f8e631cba318420983ff1cd2149440183f107c601b46c7425583b608cc00f806b08b608f41138229073220844bd89e1143e0ffc16882810622099412d83b104e211844c690bf0d4613ec0e980e71482198c224844f0dba195c2078437185a17fc4b3825484b7096c9384265847a089c1148265003d0b4600f823d12f6089c168834e87ff01ac4c0801e87c7068c344807f18021144111828086ff35841648d66869f08cc6a6823300da376a19bc41308650c6e226849880ef1b6406a406b80d601dc1198e61003e0a7c9188e8c80ef287403b801f23e60a7c19b831b04b308f4140871d044e096436c8043119e2a6c5148663069e191c894433780ee007c14f887506120c6e91882b8861308f4140871d044e096436c88cf0c822a6a03bc06b046601da10bd23b1d9d01ae03583d3003e08f4614822906a218b4310828105be085c3518a7f03a50aa60378d66847301bc6ad41b7911622fc33b873f0d2a42aa07cc39f135101ae50e806a818f03ac00e84a1172501ae063806b04663ef400f823d053e089c11482a9202901ae8f9801f036e01bc1848233018e08e407c801f1ae635b427d913f10be219c81e84a7147a01ac00285591ae10c2606391f305eb01bc6ae4239818e08e4037922d246235c211cc0c7046603e60378d4e818f0bd411c801f047a287c4f08821018e0b8c1758a3d000a15646bd922300da382c6148bf108a2057419b80f903a5))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc27284551b9d139621884d98f2a4162203c627147e01521adcdcf0d7604842729058806b124420340058d5622840908dd100b6375c1ca8dcd0a4a189c02a80350fbe001417190c106b61bf46e987711bb10f861f083d50c460fbe2ac802087c30fbc6e681211ba237246eb8d8d09f614ec41a909b09b6136461385790a3e368c13d802d08920f84207917e8a770ebc6e981211ba222843118021033a376414b84591b450fbe2a081211ba20f542ac8dd70a4a363427d84d90a76217c1f78c4e8a83188c010453b8c4e0b9402a453199ca01bc6d542f385be2e2c0ef402185e614ec0108dd500aa0234298806f037a33d229dce0903ae38444af853083af14c41e8853b1c3a14b46ea802114ca386c2a08daf22e618bc105802f0dde075c6ff8de5056e4b2417685f28a8314b46ea853122ea008229dc7330a6214ec95187768a7714c439981328a6322ec179c01f08ba3752090c1210b3e0bcc4888dca85e7040c090862302fe3752090c2f31baa101c29d8dcb024214c229dcab505e714cc0818dcf05e6372a299c531143a08e2298d0591b9d14b600f808d00a9148e69d806d1b910e661cc828904e114863d685ad1e5914667bb849f1b95142e3118f8a89d315b428a44d7897e0a442f844cb86522fb225fc363149217c224acaa1092912ee114822b04822a8224ac2b30455086e424821b0da6194a22ec23d044e270411442e580220b92085c10b17a6117411581f793d60aca085c10b08ba087c0fb445d84ce102c120825b84b608a2182c3af10e21174121849506090e76297922085af2bbc16b438f9ac601b46f842b393760e74205821f152e1ca41c741ed83da2d2412086d9045507b611381ed0451010e5a4822b00860aca239c0231e2d11ae493899f0b2611ca025c04b010d10a68a3820b0d4e2a5c4ff842888bf1dec30641e794c24b7c7bd405d81d600740d1805d018e1dfc24681e70ee91136398843104f215bc3d24433803e0ba402a8b810541104620889f8883b049c20e842d803e023484f8054824f007c0468055093e10b400f808d00aa2afc00f808d053610e42328023024e0f6443c801a824f007c0468055093e049c79a442d80ae029c29b441d811a007c0154127803e023409392f11eba0bac2fa82b087ff49bc4d588ec871f0c4c4de426d8bea35a211cc62700a906ee210826d037648fc1e9862d07560e3c1fe83ff017e1e541ca823887ff3344818904315323f421fec8f309750e3e0dd923f084209b431683d30f2a34441c780bf1d1e01b44238d9e871f2a6473541bb88424a8c3ca81bb08421894136435d8c4a337a136c01f086609b402a435981f645c404842d1892a0b1e2cc90ec8557007c797808d1fdd074675e81d11d7a0a6c4e582ab05a2044a155c9cb1d7e28748d741d18c5a029c0e88029020e0f948d78ebe83a3368c95180711d7d065e13d8a5706d901ae035809d0c72070c0e841658176296a04ec08100d6036404e89b525e206f4312849b1f290276040809d00d5036603580810c6e219404ec9b514f90206040806b013a1ab406c80ab0831036604e90c900d50276040806b013a3e144c084e8813b0204035809d0c4e3de41e8855923b902760b983d500d648b431585590c4229f4086896f1222115413e8a1b08da15e405787910d4612ac31280d907720f240008ec52176068c28f86890e12052419681ac810301ac04e86ad0102189c0558f7c810301ac04e86ad0102189c0558f7681031ab4055816508ea03748d686250c4e02047bf91c71615059606e86250c4e3dfc3b28721128629e40a7887906ba1eb450b838f049e09c204ec06b02ca065c7c48ec30c4e3df49168f9b0a4e191404e419782ca01ac31286270556065c7bb923f1f150aae7c183d10581065e3138625032e3aec722808082cb01ac312862705560592160c5591f550aae312819787a215640de849a82cb3dfc31586a50e42156453c8c2902ca210411580f9150e09c20b2c6a5083a0ffa06cc5591f3902069168f7a80fb148c040406b8386021c06c806b1ed63dcc7b7816501423db40cb8eb90556160c03e833f00de1f8a0cbc1c3010e01ac06c8165032e3daa155cf750c4a06747b8419780e237243138f670c4a11f47b841658386021c06c806b1ed63dbc7b481651d72065c312846b1ee1065e0e180871ee611d47ba82c7049a1e6c0378d3a82cb070c043806b1ed203647b58f6f0386021c0b2807109ae37220b2c1c3010e3dcc7ba92531eda0f5c3138f670c4a3dc435480ff0c4101ae06c81c3010e01ac0508465017e3e4464b8f971f2605943128f95033a10847cc87951ca20b0475f8197089a418a0cbcd4100da373a0b2c1c3010e02fc20c406b81b2070c043806b1f4a18947d486271f0205947cf8f8d1f2e065c5ee86450a61065e3128fa90c4e3e047d28165032e14646eb419780e23e5a0b2cf8d1f2e21d407f82aa80d7189c31280d90386021c0358f771f123e1472781651f0e065c6e683fd06b23af45ee82ed17990d667bb83591f090ff67c5846b1f1d0d6608a806f07f9065e0388f8482cb3e2c2868875032e1cc464a80ff1d7a247428f8103178503fe354850d01fe0dac8c7853308be0d94216863f11d21da4330406b8c4e03640e1808700d63e4c7be8e55057e05947618bcb081e01bc3ca8d4482cb0afc3138f7d0c4a) (q (ReplayFast.packedGroup 6 0x1094078c06d00090126614869b009202b43968221076a102a067c0cf01df003478940cf81863de405a91dc8187030c006d1f31ef208f44108c97019e3e14006812e81d71e5407584211f0903ae00b83d108ce1edc7c889cd0ab23e5a063c4310e62184c78986251f2a024405a809c812327143688278801b02440068f9081231aa47ca862301e1003600682331ed500362698a1d1a8200cc30f80ef1d7e2ee40068f950d4e1a94075806d01220012006c0ef17723afc30f80c71f0a00b4006862300323de2063c1c30066031c078d1f31ef103be8f98f7901e203bc7c240f187e6027e7c285271ca2027c7cb82ed0a563e540788f9705da39447c285270832115c92c8c97094e004c2ea409f8d4a3e541618545192e28fc04f40f19e26149c30d86a51f2e0bb42af87e5081e086c7898527192e031c8538f79089600642ea40ef81d6287406140eb814235040368005005203ac7898ab11ef2188c12c8f9481d735040368005093e01ac35591dc819f03ac0678f9081d7189c78986231f2a287435483d71a8203a6036862106120012067c627018f325c2098e5109f622947cb8f130c460a7c7ca40b58d56010204fc6251e25025e02581a08113154488f400f801e012c0064079830602240be405d810a1ab47c1404b97ae00240d2804b00ba00240258b85000a01541e883d50c4e01c47bc406189d21b8a02ec09d08e5014e1d68f10801301840298009012e0174075861f0c3a027c11f82ff02b21ca403c8ad30e1d027e07585f080bb002403080530016293402e4097811a0024030805300160f4c526805d0055002603080eb00a60694025809702b2056c04f81a307ae002400583d3019e29cc2f2854a812f03ac02580090016089445a807914ee051404b809f86b60c4203cc009035e05040674061834a018402a83d107aa189c03c8ff7229e3ec203cc0550c4e0f5c1e8852d07a601e46ed8faf1f763ecc54e8fb880f30154313852d07a20f4c04f80711bea37ac03c8df6813f0f5c1e8809b80e237ba04bc00900160564195814480c30184121892a80c3014c0308097013e026c4f582de813f025c29681a507ae0f4400780c705be0de41bd837d013e0b7405a8176818f14b402980090016187c30e82ff02b21ca419881450e1e24dc34d90a081370bfc0ac809a816b1704581851506ce17fc937822e81371ca419e4097843a018407780970786091a04bc6a305310186296800f00c20ef4077828705120a3404d80970b92261c222406180c2080416f406180a6187430f872905fe1c4c29c800b02b2171c0aa806102f22102030c05302b2002400792570016003c07883cf032a060c111835280a7012c30f861d001e014c1d983c3018e02d4394815f06560184386879b126e1a0413840618012014c00781a5018e02d40af832d0656019c207806101e21ca419482e30a5a0eec30e851f0ace03a407c864e82bf0f4c39483d70012187c30e871302aa2bfc4ab815f13b103e6401824d13dd03a61e983d70e162bfc47483d707a20f4c5818be3031a016446a88d111ae1afc39a901e816b0f5c30f83d30c3a03a41d0871302aa153405a87be81d30ce419d8224818f06941eb804b07a6154418a80c701d2031c1eb804b034a0c541e891bd07ae0f4c2a883d10325031e1e88bd507ae012c0d2831507a61544063826f1f8a3d14174816111b1031e1eb83d12395014e0d283d700960f441e980f90aa20c5402980c702de06a48e581a507ae0f4c1ea82951f8a408480a82e90b06236c1ba823f09ce417214ac1a504df0f4429388d905d2475a0d4c3d117a905be0d283d701f2012c18a83d30aa20f44074816f0327064c8df8eaa83270f4429288d905d647120b7c3d707a246f2074c3d707a20f4c17888d90a5e14a48e740c7834a0f5c07c805300960c541e9855100aa03a446c8193018e05bc29785291f7d05be1eb83d307aa3694767816f1da1064e1e983d502c2064c0d485251dd201c46d441a987ae0f4c7758dad1e06155c77e82010929064e1eb83d307aa14bc294900f00e237ea0b0c3d707a2058488583d107a6149c94b416187a22eb2074c3d502c20bac074416187ae0f4c1ea816105e21eac8e48ecf02df3b3454e8ed882c30f546f380711f9d03a691182e900e236c2063c3d707a6474476b40538a5a03ac046800907a6014c0d480cd04de00aa029c52d011a091c07580a307ae0f441e9800f00ea014c59e85c903260aec015856300460b7c53d8295018e12341e7816f0ce6252446680e911cd03e63cd804b0012003c11f8201154203e411492a50732058207cc3d70016187c1e9861d050e088c16f839f074a0e9c07c423f801e1b6411f834f045103e622380f887430cb4195822486670ccc198822486b700241cf83a10199081e05a8712809718740254035847a00d460641219bee37c46f692531be900d61038a8b03a5001601a8dcb000a14ca01ac03507a200140908dd106b637644b980dd029e375c0ce84ef1b9a3bc44bc435b800a373c1ad842109b10d6e01a83d1000a373c0908dd11b9a0d6c2ac8dd686b71494208840f09b100d6010800509ca0d6a002c0051b9604846e8803500420f846e692b71302375a1f0c035004200141fe8dca806b001401a8dca800b04846e884070c46313c01089811bae0f843558005025e435c9218dcc89cb) (ReplayFast.packedGroup 6 0x6ae24f8eaa83530334080808702ea028c0038003014a064c00580031dd238a40d484ed2086189477789b11dd906a683d806f1a3505d60e88eb8819b02ec0438007000606a46898d15011a243c1348c2902ea0acc5a7898b019906a60438193035201bc75f41a98326002c0d489b1035601bc75641ab832601bc97c41a9832604040d4806f1d9d06a60c981a900de3be20d4c193034e2e84312806f1dee010477941a785d6000c29292ad100222840f186fb03f216520c9c1a1032506965128eb88343000c13e827f11c9064e0c9813b1d76007c0d08ee513022bf20d0c1931c4e0404765813b1d76007c75482bf10da3b9c5ca82eb208620646378811102e226c0ca92c91db506561d78907149e3b820c9c05b000e000c3138b7b003e064651281031d81063676880a11d99062619982ba830b01bc68f4183966601520bec2f10a5e265a0bccac3037905be13e800c82bf029c7bd413b8e02021a06ec29b07e60274054c0710a3100fe11e926f07fe0eec1bb84ba806b02ec6e691fb016500be02f803f02be00d45f2813b011600bc5ab86230a2d00be01f80a902be00d42d180f9005e0f5406e813b0116188c02f8b4308da3e040b78ebb01f6069a0b7c0850d8d04ee01f815f006a0f5406e8a0a815300bc1f9805f146205bc3178087128a02a41a09107027505be01f805f14623d9c0b783d50b462d0c06e8623124a3dc20b7c03f146221e405c8d3a82bf269c043413b8276150c7d8413b8b2201bc1fd40f9934e04ea054ca31228e1a9c07c89450c5e082c528805f0b462d0c56c80a90cba07540e9800100062a2c5238a7102dd04ee01f8087027600d431381e6805f00fc017413b810e00fc0af802e807f10b400f808d10da28c401f824b027600da0a7cf2318fe024c790403f803e023401f805f14623c7c00f886d011a1074798403f803e28c4046886d02f205f479e803f0182053c22f84ef084e3d3a0bec01f10da14fa0bcc52d011a007c518841d213e0eb4790819d17bd057e1d6805516ae00d2093cf6d00b63d9a07cc245040a2dba01ac879134e017c05c8134805f21e407c802f00be049c00689af01f200bc1e98035220e033a0a0c02901420f4c0d584b105b210342678190824f03e401783d3006a441c045862301f200bc01a810710f2017c28b40358c5a03e2017c0870c7600bc01a40f980be03e409385bf02f2050432e808714a2017c054c62f041602a48cf864e8283021c518815f028205f45a185a315b222bc3e9820b1412000c0e98b6f06e205be88c81830bda0e0c331816f0ea619fc2f7414182be05020bccad9069905be1aa875307520612093c127047a021a093c439024e01d40a0c05f146243fc0438189031a0504356863915d2076450a82db0ece05bc3aa4141946243fc043805f0312063421480870fa6021c02f8003028205bc3a981790ccd06361a58355174a074c5b7837114110626278814e824f017c093815f1ab9049e0af812682fb451c043415f810e00543e94127824e10e402f8a3121fe021c6b6805b0fa6451c1058a0902821a9c0e98b6f06e205bc57c4127824e199c87f80871ada016c0a0d1470e8e1d1455d41279462021c3b980151512199c50a876705b504260a0800c81f3017c7bb873301f2057c00640f980be05047bb405fa16e03e451891f3010e4b7c093800d00be02fc084808080bf03e451891f3010e049c02f8f69033a0362084c0f9024e47cc043810901b103e6093805f216e47cc0438f1101f211ca093c05f216e47cc96f8a31011a008c0be842d0056049c7934187886e3cfa0bec08d1e7a160407cc1091209017e8f983f300be14b4046909f0055017e85b83d123e6021c02f838b0115017e3128a3123e6021c07c90b707e63c3402a809500a604241f8844d01160f2c71b805f18fa15141778ea481f347cc04391f30082028486180f9005505e60d9911882ef1894787416f8cce198c26489e682c30f4c83a415f87aa3e3c5a185a30a16441c3148559031105161148347017a188c045828108a213e20a0c141143a2bb20a0c06f1a7d03fe50f802a8083010407f8874808348b402086a90a1a0284081918f06d617740e78552827f410c81040418d52010207ec0fd05c1044e0878d6109ee3462087cecb1f6a3ecc7d88e451f7503e604680d8818b03140bc822a81df189402940eb84b6089a06cc6250115033e311808a8187061c48d860b021d022e045800d0186031a025c04b24f9030e045800d0936287478c80c3170a01aa063c0710009030e045800d0a06126a05cc06f001902ce038800c811702cc0458f9c816702cc78c83c10405027e09f80b88117027c04540b381863dc4059809f1f3902ce06180b31ee1030e14d806b01163e743138f7f218619c2045c0c31efe022c64d82e503e5022e0618f7f1ee2022c7c5841309a60f544068b01114a3b147d4862b0c4230a43138f19047a28f41a2813f00f6281428284c481870f046a384911e32027459980f0813f027c4b7891117f64a8c23685791f5242f47c5409f9efe1e7c11e81f281170ebc14d811301b23c62024c0a101150036077800d1f22012435491dc809303bc20c804900823daa024c0c31ef247cc789829b21ee18a4035400d801a3c4c8ee80c31ef2003478983d1019e01ac2ac89c5018e03ac6a08f6b09a6012404f83f11d7e))) (q (ReplayFast.packedGroup 6 0x3341748057000e149c52e8b0b10be219c236910f207a129c09281e5112a10ca031ca9509de000c1b78007014a033402b805f00c6027452e909b1789027602f841d00060dbc2248a9509de001c052801f013a017c06682e900ae496440b909b00de44fc6b9409d80ae01540158f4704d221cc2ae406380be1074277801f00c6027402f80cd05d2015c92c82bf102e01c460184412136044489f814b198e22d4701409d889213bc02b80cd022a001c02a802b1e8e16dc2ae846d234d018e277801f00ae017c0668115000e490458582bf08da01541d685b7234d017e02b805b00be04040318faf0c5a287c78f84d30276049c0468fbb019a002c90f831f1f7214a4178809d213613744fc85790b12105c071816304a60b1204ec0cd0202015c269813b00be049c02d800b00c63ebc3168a1f1e3e487c18f8fb905e214a40468fbb1002228456a89971f69018e080805700b6017c50f8f1f09a604ec093808d1f76033400580631002228490f85591f722b540be8fb480c7033402b85270202016c02f8a1f1e3e134c09d8127011a040c7dd405f943e015c269810104fa027402f8055075a3c8c13487ad02bd017e0668057013a149c269827d00c604ec08081a1001a324401e89f900be3dd20d0c05709a609f403180cd0202002c046815f194639840fd8625247606ca0afc06302ca027403780cd00ae149c0808c3b02be356a0c4c1bd1aad027602b80cd000e000c05281010276018c50f800b1ed23c8465081fb1cbe48ec3bc862507b9018e0038003014a04040d080631f7a01bc83d8d4e80c7287c0318055075a09a4487909f03ed018e3988431000e000c005810100ae033405280af09de068404e806306322c2c52e846d0c4a217c887903d20f6062452187ef256601bc0d9cfcd0ab23f3a0c4cb2f03d102760668057143e04ec0808f0d013a00340388005249e2c2a0afc03d13f1040e84d81f5092d015e081805681f303940454057831203e409d81b3039e057c02b81879e7e007c7c3415f8276061c0af8f86830f007c0c341cf8276394c00f8b88836703e400380030c4e073c73880a51cf9062609d81011eda398c00f81b31e4903e60808a1f01f23c940d98e6281f3081450f80cd001603e40f98b891d2e189474981891d2211ec2ac8e94831307cc1028a1f0202033408a8b8905d2002c09d86251d260fcc33586271ce209f43e089b104ca3a1c3a8852f0aa20c540fc81fb038e01bc6cb8a0118ce062468441f38366002c0668a1f040a0ba429e81f3054a204481e889b030e188c7aa8ad513623d5a0c3c1871e65081650f813b1ca602540d9c6270365080635280cd022a0404001862b0745061e0e781870401080e1d78026840303341748103003e3d545fe8811207a14f4314810103ca078c12681f900be43dc4dd8a970dfe1ae20c3c0cd05d2007c0e781030a7a07cc1528811113640f48228629030e321c2118f3f03c607e421883df054e3d5a0c3c1cf003e008c0c380cd05d20a94408910f003e14f410085131ead080600589b083e72df402a41e7819a0ba415f82a1102e11045de862503f207ec0ea8cc283b3070c04380d8839f040c0d9c10103663ecc080827d02ea3f240378b708367070c04381b3039e3dea053c62b014e033408a80030d4a1c840ec41cf8386021c13e81cf001907660aa82490e25073e03780711a8602ec00241b3857e033417481b3039e07644188ff083b303341748bbd03f607e415f82a1102e11040ea80cd05d2332403785f518810756003800308621cc439c8066839f09f40e741d185a20c6a0e7c08d019a0ba480082a10c4a20447fe903d113626047ff83c715aa3fea0d9c0cd05d2070c0808007000606cc0e78bbd03f6029465f84310f2a0d0a0e7c2ad1fcd06ce06682e9177a07e40fd827d019a0ba40018fe7196605c413b80651502090c11b8aa28307060c01b41af80aa127c2c041ab80aa127c29b41a980b6040403583af01ba00320b4c91f02d215d454a41a59cee156473a4193968a44420c8c6251cee260473a40fb8f3644c4438868302e5033607d80cc830b0154599802a819b001c00180cd030a007c0c88a251d7506460c2801f000e000c02d8190830b061406681930016021c0d281a91dba3aec0378d190c4a15842fa82eb0ab23b920d4c627034b03345bd4185819a040476591c30202001c001801f034903360668193000e000c0d58175019a01bc0038003014a346a0bad07b02c90336066810100be287c1d6806b02ea06a40c2807100de36cc05d8d248353033450f83ad020201ac0ba806f00e2345c05d8da4830b017c0668a1f075a04040358175030a06f431281a780de34820c2c00b0ab201040d380cd143e0eb4080806b02ea47242fa8184834f033450f83ad020201ac0ba80710d76002c0018583255e20bc95d8475017601bc28490ba82eb064c080800b00063b3c3128ef70082156477992af1df1033602f80cd032604040038003143e01540d7926302ea069c03881aa834f36ac6d280bf1b5105d60808193019a287c04381af0082498c0ba81a900e236946d881a71b5906a608081af0082064c0668a1f010e498c0ba8baf1df2069c779417582ea3afc76481a91b4506be0668193037a14c403680711a3906ae0528ee883533b0454e8ec6819b000c51e8101019a06ac0d4849f1d99) (q (ReplayFast.packedGroup 6 0x14036805a80f70154599847280cf019c029405b80b60a6c03581c3010e01ec0ec9263256e352203dc29b046a01aa02dc29b00d62ccc1d781c3010e47ec69f403980723dda02bc05b00ae3e0a033c29b010101965a1819e8013007c004404b8006012a031c0870849015e3138f1d00ae28fc64e405780ae188c04586271e3a0f5405e8d4b01d2189c1ec806300763e3a031c62301161aa47d089811f5a104c45284fb1cb5017e0018abe80b7016c006817505cd016e02d92a31f1d016e02d8fa107a247cc78e862505824adc7d6405b8082022c8f986251e39015e02b80b91a95015e50e880a807700e401d805b00ae000c21c802907a62424050862304b2022a02dc039007a00ea02bc277001900f624f84728077015411e8055000a00ec05983af044e08a41cc803d1812033a01ec3af007a067403d403d844e0ebc1148399067e09341e9803d116e074c15b8523000a0a8c03680f3094e352c6a28771036d00f61d7807a8077287402a4039800e0ebc263862d020e145a003c0070a060e12003c00d000e002e01480c6800f000c7b3800d07a603747878909135d000e017813b007600e402b84d302de002c01c803b0276000c309907b07d1000e003800b007604ec0018a3d18f9001e09d803b00c600e402b84d3019a00f409d803b000e000c01c80a51c9e04ec01d805b0116018c01c805f00ae134c066814d09fa03843e5885d227e05ba02dc007000600e4052803b0276017c02b84d3019a045408080650066016c3ee816900ce393c0a68085062a2f740448f8c810b03340a6810100ae134c08a803900061f7400380a502760804053851f04922bfc8cd89830bd20b8c18790a7072e1f440c087b50f96030c4be406780ae134c066803900ca018c01d813b007b149c01e89f902dd016e031800b000e000c01c80a5007604ec02b80cd1e22014c01e805a80cb002c00380030072029401d813b019a045450f805300aa31f4057843124c2349c0e880b880c704ec01d800b143e3c7202dc0cd00ae149c01c803b0276000c52e89f909ba13bc00685792242309408d90ec8017015c01c803b0276134c13e800d00e2001402d803b0202002c035805d84d2243c4d8812a80b700ec09d80d8807300ec09d81010072016c1f9808100b60fcc01c80fe80b7015c02d813b00763ddc02f81a9143e3c3a01cc03b00ae016c09d80391eee0ebc0548f788073000c02e8039019a015c293805d00b604ec01d8e4d00be040404582c30a56151404283351925017606680570a4e016c09d803b1c9a18a402f800b2182018c7c1805d220e14ac04540638e6604ec01d8057019a016c78785271c9a017c00580631a7a01940768f810ab22842032c03b0276015c02d82bc80c71a6c00590c1007604ec02f805700b6134c06680f7226221043529217067e0214843403b80c60194033806300ca007c02b805b1c76018c032803b00be015c269842b00be027406682e900ae189404687ff102a0a8415b87b100ca018c02d84d3000e39e473a8297246639da04ec06300ca00ec02f80cd05d2007c02b805b09a604040f18e3b0856019c0fd862d1782318c6c8810708c9019e01d805f00ae016c269842b04aa0ebc7378071093e364201dc05f019a0ba400f805700b602740f281e30076205c15081c71c7500ee0fc824d019a015c293805f05d2016c003800321ae110c1fb8b0f13a6048c207846d033202dc0a5803b01aa019c629409d819a015c293805f05d2016c40087ff21ae110c84d881507ee2c3c08f89d314ba1374150855b095e174c2d486cf0325019602f80cd05d2015c0328527013a200481e8806813b007c032809d075a033402b805f05d2149c2af83f908da1eca04ec05f00ae03343d382e90a4e157c1fc84af013a156c058805b24b2040c40888170836443c81e909b108a274c0f284dd22ae174c1c8406580c6017c06682e9003e015c02d81010016038c92c8811207a226c0818625177a07940fc81110c5a01942328cb1196e0c7c05f40658c5a0234031805f00ae016c06683af00ca401c5e081071bed01961d7862d049a015c066806300be016c0038003020e25743cd88dd090628841c780f5132a0a5c032857a8223017c06682e900ae007c03180e324b2204481e81e5049a226c02d82ab252a04447f289811fda13ac56a8fe88223015c02d806f0f363572081c05f019a0ba48b740e380ae016c0d58f2e80c7017c02b80e3019a040c3d380070006029417484d30016018c0469259057e079c5de881703f207ec220909b03aa331c13e8cbd24da1564662406380be015c07180cd02061e9c0038003014a007c2698111190610c40314111803e001c00180a50056017c02b80e3019a040c3d382e90016053458a8f4312e63d1c08885590901044602f80cd05d2007c02b90a7221e217c4fc81851e79040e0718057019a017c174801f00b6040c293809d03960fdc85c883f0b521f5440a811f13a6048c15082a507120c8436781c706be055c59b818a8207015c26980cd000e000c052805f05d209f473d806f0bea3412071c05709a6103c031c27d019a2a54277809d000e000c052805f05d2007c0318e7b1e7a496415f88171806110465e91cd03a9018e02b80cd152a13bc04e8003000e029402f82e900c61074742913f10ce129c152806f067e2104682409d80be) (ReplayFast.packedGroup 6 0xb428d90d901ba00ec2528a9904bd00be0048e9b000a007c2b2808d1d3a10e400683f3153a36643138e7307a202c463481fb02d60d647174009800a007c2b2800902720024002801f0aca48fc30b4009805e001400f8565006a00e4722800907a2189401f92e10ab238c201fc005005e00d401c8009003e159431283d11c8a160c23a808d00e201bc85d851f00a6103c1fa8327107e112443184db09de00fc890405388ea160c85d851f003e159403780710c4a3914046805310aa218c26d84ef2246005c91f8d0c80a70f4423a843d08920dbc01fc0171a1a338c67d82570aed0026002801f006a00e42b28009005e39142c184750dda023431286271cea0694713872114f201c485d8d910a3e0bbc0d182570cd212cc0ae80d480130014376801f0aca189431381a50012190a01cc005001a007c2b29311001a001400f85650c56189491e8e92806b001400f85650c4a001400f85650c4e18ac01a8e81247a39b201ac6270dda001404683d3034a48fc0de806f1a1900be002801f0aca02342378005003e15940468627247e39e2006c005003e15943138035005e003401c4035807e00bc00680050142007c2b28053027200d43138e6d1cea39bc23a81cd1c4e03f491c80711b2100d602986ed007e00340508005003e00d47368e5d1cde0bac2ab8475060e36440e6851f00c6389a029c00d000a007c2b2808d091d00fe017800d006a116c73a4035806a001201cc3d7034900d600f86270ac900360208005003e159400688f1000a007c2b2808d008200bc338825c805f001400f86250ac9005628f8062802301c4010400d8082001400f8565011a06f2005c00b00e23bca005cda91b5a19bc6d84005800a11740438004800f435431e8dde800b00440068015000e01bc03880390009001e008800d018e005401a802f00161aec00383f3007e004400680671e1a014c314909f121e09a402b803d067e160c75285270fce16ac8438f1b209e1dbc17187170e1e478c2b4854c80cf00d4017800700220034033806b0c52427c487826900ae0cfc045806f0f363452045c5830a4e0c02033c03500d600f60d182690f3601fa01cc081016204d200ac011001a01c400291f3001600fc51e801504b100d60178011001a28c402b858301ea0064005402f805e002c05a803f17fe002c017803f002200340a88812805f00fc7b6800707e60044006806f00e2350c0028a1d170a019a005c011001a01bc06c808b005e188c0058d3c805f022c06c802f143a07c2017c0d9001747cc01781bd1a4d001e0038011001a002c01a40198d56010c1d983c307761b2416680cd01c20cfc19787590dce13bc0a14007803200d4003803d00a9001e0038011001a00d401c806a800f00d4008800701ba00440068071000a0d5c312808b0d56025c16788eb0d922a1c4e3923f062d00ee1ab841f028212e4127849d09a9001e3138006803300d40e18011001a00ec00c805f018d00e624f80c6806b035c01c8035017234fa06bc011021102e600880b881a718a4425922d025500fe07183d701ca034c07680e301161894861803f1e1d034e077803301c6249c06b80f10c3603d4942826901e6090c34780d30d2503d600880c7001903ce06b80e3124e243c13484a1146626ea078c9c501c5035e06b80e281df03b407183d7124e03bc07292850116189411e8f0f089a31f2077c0e301de1acc354808b0c4a00fc02a40efa2c6038a076c0e307ae188c07c40e981fa010a071c0a101d2019c07680e301160104008800d135e00440068a8914260b5411d80c681db038c04580a10c4e014c1eb86a90c4200440068309018d03a6071808b01a20284074805301c6022c0208b7281d3038c0458a1d0022003403780d11a75038e05080ef143a188c008800d23e626ba039c29d00e5000e00181b8801f000c0074079800601e2070c00305e5010e001804281bf000c60040dd80060f9206ac00303dd033e0019306819b000c0ef40c3800611c205ec003041d02de00180de8167000c34240b1800613ca054c0030569029e0019170814b000c271409f8006445204bc0030239025600186888113000c57240818006025a03dc003208d016e00181488023004403d8081012a016c85f86250c4e022c7bd80d108aa25bc03591f9129a1f6a040c00302fe000c02d83db010201ec3138088813b113c35091b911ed0226050805508d6014a042c27b03fa08a2040c05b0116257c0bb807b800608f405e822700f6116c04f407b9852004402d823d09223dec311808b017a350c140845101e10046008805b88ba021a008c05b00f600441ea86250c4e022c0408f6707fa15647b492b71ee5020602d807b0c4a0344045405b8466124402d80111ed23d9c311808b147e0a7c6488e4b066e3dca02dc1c3092200ea008c05b0102070c11e849100760514008408180b602042488010810302240408084811328fc02d4085810a2604067408580b6287400280f300da33fc19b8c388103016c04080110c460b4c04540818922016a008c05b038600ec7bb8a3d00b60a6c00080150022324c726808101160b0c2a28ebb068a145c00181a3097e1a2460081ad0446086426581d28103000c02d801507aa15647c08517166600bc1f18f7d00ae084475d405b80f6189c03d805b053601ac59983050a2d016e14d806b1666)))) (q (q (ReplayFast.packedGroup 6 0xd940a38a2b04e61c42034c98100b62fec90f405b80b648b4004803900b6189c13b800503b605cc1ea801f0c4a01a41b485590c56188494a8acb15fa09d401284c5034630a485f801b02b6056442d807680d30afc00282770c4a1bb40ed817307aa21bc4b78455077211b424380011316260404280690c5608b495f9017206607ec5de81c905d21fd478083e70346176a034c96f08da115443782bf0c4a09dc002886d1436021434a822d00d204c43fb888916b607240fd81dd0cf2336a034c10d10de18940028cc303f62ef417182e9217e3bb40e2815280b7189c312805b009201a422d900880d3012401c827700d2116c94a406980120afc00282eb0542204444d903d208a18940f181f90092116c0398d0b07be3b8a02dc005001200e413b81db02e601a402d8fe9200a0b247fd405b800a09dc437805b208633041648cd280d30afc002886d0c4a01a4437891112de15e4236805b05d6410c1508811102e41141b0909b00d60b2426e8cc70a5211a4638406b88aa335465f918d0f0a0fd202dc3b900021154086886f000a18940ed805b206a335c8c681fb06ca2ef453a82e309c2098a02dc455021a0afc312805b203a46341b2842f217e054a02dc96f08da24442bc886f000a2b2c85d81310a3e1fdc40b8b5b05460b8c19f8229045608b406581c900b631ea034c0050536007c0348fed1ffe2b2c7728c2900c62a1c28f833f03ea2d2a034c00510da0a6c00f82eb0542204444d80691fce40040be8997002a3b7a034c00505d60a6c00f82c905560a5c4cb80151db500e600281db02e600e403492a3011e01a403589b50c4e01e4043c625004101e600281db02e64a8c31285b280d70024002806901424a8c0ed81730c4e4a4c15f886d00d6204481e889b00f20bac82180871be237dc629829708b20652043d0df00da358a03cc0871be901ae150881905d21164772406980720024035806900f2022c3138005012e37ac700886f2086315204bc2bf000a076c0b9851d10de025c66090432035025e4b7810d08aa12ac26084c310d2198433286db045a195c0fc85e710ed022e00281db02e6353c0368ddc80f300e40358069011601e400281db02e6023e31392da80f300140ed83b102e621b400f804910de24444b7810d08aa239454184ab0002183c3c888690982152c330866509de1b6c3ac82370cae41ac11082730b620ecc03c833f08c224442bc92b702863f8a045c00500d201ac0ed83b10012007c15f808b009221bc4b7810d08aa239425580010c1e1e4443484c10a96198433286db045a08dc32b81f920d609cc0e48bbd0b621fdc0988262811701a4035800503b605cc4368627011e022c1c7408f800a37d4164845b1bdd022e313808b00da35a2045c6270aae021e0368d6680d72604034c00510da1ddc0ed8173000a007c31286270b6622ea02bc21f00d100e600281db076205cc3cf83570b5a08dc57d80de805f09dc015400980720024002801f0aca00bc02b80050c4e18940c88e750592034472e4057801200140ed817300720fcc00f85650c4a00bc046886f079211540358e311436027404286a3032e09040d6808f000a007c2b28625001200bc01c83c91c6200944b7846d122215e473381a300ae42ec17f851f00b501ae004802f007226040688057256e39a202bc009005e00e41e4886f000a076c0b9801f0aca0b240988c6b1c66343c40081fb00da07846ce824d00a7068c03f4039800a007c2b28627011a00e474281bb1cf100e60048005003e159431381db02e6014c4378e6d1a0609dc01c4053801200140ed8173003e15943138625005e00340298e7f1d0239b44c080d11222397c2bc8e83000a4c0c433888b11461e7426e829708d21022029c005003e00240ed81730aca189c951801b1a06017c01cc06d1b210026002801f0aca189c312802f001200340468e8f1d123a2c73783d10ab23a343b880391cf618b42108a990f2a398468382eb260601b44518d95122a1bf201cc005011a3a3c746877107a20fcc29285a71b2a02c405d8c6503f6305c1e28e2a806b18ac17c8729015100be004800d000a007c2b28e8707aa00bc2ac92fc805f00240068e87000a007c2b2808d1d2e3a4474a80351cc60bac31286271d2639c41fe886f12de39f4633846d005e155c0fd8e2d1b2e005482b4035801a001400f85650c4a0344749402f811a3a5c0e6862708da25bc7384009801a001400f8565001200bc7488035000a3a540468e971cfa11d40e68e2d087218943138e931ce20f4401c8e630aae00fc6cb40398d5603f402180711b2d00d61e982130c5a398c3128a991d2500be002801f0aca1894004802f0c4e00d4029803900ae494c128807100d6023421c800d072a39d47188021037a0eac01d406b9b263a0471480678d5603a202bc005001200bc00f85650c4e00d43128053007239dc05a8e9e80a7001400f85650012189c0298e7700e2367403780bb1a1d014e002801f0aca002405f802f006a189c21c800d011a494c12880711cda364c71483d1007f02c41ac40399cd23974733925304a201c472f8e2508fa363a01ac627000a02347518e7903763a1423a852507f218944218ea101a24c0c735402f800a007c2b28139000a007c2b28009005e39fc05f8e650c5a0f4c74d808d1d3a10e400683ab084231a40fd816b1c5e) (q (ReplayFast.packedGroup 6 0x144002807100de023c17b80970c361aa404e809f0a5e18940108269121e0cfc054828b0afa2c5a054c625000a02340c4921e813f1f3400282e90c4a17d46c2409d800a025c354805100de018404680a10c4a4a540de8d6e812f458c047c3d7011e1adc0b6408f80a20184002808f012e02748ea808d05e214bc3138fbb060e3ed204ec097011e0144030809d000a0ba403786270bea0a2c23a8d62813b0014174808f00a201bc03086271185025e0478097000a0ba4028806f00c2028431385f51ab9025e03080a12425023e002805100de01c403080a100820024049808f20a9024e00282e90c4a2ef401081fb01620594622408f8f9a16f423a808d039a4822045d28109ad0186002801f00aa018402d83ac80c30284002801f00aa0184042cb8500550186002801f0142059c028c005003e0144030808500aa2ccc1d6408580c221b4045813d011e022c042862910ea487a047c6b722c6022e0178060810b018422d8084811315c4017408580c20214017886d026502163138061010a00140178625124e32dc73a904320110216030802f10da042a030c0610d52010417b806987ae4304013406185ee0184977800500c202340288ef500d20024312902f205648b481685572086008403ec0b1199901a60028061124e11348b6406180a2001400f83ad00aa016e487826901a50146002801f0142014479e86250c4e404c0208fe480a300bc002801f1666015443680a1027a045c94a4027804e189c02d8051000a009c046802f00123fcc8038fb5057e10ec916804d1ff5016e0288027000a016c313839b1f69016e013862700a200140178ff31f6a05c403782431ac5014601c8005004e02340178009003e016c31380511f5e3f947f782bf252a01347f6825105d62f341c98edb0a3e018c6f5404d800a007c31587210d4a013417182a1102e426c89f84ef22aa0ca43734051800a009c046805b001200bc01c862700c20afc0348ff91dea01f46af80511fee18ac39086a5010a0b8c026c1550e1e462c02640858c5601b41508ded102240f447c81e50a3e149c1268bbb06c63b72028c051000901f6002807709be17d2034c009004e016c0028039005e189c030808d003e13dc03e8069009602141188cbb00ee410c806407d800a009c01c805b0012189c03082bf011a01f419f83cd09a601bc002808d005e0e34089407d88ea0a8c0378811102e2b7c56d8d69208a215c84d858320760fd421e807d227d0216002808d09a611d42c190bb0a3e01bc038802f00c213dc0428ced00e6044a042c625000a0234017806900e6048403b802080d31894002808d025201dc7714061800a0234269802f1f623eec087847500e2160c6ed806f2176353428f808100e5016e013862700b63ecc916802f00723ebc0138005011a3eec7d884751f720734765921f0d520f5c7d88475000a01c46ed806f034600946a680b30f3602040fd824d176e033a02dc0050072009c046802f0c4e016c0309001245a4034175806f04d9018601780270072001402d8627011a01a495580610e9201de186800480c3001401c8027005e189c02d80691fce3ffc981884300c101a60138009000a189c01c8069245a3fb48218393195e37ac04082f480d348b4002802700120afc313803900de018441f8843102a4c0c1518acf1acd0186002903b0a3e002423a862700e201bc030807700d2012c0398c53208637d2034cda7010201a203bcaa7000901ce0178025034612cc17780950c1e17fc0ae84a300ed01a6772904318dd0186002801f19da359c03181cd1a31016e3138005011a007c7fc8ff11fca48b47fb82eb0aae4c0c3b88ded11460f1c37e80151db900e601c802f0012009c232800500b6189c0308ef5196226d48218ff680c3189405f89b50021016e3138049842a376a01cc005003e00bc232805f00360024013879b1082090c126833f0c4e00e415f82a3102240f41e980050c4a42cc6588cb70ab202fa01cc005011a327c7da8fbb03f60784868921f036e26d429a4027805e0024002801f0b020154011802b0a6e3c9c013809300be13ec20e801b0a1e44fc43384a7260621047ae833f136a0a0a017c005003e00e40178054807300e413b805b00d2015c024806100e641543128fdf256e3f52039c07300c30014436803904ee016c0348057009201e403086950112475490986270a6a3ed47dd8fb32592222445086750cee05f4236824d06c63b2a030c03900f2015c02480610eb20214044c4550b990216614800503b605cc85f80e710da00e413b805b00d2015c02483d523aa484c3138fb51f763ecc96488a1117a05f43438ecb0af21fc2030d08b00c101e685f885b058e054a030c6070e56018403c86e50dd6186c274864c80f3001400f833105ad018632786570c360182024c45b009201ce02b805b243d015e068803903da0eec00281db02e6015c13d8a1909a1015e2d6800503b605cc01c806900d601cc0f6801f06ae027c03c861b06da032451d808900ae006a03cc229013e197430d83bb07661944360864c80e707b41dd8005003e0d5c039801b0112031406f4073a17e166421a815280d700e40f683bb000a076c0b9804912222a0c1ab89610b5901a601c886d00d224444b7810d08aa121c3ae89811436021431586a3048201ac2c7815280d71154488842f0e4e) (ReplayFast.packedGroup 6 0x4a1402c8075003e015403784d71d590166002801f075a0154134879b000a007c02a80531a2501363138413009a13ec0198059000a007c1d68055007a388202cc005003e0eb402a82690a4e2c1c20890d7178a1482026c005003e0eb402a8b3315b900fe831851100071cc401684210c5a24343ad846322ba000c4f184a8806f003405880a7031e182430085a504c10056002803707a2005402c802f0012189401f804d2026156480a9043197a004c83d807b011d013601b80590012005401f82bf00ee0134058873109de02142c1909d00e201bc19f884119dd021601b804d000a005404680b100e2380a026c03f002a1894002803700b2002404683d1009a407c6638559027d01360378005006e01640048015007e0afc3128077010a02340ba8d6f187e01348218d70807f003400a8625000a00dc02c802f011a021403b83d11f8e3f047de8fc30ab23f1412880711d9a00fc6ee4059806e01640028015011a0f4402e8085013a377401b8085013a0164242819a813b00dc02c9263000a005404683d1013a121480a805d00e2380204ec037013a005403b8005011a0afc8218819102e426c05a807f016232f4663926d016631c205ac005002a0274821803700b202d462a8a5b090a354205ac62907a21884002873108621b4432981f9185d027604e8005006e01649318e83002a02347428077090a39ec0e3816b1c5202cc0388d92816702c4057c0bb00a502760028015006e01649318e83011a3a1403b88191022205c81e889b21362b5471484851cf644fc03884ef1b261cc45d8805280b300340428005002a023401b81b5000a007c02c809d014301c4028409d802a18940028015011a00dc099901280b300dc00a807f0c4a404c03780ab01ee35ba00ac08500ee001401b801f00aa061479e8f21005638f4487841d067e3d1c2c1801524c601643c78f42802b001400f81851e7a01dc0428f21083a3d1c2c1802b00aa243c19f8f4505d61f9c84380151d550216002801f010a0154379802a810b00dc1e886251462027431490c11532105407b8084813b00dc312805701a205e4042d01300de35ba03bc00d006e00140ed818700ee07ec65f801307a201ec6fd80af253216d203bc00d00ee40640028e7d03b6061c0428c2f1f7d0216006800503b6061c31280d1202d01de01b83d10ab2003400281db2512061a01bc077006e001400f8627010a015203bc077006d023e6b5806d1bf101de002801f00ee189c0b3407780ee001400f808e80ef001400f8627030900de00281db006e01dc7f2807f01f64b7204bcc29010d01de002801f1e5e023473686251fd601c40378deb1aba020465790431fda2e1403b4087892a1cb45d940379f5e001400f8f2f01a24a5200ec0050033003400c801f00fe00746528f2501624ae200ec00d006e0074518801f010e32cc64383d10116334c314862515323352045c00d07a2336465f8cd708ea07341ac8c74810f003404080b10e9100de006801f0c4e00dc033c90f04d2240c4dd84a117c10076006801f19923d2405884b48033007c03f80870116006400e80671e62034477a406787a202c465e8ab71566025c66580831462334400f8c85114205f43128c7300ce333204bc01f190a18a43128a991999007665180b11f6100660458087003e025c00c801d013a02c478f808d1f75027600f8c7f011a32b200ec5250e66160c027925308da00740588ca709ba18a448782690d26218419f8836803b327c7da801d0c5209a49268692803328c400f801906ae034448783ad046202c41ae40198a4a160c929801909ba217c81e801f06ae16b4487824d075a10ec37880b1052631da04bc08b003e025c05885071e5e0aac2c1862500323faa04bc07f013a007c6508c83198e160c31280191985022e03f8087003e022c04b8501121e09a41ab909f0c4e3cb404fc873009d025e00f8096813b007c518808d029d025e04b8627029d025e1ab890f0c4e00aa045c01f0116023e3138f3c8117007c3138f230de60eb2043c07f010e0204058808b05523fda045c08b003e189c65a408b803e100a043c01f00fe32ac6678a3119c2160c646862500323372041c52521ae426c3f283f9219613742ad84af0b9e16a43d1407f966600ba032c1b100c901a6016908d07da35ea031c75b169a1af2030c3ef1c15016e03883ee80a3021c02a40418c46189c7b1400d85ee0144038800d013a0084354804100d1014e1348052801b003402d8026801b01fc03180410162029c0418061001a4a14134808a80c302740308051011e01bc622408f800a410c0378d8480ff018c04e808f00c2001404f807f008202c47188c79245a410c783407f813a023c1eb8ee301ca009a031c005003e014404e8097011e0184046805b004e01040588ed51fc23f6c91681a3014e3f7c03f80630ee2093406d409d8c4a018204bc09700c2028431286271cda02840208e80812f023c03080a1012e18943138eed00823b6a04bc05100de01c404f809d00c202843128097016637ac0208020816702841eb808304ea35c400b8fec812f0184028806f00e2027c04e8097011e001405083d705d6410c2fa80b718690276030862700660144050806f25c2027204fc62700c1025e17b8096813b35740258cae812f028403080970082484a04bc0a120aa0182047d22d00c2))) (q (q (ReplayFast.packedGroup 6 0x345a015c62500120004002843f1f9a07ec1df84210c5a48ec767802d0006243486c851b0a221b442f28b27079d001e00d801d000a003c000800708ca127c0238e61087e07ec312923b1f9a3b3c0168421121a1eec01540478002296c31e402b8122118c24440078036003c00a802b000e010e00092510c79001e00280011bbe0e7476792e102ca001a015c015000a19ac00e808d001e000405180b1121e09a400c833f03f600f4021802b042e3982021c001000a12b476c402b8a4a18a4027857d008d00760008005003e0154011807f1e4e3c8c314909f093e243c1348f2d002a0cfc2c1804f0a4a0bea00dc00f0036001400f8055003a00ac02f801700990076002801f00aa0bac00e401b8092001400780010036004c23292af0029006e002804905d6006c0fd9043155e00243ff881521620cfc4878043017e005429284008087365403681651a0d006e024804300350126002807b05920052021c00505d602fc03880150a4a00ec92c90b100122df4625403b9022205c822909b2491006e00282eb0c4a00e46328ccd156e2acc617925903f2205c041801502e20efc210862d015a194c32e86d106c9003e007800d000200e4002801f1e663ffc7388fb3011a410c9558cb31852021c013400f80720004002801f001e01fc00d803b1e3e3ec40468fbb004e127c134809f002900ee00282eb0002009c00ed3030c52127c13488431146005429285ae803700140008039003e3ce40468027121e09a4095400f80720014296800f003a40342c1801b1fed0076002852d003e015400080390076005403d8465003a02fc34e403b800a14b400f8055007200ec02080431bee160c6f6404380720014628807115723b74025801c8083000401c80488077001401c8001005e0b246ed830525b1003e002852d001e00bc03d8015003642f4236819e8037003403d8015005e001401c80011f7237d4182806d06fd003e01c800f002a006c1928ff68037001400f80550072000429290bd09ba219c253801b1f621b14737401b800a000401c8477079a453c6ed400f800a007c02a800108ca003c00d801d800200e40028fb11cde410c658401b800a007c02a8039000202fc2d0400f800200e47dc80bf1fed0006002801d001e127c000801f00aa0ebc31483d300822a644a7400f805e000400e80050072007c00780411e61003e01c8001000a007c00e81ab007600a4068801b001e126200dc001000a007c00e805f0a06006a020c3d3025a3bd201dc41f0076001400f8055000200741e981188077000401c85030799000600e80410076003430786010c5a097c91f8043000200b4142854f1261010e316915d04be041459386df00ed00ee00e804100860eac02f80170c5a0edc006802900f628c401d8c29011d0136002807b003e0272021c3ab14b601ec021800100c5010e210807b00860134254878d0bda227a026c41f0809010e50785fd0bd217740614041803a026410640358c4a40940378d7e80674b8452d401d81a200d40068033000a007c00e8055002a28c401c929f2556189477a823117f6402429285a720060d5c3cf8c290b5a019411b826704e60292019c01d006600d4002801f00aa18940288041199a41ec2dc4041946204cc0354035803a00d2019c01d006600d6002801f014100ce01a8a310266001400f805100aa189401985ca806b001400f80550066015c31285cb00a1007600a801d006a0104006800500fe28c400f835723521e7c2d6890f052608b412683ad216618940fd87f90ffa1ffc833831d0f62072415b83eb05c6010c026928b206a0e1c81b404d83f61894200852709e9010e006902f205640943e2902c808300141e88015003e1aac86083ad03f61aac002835709fe23ac36482b7059e0b8c36c81e317ce1fe41169067039100d601a807f01a201d4020806f1de901060028039003e124a01ac07f001a00e401a85031ac100d600a8a310072010402686b1008602f43128d65048600d2026ca310072019c2818d691abe359c9298d62808300e4002801f075a2e14695401d853646a400e4039807201040428059000a28c400f86270102005402683ac8103001400f80550102127c04ec1af00460ac2047c00d0b5a0d5c06f82cb15c6032c3ec4085800a007c03f823880f70ebc0174059800a007c02c823880ef00140ed83eb138e1e7c55e85ac806b02f41dd83ff0069016614d8005003e189c3118c8b0d5604bc02180bd0031010601c8041000a007c3138055075a005409b8005003e00e43138323008301043138005003e01545998059190a427c0264059801a001400f8055250a243c1b98269083a01641598c8680b3001400f841d00aa243c19f849f002a0134647858312ee00f4636404d800a007c02a890f250a0dcc13482b280830f64002801f0c4e015463f9285121e0dcc573909f010d00e63138005009a005400f8055093e01041ec8038808301ec31380d1001a013400a8005003e015424f8077146201640198623018201047b08f5b0a06094401d8eb280f701340b0801480ef00140268015003e0abc11c40598c4e00340268015000a007c02c81bf049501660268015000a007c13b8054809b189c006804d000a007c02a83ad04d20d240068005003e01341f98183097901362098033000a007c0268b670c4e01541d68b3304d2) (ReplayFast.packedGroup 6 0x66003800b000a18940078039001200641048ff4803300e4004800f000a001c046800b0c4a402c0388583004242ec8438475067e243c8014017801e002c0028009000e023401c8acb0c4a3fd480584f700e2160c801802116fa25da007c00b000a000c00780150c561c8400b82e90a4e09aa00bc009000a001c0468001004e025c0068009000618ac35290890002009c3908005001e002c0038039002e31bc76e8e2700e207ec6d38bbd04d20b8c13c8313040d005e00480030002009c2ac8721000a003c005801f00320b8c17f801702e223f41c040198e4218ac00a86a50e261c3c28f85390f02133400c83c3051e03aa00cc7210aaa184413c401785fe0c2c2fb400f936a000a005c00300161a9404480090082002c001800f136a0052007c00d00720004004800f1d960014003808d1f763ec42c1810f249e26e2007c00f00270014003808d034600240008027012a243c13482b30079003e004804080170024000921f000d00260028007011a00040048625001e02a40378fcd026600ba004c00f000e18940048005000e023409980030dda001c00580150026001404681bd0012005c1e880191af23bdc059806d00c10066002808d037a01c401080b3034d005e00282e90a4e2f1486b844321362c1c09284b714ba103c0cc857909de118c06140098026002c00a8005000e007c01780090c4a005c62882e90a4e00ac028845700f9005e0068005005e007c00580070026189404681bd0006005c6bc8ef700da014401b81a309ce2c440614017837a00541e8806f00b6360c6c38d21016201cc23a81ea802700340028007011a003c0de8013005e00d2009c00d000e003c002808d037a18946bf813300de4092007c3d10ab2000a005c00f0016001400f8003247e0282007c07b0002001c00186ed247e4234055800f0c4a2baa007c005000e000403d846520d201ec832800680170014003800100f6002c24f8009000618dc846802908ca48fc0078625199a1f5c77b400f80024bba005c06f0006001c000800b00be005c312923f1aad002e02f8017093e002484680a300de189491f80931a41001e0018005003e0154003802300fe002c00a849f00be06bc00b82b080170034002801f00aa01fc0588001075a07040599263001639047928c871e923abc7aa85d100de13bc5d88d3080170004002801f001e002c7968e491d6e23ec7b1400f800a007c02a807f00023c8c71f8ead11f63d32005c005003e01541d6890f067e00042c1800b1c7231fc7538f2909fa1514365817a8017001400f8055075a243c19f800112ee388475985d70f1d001e0068005003e0154001800100723ccc78f8537035601fc84f9285121e09a400a8f311e760cfc1a383510b0625dc75485f106c60a442368ac705bd000e0078003000e002c00080b100fe3f3c0b2806f1ab1002e0068001000e000c002801f1e56023400783d11bce01c47e7802f2182121435c4007800e000c007800503b6002c00a80130036007400c80dd008a00c200cc2b9005a189400c402d800a2b2c6288e0a80333be400c8f06803b003400d800500260234001800f07a20004016803321821ae415c862507a2121400e8060805b00bc9708a5b0572382c00ec06d1af5006e00680050026023400580150006001c00783d100fe02c400d835900120014058807f003a00ac03780bb1a4500ae17485270076496200ec2fd199e488c22b8ef8803702c400283d1121e189419f80b3003a114c00d8302803b0014046805d1e0d006e174852700760a92009c00b002a001c001800f000a007c02a80231eba01fc058909f121e3d3c7b2833f0b0625dc0578eb48017000c002801f00160154011849f1eb9002e000807b08ca000c002800f017e3a3466781fb0c4a2ef4816922300d20594005806d1c15002e000807b08ca014c01f4007801a000c0078001000a007c7eb8f57000e01ec05f9026800f003474a8005003e3d5c04681db07a2001c66b81fb177a098c0b28d8100da384c03f83c4800f00340588e1300e221bc8134003801e001c005800d00060004002801f1e4a18947ea80131f920066242802e802700340009312800700340008005003e3c940468fd900fe02c465281fb0c4a3f5400983f3093e3f4c3b8925b11821274245851f1226305c001818c802700340008005003e3c940588ca503f601fc0468e6307a200540ff83591da1002e0068007000a003c1e88019011a002c00480130c4a01747494013801a0024002808d07a200046cb90c10d7212140388e868017001400c808d05d6001c00782bf208618941508811102e411484d801b003a0034009800505d60004437846525c2005400585f50ea216ec702401d801a001462c85f500da310200dc00d07a2001400f807f0162332466a8615011601746694019801a00141758007001e007c02a853d1c82080c48780b1002a0cfc64382a51022443c289803d1d5d001e007800700f64adc00a4007801a001400d801d011a003c1e88001000e00240158015005a010c058801903f648ec1ac8ed324a63b62016c00d002a1494004800507a200047e88fcb0b4e49446ef80b100320f1423c402b800e006c00e800f0c5a00ac312800108ca011c02f8105002e050424e8049005a01bc4898d56809300040378c3a805b00140158009000207ec037923b0006)) (q (ReplayFast.packedGroup 3 0x1e006800b001200e40018ff10026026a001c00b0012001c00180390c4a00341b4400b802e005403d80070c4a0024005800f007200447fa400b8006005c00a8637001e002c0028007000200e4004801f020e119400c8cb703f639d423f8d7515f900663128006802f001c312801905c6005c002800f000e023401c80090006402c771801b004219a428f853900f23fd42c190bb08da11d45cf83628037003c01c800900e23fd41e085b28033005c0078009000e00e43128ee30032147c00d8ff50022002c00181a3004a19a417f830b000a05c404a82df0db21e2200dc00f00720024003862507823594036807f03ad) (ReplayFast.packedGroup 0 0x1a00140008039001600240018ff11f66001c76f82e91061)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44980 : (runProg 6 (evenMask 217) (s44980,get4 s44980 0) p44980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h74 h77 h85 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s44980 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7753,(R u65 Z19 65)⟩,⟨(R Z1014 u52 52),Z5592,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1800,Z6576,Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z7143,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z262,Z3820,Z262,Z262⟩,⟨(R u32 Z1218 32),Z5861,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2001,Z6796,Z2001,Z2001⟩,⟨Z2822,(R Z7262 u74 74),Z2822,Z2822⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4778,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1400,Z6106,Z1400,Z1400⟩,⟨Z2156,(R Z6906 u74 74),Z2156,Z2156⟩,⟨Z3028,Z7381,Z3028,Z3028⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5128,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1560 96),Z6288,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2307,Z7020,Z2307,Z2307⟩,⟨Z3255,Z7595,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7796,(R u65 Z117 65)⟩,⟨Z1036,Z5684,Z1036,Z1036⟩,⟨(R u116 Z1847 116),Z6642,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R Z7174 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z299,Z3856,Z299,Z299⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5976,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2023,Z6830,Z2023,Z2023⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7291 u74 74),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4848,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z6154,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2197,Z6929,Z2197,Z2197⟩,⟨(R u116 Z3080 116),Z7513,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z749,Z5229,Z749,Z749⟩,⟨(R u96 Z1604 96),Z6388,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u77 Z2340 77),Z7054,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3322,Z7617,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3649,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5726,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R Z1919 u69 69),Z6724,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 Z2661 116),(R Z7208 u74 74),(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z335,Z3873,Z335,Z335⟩,⟨Z1316,Z6020,Z1316,Z1316⟩,⟨(R u112 Z2061 112),Z6852,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7325,Z2959,Z2959⟩⟩,⟨⟨Z560,Z4924,Z560,Z560⟩,⟨Z1479,(R Z6192 u74 74),Z1479,Z1479⟩,⟨Z2230,Z6963,Z2230,Z2230⟩,⟨(R (R Z3130 u53 53) u57 57),Z7535,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5333,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z6424,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z7091,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7701,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z188,Z3701,Z188,Z188⟩,⟨(R u85 Z1186 85),Z5826,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1966 118),(R Z6753 u74 74),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7240 u74 74),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z374,Z4632,Z374,Z374⟩,⟨(R Z1359 u74 74),Z6064,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2113,Z6883,Z2113,Z2113⟩,⟨Z2991,Z7358,Z2991,Z2991⟩⟩,⟨⟨(R Z612 u74 74),Z5014,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1521 32),Z6242,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6994,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u54 54),Z7564,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5520,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6518,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2430 112),Z7121,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3437,Z7731,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,Z7766,(R u65 Z27 65)⟩,⟨Z1018,Z5627,Z1018,Z1018⟩,⟨Z1814,Z6594,Z1814,Z1814⟩,⟨(R u112 Z2478 112),Z7149,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5870,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z6802,Z2009,Z2009⟩,⟨Z2833,(R Z7268 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z472,Z4798,Z472,Z472⟩,⟨Z1404,Z6118,Z1404,Z1404⟩,⟨Z2167,(R Z6910 u74 74),Z2167,Z2167⟩,⟨Z3041,Z7396,Z3041,Z3041⟩⟩,⟨⟨Z688,Z5150,Z688,Z688⟩,⟨(R u32 Z1575 32),Z6352,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,Z7036,Z2326,Z2326⟩,⟨Z3261,Z7601,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3616,Z7802,(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5694,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,Z6692,Z1853,Z1853⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7179 u74 74),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R u5 Z304 5),Z3860,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1284,Z5988,Z1284,Z1284⟩,⟨Z2027,Z6836,Z2027,Z2027⟩,⟨(R u113 Z2927 113),Z7310,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4862,Z541,Z541⟩,⟨(R u96 Z1440 96),Z6162,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,Z6948,Z2205,Z2205⟩,⟨(R u116 Z3087 116),Z7519,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u77 Z764 77),Z5241,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1608 96),Z6396,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z7059,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3331,Z7630,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z176,Z3654,Z176,Z176⟩,⟨(R u118 Z1140 118),Z5738,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1924,Z6730,Z1924,Z1924⟩,⟨(R u116 Z2673 116),(R Z7214 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,⟨Z1333,(R Z6034 u74 74),Z1333,Z1333⟩,⟨(R u112 Z2070 112),Z6856,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2963 50),Z7331,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z564,Z4940,Z564,Z564⟩,⟨(R u85 Z1501 85),(R Z6198 u74 74),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2235,Z6969,Z2235,Z2235⟩,⟨Z3141,Z7539,Z3141,Z3141⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5353,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1655 96),Z6440,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z7096,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7705,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z192,Z3708,Z192,Z192⟩,⟨(R u85 Z1190 85),Z5831,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u118 Z1970 118),(R Z6760 u74 74),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7246 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z379,Z4664,Z379,Z379⟩,⟨Z1374,Z6070,Z1374,Z1374⟩,⟨Z2133,Z6888,Z2133,Z2133⟩,⟨(R Z2997 u114 114),Z7362,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z617 u74 74),Z5056,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1532 32),Z6254,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z7000,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u118 Z3201 118),Z7579,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z968,Z5531,Z968,Z968⟩,⟨Z1756,Z6526,Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z7127,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z7737,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3555,Z7772,(R u65 Z64 65)⟩,⟨Z1023,Z5651,Z1023,Z1023⟩,⟨Z1820,Z6602,Z1820,Z1820⟩,⟨(R u112 Z2482 112),Z7155,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z291,Z3828,Z291,Z291⟩,⟨(R u96 Z1241 96),Z5954,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,Z6807,Z2015,Z2015⟩,⟨(R Z2837 u117 117),(R Z7274 u74 74),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4825,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1408,Z6128,Z1408,Z1408⟩,⟨Z2179,(R Z6916 u74 74),Z2179,Z2179⟩,⟨Z3048,Z7492,Z3048,Z3048⟩⟩,⟨⟨Z697,Z5192,Z697,Z697⟩,⟨(R u32 Z1580 32),Z6364,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2331 77),(R Z7043 u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7605,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z7817,Z139⟩,⟨(R (R Z1120 u21 21) u54 54),Z5699,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u116 Z1860 116),Z6708,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2612 113),(R Z7185 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u5 Z314 5),Z3864,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R Z1304 u81 81),Z5996,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2038 48),Z6840,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),Z7316,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z547,Z4889,Z547,Z547⟩,⟨(R u96 Z1450 96),(R Z6170 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,Z6952,Z2217,Z2217⟩,⟨Z3101,Z7523,Z3101,Z3101⟩⟩,⟨⟨Z775,Z5286,Z775,Z775⟩,⟨(R u96 Z1643 96),Z6408,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z7066,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3339,Z7689,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z180,Z3663,Z180,Z180⟩,⟨Z1166,Z5752,Z1166,Z1166⟩,⟨Z1954,Z6737,Z1954,Z1954⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7219 u74 74),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4452,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1342,Z6046,Z1342,Z1342⟩,⟨(R u112 Z2076 112),Z6862,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2975,Z7346,Z2975,Z2975⟩⟩,⟨⟨Z569,Z4979,Z569,Z569⟩,⟨(R u85 (R u77 Z1506 77) 85),(R Z6208 u74 74),(R u85 (R u77 Z1506 77) 85),(R u85 (R u77 Z1506 77) 85)⟩,⟨Z2239,Z6984,Z2239,Z2239⟩,⟨(R Z3153 u117 117),Z7545,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z926,Z5392,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6494,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z7100,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3422,Z7711,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3742,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1199,Z5842,Z1199,Z1199⟩,⟨Z1983,Z6770,Z1983,Z1983⟩,⟨Z2797,(R Z7250 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z392,Z4720,Z392,Z392⟩,⟨Z1380,Z6086,Z1380,Z1380⟩,⟨Z2138,Z6894,Z2138,Z2138⟩,⟨Z3006,Z7369,Z3006,Z3006⟩⟩,⟨⟨(R u77 Z651 77),Z5072,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1546 96),Z6264,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z7007,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,Z7585,Z3222,Z3222⟩⟩,⟨⟨(R Z984 u81 81),Z5564,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1763 u114 114),Z6534,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2457 48),Z7133,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3467,Z7741,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3561,Z7780,(R u65 Z71 65)⟩,⟨(R u116 Z1030 116),Z5671,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1843 u52 52),Z6624,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2487 112),Z7168,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3832,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1250,(R Z5964 u74 74),Z1250,Z1250⟩,⟨Z2019,Z6811,Z2019,Z2019⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7287 u74 74),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z519,Z4839,Z519,Z519⟩,⟨Z1412,Z6136,Z1412,Z1412⟩,⟨(R Z2186 u74 74),Z6922,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3052,Z7498,Z3052,Z3052⟩⟩,⟨⟨Z724,Z5201,Z724,Z724⟩,⟨(R u96 Z1600 96),Z6370,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u77 Z2336 77),(R Z7049 u74 74),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7611,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3642,Z160,Z160⟩,⟨(R u85 Z1126 85),Z5704,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1871,Z6718,Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z7204 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z331,Z3869,Z331,Z331⟩,⟨Z1309,Z6002,Z1309,Z1309⟩,⟨(R u48 Z2047 48),Z6846,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2942,Z7321,Z2942,Z2942⟩⟩,⟨⟨Z554,Z4903,Z554,Z554⟩,⟨(R u96 Z1457 96),(R Z6180 u74 74),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2225,Z6958,Z2225,Z2225⟩,⟨Z3115,Z7529,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5302,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z6416,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),Z7085,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,Z7695,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z184,Z3675,Z184,Z184⟩,⟨(R u85 Z1177 85),Z5816,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1958 118),Z6741,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2774 118),(R Z7225 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z354,Z4492,Z354,Z354⟩,⟨Z1355,Z6058,Z1355,Z1355⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6868,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z7352,Z2982,Z2982⟩⟩,⟨⟨Z599,Z4992,Z599,Z599⟩,⟨(R u85 Z1510 85),(R Z6226 u74 74),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2248 48),Z6990,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,Z7551,Z3158,Z3158⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5483,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1712,Z6502,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z7106,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3430,Z7717,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3760,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u32 Z1209 32),Z5855,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1993,Z6776,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7256 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z4758,Z405,Z405⟩,⟨Z1390,Z6096,Z1390,Z1390⟩,⟨Z2144,Z6900,Z2144,Z2144⟩,⟨(R (R Z3021 u51 51) u57 57),Z7375,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z660 77),Z5114,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1556 96),Z6280,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,Z7013,Z2295,Z2295⟩,⟨Z3235,Z7589,Z3235,Z3235⟩⟩,⟨⟨Z989,Z5580,Z989,Z989⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6560,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z7137,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,Z7747,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3506,Z7763,(R u65 Z21 65)⟩,⟨(R Z1015 u52 52),Z5597,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1809,Z6588,Z1809,Z1809⟩,⟨(R u112 Z2475 112),Z7144,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z284,Z3821,Z284,Z284⟩,⟨(R u32 Z1219 32),Z5862,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z6797,Z2004,Z2004⟩,⟨Z2823,(R Z7263 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4783,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1401,Z6108,Z1401,Z1401⟩,⟨Z2162,(R Z6907 u74 74),Z2162,Z2162⟩,⟨Z3035,Z7382,Z3035,Z3035⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z5132,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1561 96),Z6290,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,Z7031,Z2312,Z2312⟩,⟨Z3258,Z7596,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z7799,(R u65 Z118 65)⟩,⟨(R u85 Z1070 85),Z5685,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1848,Z6646,Z1848,Z1848⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7175 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z300,Z3857,Z300,Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5978,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2024,Z6831,Z2024,Z2024⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7292 u74 74),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4849,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z6156,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2200,Z6930,Z2200,Z2200⟩,⟨Z3081,Z7514,Z3081,Z3081⟩⟩,⟨⟨(R u77 Z761 77),Z5234,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u96 Z1605 96),Z6390,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u77 Z2341 77),Z7055,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3324,Z7627,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z173,Z3651,Z173,Z173⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5727,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6727,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u116 Z2662 116),(R Z7211 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z336,Z3874,Z336,Z336⟩,⟨Z1317,Z6024,Z1317,Z1317⟩,⟨(R u112 Z2064 112),Z6853,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2960 50),Z7328,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z561,Z4927,Z561,Z561⟩,⟨(R (R Z1490 u13 13) u21 21),(R Z6194 u74 74),(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨Z2231,Z6964,Z2231,Z2231⟩,⟨(R (R Z3131 u53 53) u57 57),Z7536,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z883,Z5339,Z883,Z883⟩,⟨(R u96 Z1652 96),Z6434,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z7092,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7702,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z189,Z3703,Z189,Z189⟩,⟨(R u85 Z1187 85),Z5827,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u118 Z1967 118),(R Z6754 u74 74),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7241 u74 74),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z375,Z4644,Z375,Z375⟩,⟨Z1360,Z6066,Z1360,Z1360⟩,⟨Z2119,(R Z6884 u74 74),Z2119,Z2119⟩,⟨(R Z2993 u114 114),Z7359,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z613 u74 74),Z5015,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1522 32),Z6244,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6997,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u54 54),Z7565,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5524,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z6520,Z1749,Z1749⟩,⟨(R u112 Z2431 112),Z7124,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3439,Z7732,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3528,Z7767,(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),Z5634,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1815,Z6596,Z1815,Z1815⟩,⟨(R u112 Z2479 112),Z7150,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z288,Z3825,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5871,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6803,Z2010,Z2010⟩,⟨(R Z2834 u117 117),(R Z7269 u74 74),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z475,Z4806,Z475,Z475⟩,⟨Z1405,Z6120,Z1405,Z1405⟩,⟨Z2168,(R Z6913 u74 74),Z2168,Z2168⟩,⟨Z3044,Z7397,Z3044,Z3044⟩⟩,⟨⟨Z689,Z5177,Z689,Z689⟩,⟨(R u32 Z1576 32),Z6358,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,(R Z7039 u74 74),Z2327,Z2327⟩,⟨Z3262,Z7602,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3617,Z7812,(R u65 Z128 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5695,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 Z1854 116),Z6696,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7180 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,⟨Z1290,Z5990,Z1290,Z1290⟩,⟨Z2028,Z6837,Z2028,Z2028⟩,⟨(R u113 Z2928 113),Z7311,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4878,Z542,Z542⟩,⟨(R u96 Z1444 96),Z6164,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,Z6949,Z2206,Z2206⟩,⟨(R u116 Z3092 116),Z7520,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u77 Z765 77),Z5246,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1629 32),Z6398,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),Z7060,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3333,Z7631,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z177,Z3656,Z177,Z177⟩,⟨(R u118 Z1141 118),Z5741,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1950 u54 54),(R Z6731 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u116 Z2674 116),(R Z7216 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z346,Z3885,Z346,Z346⟩,⟨Z1335,(R Z6036 u74 74),Z1335,Z1335⟩,⟨(R u112 Z2071 112),Z6859,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2964 50),Z7343,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z565,Z4942,Z565,Z565⟩,⟨(R u77 Z1502 77),(R Z6200 u74 74),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2236,Z6970,Z2236,Z2236⟩,⟨Z3143,Z7542,Z3143,Z3143⟩⟩,⟨⟨Z920,Z5357,Z920,Z920⟩,⟨(R u96 Z1656 96),Z6442,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),Z7097,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,Z7708,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z193,Z3733,Z193,Z193⟩,⟨Z1191,Z5834,Z1191,Z1191⟩,⟨Z1972,(R Z6762 u74 74),Z1972,Z1972⟩,⟨Z2787,(R Z7247 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨Z1375,Z6071,Z1375,Z1375⟩,⟨Z2134,Z6890,Z2134,Z2134⟩,⟨(R Z2998 u114 114),Z7363,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u77 Z645 77),Z5061,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u32 Z1533 32),Z6258,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z7001,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u118 Z3202 118),Z7580,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z971,Z5560,Z971,Z971⟩,⟨(R Z1759 u114 114),Z6528,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2435 112),Z7128,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7738,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3557,Z7773,(R u65 Z65 65)⟩,⟨(R u116 Z1024 116),Z5652,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1822,Z6604,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z7156,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z292,Z3829,Z292,Z292⟩,⟨(R u96 Z1244 96),Z5956,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6808,Z2016,Z2016⟩,⟨(R Z2839 u117 117),(R Z7275 u74 74),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4828,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1409,Z6130,Z1409,Z1409⟩,⟨Z2183,Z6918,Z2183,Z2183⟩,⟨Z3049,Z7493,Z3049,Z3049⟩⟩,⟨⟨(R u77 Z705 77),Z5194,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1581 32),Z6366,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,(R Z7044 u74 74),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7608,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z7827,Z141⟩,⟨(R u85 Z1122 85),Z5700,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1863 116),Z6712,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2613 113),(R Z7186 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u5 Z315 5),Z3866,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R Z1305 u81 81),Z5997,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2039 48),Z6841,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),Z7317,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z548,Z4893,Z548,Z548⟩,⟨(R u96 Z1451 96),(R Z6172 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,Z6955,Z2219,Z2219⟩,⟨Z3105,Z7524,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5289,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z6410,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z7067,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,Z7690,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z181,Z3665,Z181,Z181⟩,⟨Z1167,Z5778,Z1167,Z1167⟩,⟨Z1955,Z6738,Z1955,Z1955⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7220 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4460,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1348,Z6048,Z1348,Z1348⟩,⟨Z2083,Z6865,Z2083,Z2083⟩,⟨Z2976,Z7349,Z2976,Z2976⟩⟩,⟨⟨Z588,Z4981,Z588,Z588⟩,⟨(R u85 Z1507 85),(R Z6220 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2240,Z6985,Z2240,Z2240⟩,⟨(R Z3155 u117 117),Z7548,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5414,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6495,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z7103,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,Z7714,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R (R u5 Z218 5) u13 13) u21 21),Z3756,(R (R (R u5 Z218 5) u13 13) u21 21),(R (R (R u5 Z218 5) u13 13) u21 21)⟩,⟨Z1201,Z5849,Z1201,Z1201⟩,⟨Z1988,Z6771,Z1988,Z1988⟩,⟨Z2807,(R Z7253 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z401,Z4732,Z401,Z401⟩,⟨Z1381,Z6090,Z1381,Z1381⟩,⟨Z2140,Z6897,Z2140,Z2140⟩,⟨Z3009,Z7370,Z3009,Z3009⟩⟩,⟨⟨(R u77 Z654 77),Z5075,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1547 96),Z6266,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z7008,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3223,Z7586,Z3223,Z3223⟩⟩,⟨⟨(R Z985 u81 81),Z5565,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1765,Z6538,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z7134,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3488,Z7744,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3564,Z7792,(R Z87 u74 74)⟩,⟨(R u116 Z1031 116),Z5681,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1844 u52 52),Z6626,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2512 113),Z7170,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3852,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1254,Z5966,Z1254,Z1254⟩,⟨Z2020,Z6815,Z2020,Z2020⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7288 u74 74),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z522,Z4840,Z522,Z522⟩,⟨(R u32 Z1414 32),Z6138,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2187 u74 74),Z6923,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3075,Z7499,Z3075,Z3075⟩⟩,⟨⟨Z742,Z5207,Z742,Z742⟩,⟨(R u96 Z1601 96),Z6371,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u77 Z2337 77),(R Z7050 u74 74),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7614,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,⟨(R u85 Z1127 85),Z5705,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u5 Z1886 5),Z6720,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u113 Z2617 113),(R Z7205 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z332,Z3870,Z332,Z332⟩,⟨Z1310,Z6004,Z1310,Z1310⟩,⟨(R u48 Z2048 48),Z6847,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,Z7322,Z2946,Z2946⟩⟩,⟨⟨Z556,Z4909,Z556,Z556⟩,⟨(R u96 Z1458 96),(R Z6182 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2226,Z6960,Z2226,Z2226⟩,⟨Z3121,Z7530,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5309,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z6418,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),Z7086,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,Z7696,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z185,Z3688,Z185,Z185⟩,⟨(R u85 Z1178 85),Z5823,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1959,Z6746,Z1959,Z1959⟩,⟨(R u118 Z2775 118),(R Z7226 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z356,Z4496,Z356,Z356⟩,⟨(R Z1356 u74 74),Z6061,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6878,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z7353,Z2984,Z2984⟩⟩,⟨⟨Z600,Z4993,Z600,Z600⟩,⟨(R u77 Z1511 77),(R Z6228 u74 74),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2253 48),Z6991,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3165,Z7561,Z3165,Z3165⟩⟩,⟨⟨Z936,Z5505,Z936,Z936⟩,⟨Z1723,Z6504,Z1723,Z1723⟩,⟨(R u48 Z2411 48),Z7118,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7727,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3761,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u32 Z1210 32),Z5856,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1994,Z6777,Z1994,Z1994⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7257 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4774,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1394,Z6098,Z1394,Z1394⟩,⟨Z2145,(R Z6901 u74 74),Z2145,Z2145⟩,⟨(R (R Z3023 u51 51) u57 57),Z7376,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z663 77),Z5117,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1557 96),Z6282,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2301,Z7014,Z2301,Z2301⟩,⟨Z3248,Z7590,Z3248,Z3248⟩⟩,⟨⟨Z992,Z5583,Z992,Z992⟩,⟨Z1796,Z6570,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z7138,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,Z7750,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7764,(R u65 Z23 65)⟩,⟨Z1016,Z5610,Z1016,Z1016⟩,⟨Z1812,Z6590,Z1812,Z1812⟩,⟨(R u112 Z2476 112),Z7145,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z285,Z3822,Z285,Z285⟩,⟨(R u32 Z1221 32),Z5865,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z6798,Z2006,Z2006⟩,⟨Z2831,(R Z7264 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4785,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z6114,Z1402,Z1402⟩,⟨Z2164,(R Z6908 u74 74),Z2164,Z2164⟩,⟨Z3037,Z7393,Z3037,Z3037⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z5137,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1572,Z6292,Z1572,Z1572⟩,⟨(R Z2318 u13 13),Z7034,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3259,Z7597,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3614,Z7800,(R u65 Z125 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5687,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u116 Z1850 116),Z6648,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7177 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R u5 Z302 5),Z3858,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5980,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2025,Z6832,Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7307,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4859,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z6158,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,Z6931,Z2203,Z2203⟩,⟨Z3082,Z7515,Z3082,Z3082⟩⟩,⟨⟨(R u77 Z762 77),Z5235,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨(R u96 Z1606 96),Z6392,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z7057,Z2342,Z2342⟩,⟨Z3326,Z7628,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z174,Z3652,Z174,Z174⟩,⟨(R u118 Z1134 118),Z5730,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6728,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 Z2664 116),(R Z7212 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨Z1327,Z6026,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z6854,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2961 50),Z7329,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z562,Z4931,Z562,Z562⟩,⟨(R u85 Z1497 85),(R Z6195 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2232,Z6967,Z2232,Z2232⟩,⟨Z3137,Z7537,Z3137,Z3137⟩⟩,⟨⟨(R u50 Z896 50),Z5342,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1653 96),Z6436,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z7093,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7703,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z190,Z3704,Z190,Z190⟩,⟨(R u85 Z1188 85),Z5828,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1968,(R Z6756 u74 74),Z1968,Z1968⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7244 u74 74),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z377,Z4648,Z377,Z377⟩,⟨Z1368,Z6068,Z1368,Z1368⟩,⟨Z2121,Z6885,Z2121,Z2121⟩,⟨(R Z2994 u114 114),Z7360,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z5030,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1523 32),Z6250,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6998,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3189 118),Z7566,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5526,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1751,Z6522,Z1751,Z1751⟩,⟨(R u112 Z2432 112),Z7125,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3452,Z7733,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3536,Z7768,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1021,Z5637,Z1021,Z1021⟩,⟨Z1817,Z6598,Z1817,Z1817⟩,⟨(R u112 Z2480 112),Z7151,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5872,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2013,Z6804,Z2013,Z2013⟩,⟨(R Z2835 u117 117),(R Z7270 u74 74),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z478,Z4812,Z478,Z478⟩,⟨Z1406,Z6125,Z1406,Z1406⟩,⟨Z2170,(R Z6914 u74 74),Z2170,Z2170⟩,⟨Z3046,Z7490,Z3046,Z3046⟩⟩,⟨⟨(R Z694 u13 13),Z5178,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1577 32),Z6359,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u77 Z2328 77),(R Z7040 u74 74),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3264,Z7603,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,Z7815,(R u65 Z129 65)⟩,⟨Z1095,Z5696,Z1095,Z1095⟩,⟨(R u116 Z1856 116),Z6700,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7181 u74 74),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨Z1293,Z5992,Z1293,Z1293⟩,⟨Z2029,Z6838,Z2029,Z2029⟩,⟨(R u113 Z2930 113),Z7312,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z543,Z4880,Z543,Z543⟩,⟨(R u96 Z1445 96),Z6166,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2208,Z6950,Z2208,Z2208⟩,⟨(R u116 Z3093 116),Z7521,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z767,Z5252,Z767,Z767⟩,⟨(R u32 Z1636 32),Z6400,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z7061,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3335,Z7632,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z178,Z3658,Z178,Z178⟩,⟨Z1148,Z5742,Z1148,Z1148⟩,⟨Z1951,Z6734,Z1951,Z1951⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7217 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R Z347 u69 69),Z4024,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1337,Z6038,Z1337,Z1337⟩,⟨(R u112 Z2073 112),Z6860,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2965,Z7344,Z2965,Z2965⟩⟩,⟨⟨Z567,Z4945,Z567,Z567⟩,⟨(R u85 Z1503 85),(R Z6202 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2237,Z6982,Z2237,Z2237⟩,⟨Z3150,Z7543,Z3150,Z3150⟩⟩,⟨⟨Z921,Z5362,Z921,Z921⟩,⟨(R u96 Z1657 96),Z6444,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),Z7098,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,Z7709,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3735,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1193,Z5836,Z1193,Z1193⟩,⟨Z1977,Z6765,Z1977,Z1977⟩,⟨Z2795,(R Z7248 u74 74),Z2795,Z2795⟩⟩,⟨⟨Z386,Z4696,Z386,Z386⟩,⟨Z1376,Z6074,Z1376,Z1376⟩,⟨Z2135,Z6891,Z2135,Z2135⟩,⟨Z2999,Z7367,Z2999,Z2999⟩⟩,⟨⟨(R u77 Z647 77),Z5063,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1534 32),Z6260,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z7002,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z7581,Z3207,Z3207⟩⟩,⟨⟨Z979,Z5561,Z979,Z979⟩,⟨(R Z1761 u114 114),Z6530,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2436 112),Z7129,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,Z7739,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3559,Z7774,(R u65 Z67 65)⟩,⟨(R u116 Z1025 116),Z5658,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1825,Z6616,Z1825,Z1825⟩,⟨(R u112 Z2484 112),Z7157,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5958,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2017,Z6809,Z2017,Z2017⟩,⟨Z2840,(R Z7276 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z512,Z4831,Z512,Z512⟩,⟨Z1410,Z6132,Z1410,Z1410⟩,⟨(R Z2184 u74 74),Z6919,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3050,Z7494,Z3050,Z3050⟩⟩,⟨⟨(R u77 Z706 77),Z5196,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1582 32),Z6368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2334 77),(R Z7045 u74 74),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7609,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z7830,Z158⟩,⟨(R u85 Z1124 85),Z5702,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1864 116),Z6713,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2614 113),(R Z7187 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u5 Z316 5),Z3867,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R Z1306 u81 81),Z5998,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2041 48),Z6844,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2937 113),Z7318,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z550,Z4900,Z550,Z550⟩,⟨(R u96 Z1452 96),(R Z6178 u74 74),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2223,Z6956,Z2223,Z2223⟩,⟨Z3108,Z7527,Z3108,Z3108⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5291,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z6412,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z7082,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,Z7693,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z182,Z3666,Z182,Z182⟩,⟨(R Z1172 u21 21),Z5785,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u118 Z1956 118),Z6739,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u116 Z2679 116),(R Z7223 u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z352 u69 69),Z4464,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1351,Z6050,Z1351,Z1351⟩,⟨Z2084,Z6866,Z2084,Z2084⟩,⟨Z2978,Z7350,Z2978,Z2978⟩⟩,⟨⟨Z590,Z4984,Z590,Z590⟩,⟨(R u77 Z1508 77),(R Z6222 u74 74),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2241,Z6988,Z2241,Z2241⟩,⟨(R Z3156 u117 117),Z7549,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5417,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),Z7104,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3427,Z7715,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u32 Z1203 32),Z5851,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,Z6772,Z1989,Z1989⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7254 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4741,Z403,Z403⟩,⟨Z1388,Z6092,Z1388,Z1388⟩,⟨Z2141,Z6898,Z2141,Z2141⟩,⟨Z3018,Z7373,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z656 77),Z5078,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u96 Z1548 96),Z6268,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z7009,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3224,Z7587,Z3224,Z3224⟩⟩,⟨⟨(R Z986 u81 81),Z5574,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6542,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z7135,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3489,Z7745,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3572,Z7794,(R u65 Z115 65)⟩,⟨(R u116 Z1034 116),Z5682,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1845,Z6628,Z1845,Z1845⟩,⟨(R u113 Z2513 113),Z7171,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3854,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1255,Z5968,Z1255,Z1255⟩,⟨Z2021,Z6817,Z2021,Z2021⟩,⟨(R u116 Z2872 116),(R Z7289 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z531,Z4842,Z531,Z531⟩,⟨(R u32 Z1419 32),Z6140,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2188 u74 74),Z6924,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3077 u52 52),Z7500,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R Z747 u13 13),Z5221,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1602 96),Z6374,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,(R Z7051 u74 74),Z2338,Z2338⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3645,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5706,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6721,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2659 116),(R Z7206 u74 74),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z333,Z3871,Z333,Z333⟩,⟨Z1313,Z6016,Z1313,Z1313⟩,⟨(R u48 Z2050 48),Z6848,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2957 50),Z7323,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z557,Z4911,Z557,Z557⟩,⟨Z1463,(R Z6184 u74 74),Z1463,Z1463⟩,⟨Z2228,Z6961,Z2228,Z2228⟩,⟨(R (R Z3126 u53 53) u57 57),Z7531,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5311,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z6420,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),Z7087,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3363,Z7697,Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z186,Z3697,Z186,Z186⟩,⟨Z1181,Z5824,Z1181,Z1181⟩,⟨(R u118 Z1960 118),(R Z6748 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),(R Z7238 u74 74),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z359,Z4512,Z359,Z359⟩,⟨(R Z1357 u74 74),Z6062,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6881,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z7354,Z2985,Z2985⟩⟩,⟨⟨Z601,Z4996,Z601,Z601⟩,⟨(R u85 (R u77 Z1512 77) 85),Z6238,(R u85 (R u77 Z1512 77) 85),(R u85 (R u77 Z1512 77) 85)⟩,⟨(R u48 Z2254 48),Z6992,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3177,Z7562,Z3177,Z3177⟩⟩,⟨⟨Z941,Z5508,Z941,Z941⟩,⟨(R u50 Z1724 50),Z6506,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2428 112),Z7119,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,Z7728,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3763,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1215 32),Z5857,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1995,Z6793,Z1995,Z1995⟩,⟨Z2820,(R Z7258 u74 74),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),Z4775,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R Z6102 u74 74),Z1395,Z1395⟩,⟨Z2146,(R Z6903 u74 74),Z2146,Z2146⟩,⟨(R (R Z3025 u51 51) u57 57),Z7379,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z5120,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1558 96),Z6284,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2303,Z7015,Z2303,Z2303⟩,⟨Z3252,Z7593,Z3252,Z3252⟩⟩,⟨⟨Z995,Z5585,Z995,Z995⟩,⟨Z1797,Z6572,Z1797,Z1797⟩,⟨(R u112 Z2472 112),Z7141,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3501,Z7751,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3514,Z7765,(R u65 Z25 65)⟩,⟨Z1017,Z5626,Z1017,Z1017⟩,⟨Z1813,Z6592,Z1813,Z1813⟩,⟨(R u112 Z2477 112),Z7148,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z286,Z3823,Z286,Z286⟩,⟨(R u96 Z1229 96),Z5868,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z6799,Z2007,Z2007⟩,⟨Z2832,(R Z7265 u74 74),Z2832,Z2832⟩⟩,⟨⟨Z471,Z4792,Z471,Z471⟩,⟨Z1403,Z6116,Z1403,Z1403⟩,⟨Z2165,(R Z6909 u74 74),Z2165,Z2165⟩,⟨Z3038,Z7395,Z3038,Z3038⟩⟩,⟨⟨Z671,Z5148,Z671,Z671⟩,⟨(R u32 Z1574 32),Z6350,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2319 u13 13),Z7035,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3260,Z7598,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3615,Z7801,(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5692,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 Z1852 116),Z6652,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7178 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨(R u5 Z303 5),Z3859,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1281,Z5986,Z1281,Z1281⟩,⟨Z2026,Z6835,Z2026,Z2026⟩,⟨(R u113 Z2924 113),Z7309,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z539,Z4861,Z539,Z539⟩,⟨(R u32 Z1432 32),Z6160,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,Z6946,Z2204,Z2204⟩,⟨(R u116 Z3086 116),Z7518,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u77 Z763 77),Z5237,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u96 Z1607 96),Z6395,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2348,Z7058,Z2348,Z2348⟩,⟨Z3328,Z7629,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z175,Z3653,Z175,Z175⟩,⟨(R u118 Z1137 118),Z5731,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6729,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 Z2672 116),(R Z7213 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z344,Z3878,Z344,Z344⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨(R u112 Z2067 112),Z6855,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,Z7330,Z2962,Z2962⟩⟩,⟨⟨Z563,Z4939,Z563,Z563⟩,⟨(R u85 (R u77 Z1500 77) 85),(R Z6196 u74 74),(R u85 (R u77 Z1500 77) 85),(R u85 (R u77 Z1500 77) 85)⟩,⟨Z2233,Z6968,Z2233,Z2233⟩,⟨Z3138,Z7538,Z3138,Z3138⟩⟩,⟨⟨(R u50 Z898 50),Z5345,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1654 96),Z6438,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z7094,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7704,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z191,Z3706,Z191,Z191⟩,⟨(R u85 Z1189 85),Z5830,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u118 Z1969 118),(R Z6757 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7245 u74 74),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z378,Z4660,Z378,Z378⟩,⟨Z1373,Z6069,Z1373,Z1373⟩,⟨Z2131,Z6887,Z2131,Z2131⟩,⟨(R Z2996 u114 114),Z7361,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z616,Z5053,Z616,Z616⟩,⟨(R u32 Z1531 32),Z6252,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6999,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3193 118),Z7578,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z967,Z5529,Z967,Z967⟩,⟨Z1753,Z6524,Z1753,Z1753⟩,⟨(R u112 Z2433 112),Z7126,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,Z7734,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3553,Z7769,(R u65 Z62 65)⟩,⟨(R u116 Z1022 116),Z5649,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1818,Z6600,Z1818,Z1818⟩,⟨(R u112 Z2481 112),Z7154,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z290,Z3827,Z290,Z290⟩,⟨(R u96 Z1238 96),Z5926,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6805,Z2014,Z2014⟩,⟨(R Z2836 u117 117),(R Z7271 u74 74),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4819,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1407,Z6126,Z1407,Z1407⟩,⟨Z2176,(R Z6915 u74 74),Z2176,Z2176⟩,⟨Z3047,Z7491,Z3047,Z3047⟩⟩,⟨⟨(R Z695 u13 13),Z5189,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1578 32),Z6362,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2330 77),(R Z7042 u74 74),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7604,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,Z7816,(R u65 Z130 65)⟩,⟨(R Z1116 u21 21),Z5697,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u116 Z1858 116),Z6704,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7184 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z310,Z3863,Z310,Z310⟩,⟨(R Z1301 u81 81),Z5994,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2035 48),Z6839,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z7313,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4882,Z545,Z545⟩,⟨(R u96 Z1446 96),Z6168,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z6951,Z2209,Z2209⟩,⟨Z3094,Z7522,Z3094,Z3094⟩⟩,⟨⟨Z768,Z5257,Z768,Z768⟩,⟨(R u32 Z1642 32),Z6406,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z7065,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3337,Z7688,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z179,Z3660,Z179,Z179⟩,⟨Z1155,Z5749,Z1155,Z1155⟩,⟨(R u118 Z1953 118),Z6735,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7218 u74 74),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4444,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1340,Z6040,Z1340,Z1340⟩,⟨(R u112 Z2074 112),Z6861,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2966 50),Z7345,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z568,Z4972,Z568,Z568⟩,⟨Z1505,(R Z6206 u74 74),Z1505,Z1505⟩,⟨Z2238,Z6983,Z2238,Z2238⟩,⟨(R Z3152 u117 117),Z7544,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z923,Z5375,Z923,Z923⟩,⟨(R u96 Z1658 96),Z6448,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),Z7099,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,Z7710,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3741,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1194,Z5837,Z1194,Z1194⟩,⟨Z1978,Z6769,Z1978,Z1978⟩,⟨Z2796,(R Z7249 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z391,Z4708,Z391,Z391⟩,⟨Z1377,Z6076,Z1377,Z1377⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,⟨Z3005,Z7368,Z3005,Z3005⟩⟩,⟨⟨(R u77 Z650 77),Z5067,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u32 Z1535 32),Z6262,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z7006,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,Z7584,Z3211,Z3211⟩⟩,⟨⟨(R Z983 u81 81),Z5563,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1762 u114 114),Z6532,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2437 112),Z7130,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,Z7740,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3560,Z7779,(R u65 Z68 65)⟩,⟨(R u116 Z1028 116),Z5661,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1827,Z6622,Z1827,Z1827⟩,⟨(R u112 Z2485 112),Z7167,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3831,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1247 96),Z5960,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2018,Z6810,Z2018,Z2018⟩,⟨(R Z2865 u52 52),(R Z7277 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z518,Z4837,Z518,Z518⟩,⟨Z1411,Z6134,Z1411,Z1411⟩,⟨(R Z2185 u74 74),Z6921,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3051,Z7497,Z3051,Z3051⟩⟩,⟨⟨(R Z723 u74 74),Z5198,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),Z6369,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2335,(R Z7046 u74 74),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7610,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3641,Z7831,Z159⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5703,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1866,Z6717,Z1866,Z1866⟩,⟨(R u113 Z2615 113),(R Z7202 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨Z1307,Z5999,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6845,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2939 113),Z7319,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z551,Z4902,Z551,Z551⟩,⟨(R u96 Z1456 96),(R Z6179 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,Z6957,Z2224,Z2224⟩,⟨Z3109,Z7528,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5297,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z6414,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2373,Z7084,Z2373,Z2373⟩,⟨Z3352,Z7694,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3668,Z183,Z183⟩,⟨(R u85 Z1175 85),Z5788,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1957,Z6740,Z1957,Z1957⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7224 u74 74),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z353,Z4468,Z353,Z353⟩,⟨(R Z1354 u74 74),Z6052,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6867,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2979,Z7351,Z2979,Z2979⟩⟩,⟨⟨Z591,Z4985,Z591,Z591⟩,⟨(R u85 (R u77 Z1509 77) 85),(R Z6224 u74 74),(R u85 (R u77 Z1509 77) 85),(R u85 (R u77 Z1509 77) 85)⟩,⟨(R u48 Z2243 48),Z6989,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3157 u117 117),Z7550,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5430,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6500,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z7105,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3428,Z7716,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3759,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1206 32),Z5852,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,Z6775,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7255 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z4745,Z404,Z404⟩,⟨Z1389,Z6094,Z1389,Z1389⟩,⟨Z2143,Z6899,Z2143,Z2143⟩,⟨(R (R Z3020 u51 51) u57 57),Z7374,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z657 77),Z5105,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u96 Z1549 96),Z6278,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z7012,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3228,Z7588,Z3228,Z3228⟩⟩,⟨⟨(R Z988 u81 81),Z5576,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6554,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),Z7136,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3495,Z7746,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3589,Z7795,(R u65 Z116 65)⟩,⟨(R u116 Z1035 116),Z5683,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1846,Z6640,Z1846,Z1846⟩,⟨(R u113 Z2518 113),Z7172,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3855,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5974,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2022,Z6829,Z2022,Z2022⟩,⟨(R u116 Z2873 116),(R Z7290 u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4843,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z6142,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z6925,Z2189,Z2189⟩,⟨(R Z3078 u52 52),Z7512,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z748 u13 13),Z5228,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1603 96),Z6386,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u77 Z2339 77),(R Z7052 u74 74),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3320,Z7616,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3647,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u85 Z1129 85),Z5707,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z6722,Z1899,Z1899⟩,⟨(R u116 Z2660 116),(R Z7207 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z334,Z3872,Z334,Z334⟩,⟨Z1315,Z6018,Z1315,Z1315⟩,⟨(R u112 Z2058 112),Z6849,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z7324,Z2958,Z2958⟩⟩,⟨⟨Z559,Z4915,Z559,Z559⟩,⟨Z1466,(R Z6190 u74 74),Z1466,Z1466⟩,⟨Z2229,Z6962,Z2229,Z2229⟩,⟨(R (R Z3127 u53 53) u57 57),Z7532,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5312,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z6422,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z7088,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,Z7698,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z187,Z3699,Z187,Z187⟩,⟨(R u85 Z1185 85),Z5825,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1962 118),(R Z6750 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),(R Z7239 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z366,Z4628,Z366,Z366⟩,⟨(R Z1358 u74 74),Z6063,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2110,Z6882,Z2110,Z2110⟩,⟨Z2988,Z7355,Z2988,Z2988⟩⟩,⟨⟨Z611,Z5001,Z611,Z611⟩,⟨(R u32 Z1520 32),Z6240,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6993,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,Z7563,Z3181,Z3181⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5511,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u50 Z1726 50),Z6508,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2429 112),Z7120,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,Z7730,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z261,Z3764,Z261,Z261⟩,⟨(R u32 Z1216 32),Z5859,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,Z6795,Z1996,Z1996⟩,⟨Z2821,(R Z7261 u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z447 65),Z4776,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R Z6104 u74 74),Z1396,Z1396⟩,⟨Z2155,(R Z6904 u74 74),Z2155,Z2155⟩,⟨Z3026,Z7380,Z3026,Z3026⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z5126,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1559 96),Z6286,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2306,Z7019,Z2306,Z2306⟩,⟨Z3253,Z7594,Z3253,Z3253⟩⟩,⟨⟨Z997,Z5586,Z997,Z997⟩,⟨Z1798,Z6574,Z1798,Z1798⟩,⟨(R u112 Z2473 112),Z7142,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3503,Z7752,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44980 ok44980)
