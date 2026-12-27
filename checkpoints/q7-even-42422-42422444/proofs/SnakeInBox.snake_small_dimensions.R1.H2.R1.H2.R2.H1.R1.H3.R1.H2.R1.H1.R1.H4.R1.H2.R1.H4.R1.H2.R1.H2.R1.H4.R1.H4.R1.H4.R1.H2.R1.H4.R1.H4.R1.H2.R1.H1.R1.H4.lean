import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s17874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157540564364312618) (lf 57349) (lf 57349)) (node (lf 169328817668149) (lf 16375906374) (lf 169328817668149) (lf 169328817668149)) (lf 106390194915959185433296928) (lf 6715317487938654404632)) (node (node (lf 42334217805837) (lf 90169081184264) (lf 42334217805837) (lf 42334217805837)) (node (lf 16980091067) (lf 945849388155682858) (lf 16980091067) (lf 16980091067)) (lf 139654890217658) (lf 7822203205952626606120)) (node (node (lf 84022336846697872777953286) (lf 765688909849247756) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 50033081278475) (lf 3211559) (lf 7896125297933001785398)) (node (node (lf 102816082665643) (lf 11006754838) (lf 102816082665643) (lf 102816082665643)) (lf 65426781003847) (lf 3539313) (lf 88520082243596))) (node (node (node (lf 1155205) (lf 141299190513714) (lf 1155205) (lf 1155205)) (node (lf 30239992635415) (lf 137455329378426) (lf 30239992635415) (lf 30239992635415)) (lf 1974441) (lf 7822131141761518780444)) (node (node (lf 87420906365063) (lf 7453286321284087955464) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292319) (lf 9224317890641246437426) (lf 12819292319) (lf 12819292319)) (lf 140754603163838) (lf 9371900844932887904296)) (node (node (lf 1279072875734892573) (lf 1098989369148653580) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 990906280989769868) (lf 3309875) (lf 9298239977124063477814)) (node (node (lf 12684992677) (lf 945849385739436054) (lf 12684992677) (lf 12684992677)) (lf 8120901657) (lf 3416479) (lf 11007172630))) (node (node (node (lf 1122313) (lf 141303620452434) (lf 1122313) (lf 1122313)) (node (lf 8120639529) (lf 115454224416806) (lf 8120639529) (lf 8120639529)) (lf 1648386740299874350) (lf 7527172387765978988572)) (node (node (lf 97316511015053) (lf 90169348898828) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548449) (lf 134153975480394) (lf 1548449) (lf 1548449)) (lf 3260675) (lf 9150404811357684154414)) (node (node (lf 270353) (lf 90169483509774) (lf 270353) (lf 270353)) (lf 1712209) (lf 3293511) (lf 9298239993616737894484)) (node (node (lf 96768768688270) (lf 16375463958) (lf 96768768688270) (lf 96768768688270)) (lf 138003407855819) (lf 7895909104260166680592) (lf 141304022384662))) (node (node (node (lf 7379454313395251101828) (lf 7453115184498247565320) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 138001394393259) (lf 16375529510) (lf 138001394393259) (lf 138001394393259)) (lf 1684415537923154006) (lf 7600842271570151194654)) (node (node (lf 98966516727940) (lf 134151425589260) (lf 98966516727940) (lf 98966516727940)) (lf 630789) (lf 3326221) (lf 9298113871936450363438)) (node (node (lf 26940786663433) (lf 7453286324582622838798) (lf 26940786663433) (lf 26940786663433)) (lf 120410953392339) (lf 3359063) (lf 88519813742600)) (node (node (lf 11879686289) (lf 909820594223661098) (lf 11879686289) (lf 11879686289)) (lf 8523604047) (lf 7527091316375616405520) (lf 111061479538726)))) (node (node (node (node (lf 155655) (lf 141303620124714) (lf 155655) (lf 155655)) (node (lf 134702322573477) (lf 111061681160266) (lf 134702322573477) (lf 134702322573477)) (lf 2105567) (lf 7526983234382605828120)) (node (node (lf 774704907479523460) (lf 801715503818391560) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228341791) (lf 1126034058670719018) (lf 4228341791) (lf 4228341791)) (lf 14020102025499227422780) (lf 7822239234749645635624)) (node (node (lf 1253401) (lf 801717704183922700) (lf 1253401) (lf 1253401)) (lf 1486237360290619402) (lf 3326247) (lf 9150512902146787754038)) (node (node (lf 1417261) (lf 93461307244566) (lf 1417261) (lf 1417261)) (lf 103367511432038939215052822) (lf 3309943) (lf 765700456868823054))) (node (node (node (lf 1006706695) (lf 115459526115398) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407757334) (lf 909820588183601190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 136355549610152) (lf 9371702679952213475356)) (node (node (lf 96217938911367) (lf 909801896486158344) (lf 96217938911367) (lf 96217938911367)) (node (lf 17114325151) (lf 1126034059207589938) (lf 17114325151) (lf 17114325151)) (lf 1056895) (lf 9298239969427482083368)) (node (node (lf 1810589) (lf 945832895481266188) (lf 1810589) (lf 1810589)) (lf 61028197556295) (lf 3424567) (lf 9371873833230728282170)) (node (node (lf 1433647) (lf 97861232902166) (lf 1433647) (lf 1433647)) (lf 14564368537) (lf 3383707) (lf 93469293232150))) (node (node (node (lf 40134926082057) (lf 17248977006) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 137447141326886) (lf 12416639129) (lf 12416639129)) (lf 1974481) (lf 7896134290838605381660)) (node (node (lf 7674638256168252850316) (lf 76970511745036) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2105529) (lf 134154512351314) (lf 2105529) (lf 2105529)) (lf 3326211) (lf 8855274920576303972398)) (node (node (lf 1319057) (lf 134151425605646) (lf 1319057) (lf 1319057)) (lf 5436416017) (lf 3162443) (lf 9372026971011221946454)) (node (node (lf 1450033) (lf 137447141720086) (lf 1450033) (lf 1450033)) (lf 9224371956933029675210) (lf 7379409277394614468624) (lf 97867542044722))) (node (node (node (lf 1006739467) (lf 90169080463368) (lf 1006739467) (lf 1006739467)) (node (lf 16845889723) (lf 7748434245155675324458) (lf 16845889723) (lf 16845889723)) (lf 13872528070710259286072) (lf 7896026205547059920926)) (node (node (lf 116560313417860) (lf 801717702841647116) (lf 116560313417860) (lf 116560313417860)) (lf 1468216364308684806) (lf 3522833) (lf 9298122879135705120814)) (node (node (lf 11879653541) (lf 1098989369282871310) (lf 11879653541) (lf 11879653541)) (lf 1744981) (lf 3514795) (lf 88520081457164)) (node (node (lf 32439284441139) (lf 93469495181354) (lf 32439284441139) (lf 32439284441139)) (lf 14967070927) (lf 7527172381168909221904) (lf 10805428262)))) (node (node (node (node (lf 1097860) (lf 1157562554597195818) (lf 1097860) (lf 1097860)) (node (lf 16443187381) (lf 115459727671378) (lf 16443187381) (lf 16443187381)) (lf 1810593) (lf 9371765728147973521432)) (node (node (lf 918828892453707908) (lf 134149545705480) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4228243487) (lf 134152364539954) (lf 4228243487) (lf 4228243487)) (lf 2089087) (lf 7896107275837910876200)) (node (node (lf 972878685320454280) (lf 801717707405148172) (lf 972878685320454280) (lf 972878685320454280)) (lf 14631420107) (lf 3195179) (lf 9298113876334496874550)) (node (node (lf 11611234469) (lf 115454224154646) (lf 11611234469) (lf 11611234469)) (lf 14497276114) (lf 3449251) (lf 909815644944941070))) (node (node (node (lf 1543626759) (lf 10805493830) (lf 1543626759) (lf 1543626759)) (node (lf 12349530290) (lf 93466407551014) (lf 12349530290) (lf 12349530290)) (lf 16913399980) (lf 7822203199355556839452)) (node (node (lf 927828394321764486) (lf 9224281838754483224584) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 96718788214909369626001440) (lf 134154512121926) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105599) (lf 7895990184446622285868)) (node (node (lf 86441664369572614550765582) (lf 134149814796300) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 61028197523471) (lf 3440961) (lf 8855401038958056620110)) (node (node (lf 25841409253391) (lf 134152364376086) (lf 25841409253391) (lf 25841409253391)) (lf 67626072694859) (lf 3506559) (lf 111061479538710))) (node (node (node (lf 92918464454791) (lf 141304023384186) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416524441) (lf 1126010965704917030) (lf 12416524441) (lf 12416524441)) (lf 138555110105268) (lf 8855401011470265925660)) (node (node (lf 5570224147) (lf 1125976880844029964) (lf 5570224147) (lf 5570224147)) (node (lf 9445588753034933305504) (lf 137455329034358) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 3482023) (lf 7600959373956556062766)) (node (node (lf 94569275629700) (lf 78070023503886) (lf 94569275629700) (lf 94569275629700)) (lf 14027432137) (lf 3293515) (lf 9372081032898448162936)) (node (node (lf 3288670225) (lf 111061680865318) (lf 3288670225) (lf 3288670225)) (lf 14832853197) (lf 6420241635954756255760) (lf 16375906465))) (node (node (node (lf 5033287691) (lf 134149545574408) (lf 5033287691) (lf 5033287691)) (node (lf 16845856939) (lf 909820588183830570) (lf 16845856939) (lf 16845856939)) (lf 1153058410180837560) (lf 9150512888952648220702)) (node (node (lf 30238650343447) (lf 76973196230668) (lf 30238650343447) (lf 30238650343447)) (lf 5436416071) (lf 3424537) (lf 9372026949020989390894)) (node (node (lf 12416524425) (lf 78073245319182) (lf 12416524425) (lf 12416524425)) (lf 14832804051) (lf 3309935) (lf 765700456734605324)) (node (node (lf 1378133375436873746) (lf 945853789289201714) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 17114587351) (lf 9150512881256066826256) (lf 10805493798)))) (node (node (node (node (lf 106501) (lf 945853789087875122) (lf 106501) (lf 106501)) (node (lf 9002857885867424759972) (lf 16375906414) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2105553) (lf 6346391615862070296604)) (node (node (lf 43433863553039) (lf 7453250292487068925960) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325103) (lf 9224281861844227407922) (lf 12819325103) (lf 12819325103)) (lf 115457138711704186634616894) (lf 9298086847040151207976)) (node (node (lf 14631026844) (lf 134149814403084) (lf 14631026844) (lf 14631026844)) (lf 14832738507) (lf 3326251) (lf 9150548930943806783542)) (node (node (lf 97318390243469) (lf 137447141064726) (lf 97318390243469) (lf 97318390243469)) (lf 5973401673) (lf 3219847) (lf 88520216461326))) (node (node (node (lf 4764917767) (lf 141300801060938) (lf 4764917767) (lf 4764917767)) (node (lf 3825655849) (lf 945853783786012710) (lf 3825655849) (lf 3825655849)) (lf 69826572574767) (lf 7822239228152575868956)) (node (node (lf 9346855575561) (lf 6272532573176966791180) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564833) (lf 16375529542) (lf 1564833) (lf 1564833)) (lf 3162371) (lf 6863008546213539004462)) (node (node (lf 999903581619609742) (lf 134149948227598) (lf 999903581619609742) (lf 999903581619609742)) (lf 122609439694991) (lf 3162439) (lf 9372062995410194464846)) (node (node (lf 97318524510351) (lf 115456103563286) (lf 97318524510351) (lf 97318524510351)) (lf 14967070931) (lf 5829873768000938803216) (lf 16375881750))) (node (node (node (lf 92918464454789) (lf 630578717172793352) (lf 92918464454789) (lf 92918464454789)) (node (lf 67623924949035) (lf 1126015363751493670) (lf 67623924949035) (lf 67623924949035)) (lf 69827109511255) (lf 7895963155152276619294)) (node (node (lf 14295670937) (lf 90169349292044) (lf 14295670937) (lf 14295670937)) (lf 5704851461) (lf 3178761) (lf 8043708253324154880046)) (node (node (lf 1324083581899038726) (lf 765690006676520974) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 1522266157846528083) (lf 3227987) (lf 141296371154952)) (node (node (lf 11879702697) (lf 11006820390) (lf 11879702697) (lf 11879702697)) (lf 1826911) (lf 7527055287578597376016) (lf 97867339808806))) (node (node (node (lf 42333143932939) (lf 801730902752641032) (lf 42333143932939) (lf 42333143932939)) (node (lf 8389107765) (lf 7748542331546732412970) (lf 8389107765) (lf 8389107765)) (lf 68727731871803) (lf 9298113863140357341214)) (node (node (lf 30238650327059) (lf 6567806579146423091212) (lf 30238650327059) (lf 30238650327059)) (lf 14564270217) (lf 3490077) (lf 9372062981116543303732)) (node (node (lf 1342104577880981547) (lf 97867541135382) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1098999269854716114) (lf 3441009) (lf 945844441829752844)) (node (node (lf 12483723443) (lf 1125997774384349234) (lf 12483723443) (lf 12483723443)) (lf 17114587295) (lf 9298239956233342550032) (lf 141298653249578))))) (node (node (node (node (node (lf 90117) (lf 93469293789226) (lf 90117) (lf 90117)) (node (lf 12416622771) (lf 11006820422) (lf 12416622771) (lf 12416622771)) (lf 1827037) (lf 7526974227183351070744)) (node (node (lf 81000834017446539126980612) (lf 90169081249800) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058221) (lf 9224317886243199926314) (lf 12685058221) (lf 12685058221)) (lf 138555311210682) (lf 9297942731852075089960)) (node (node (lf 84023517438318590189256710) (lf 1098971776962347020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1486237360290627659) (lf 3227943) (lf 7822347328837284118582)) (node (node (lf 11678351531) (lf 16375906326) (lf 11678351531) (lf 11678351531)) (lf 47834326425623) (lf 3211639) (lf 90170759168014))) (node (node (node (lf 11074117765) (lf 1157562555134066738) (lf 11074117765) (lf 11074117765)) (node (lf 65424633258023) (lf 137449960325238) (lf 65424633258023) (lf 65424633258023)) (lf 2040009) (lf 7895918118056491204636)) (node (node (lf 96216999387271) (lf 7748434226463977652232) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114325175) (lf 134152364867634) (lf 17114325175) (lf 17114325175)) (lf 1153061709118423230) (lf 8855401018067335692328)) (node (node (lf 10478164998020239958028) (lf 9224281840953506480140) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1695823) (lf 3326259) (lf 9372026953419035902006)) (node (node (lf 11611185293) (lf 134151827439638) (lf 11611185293) (lf 11611185293)) (lf 14564384981) (lf 3473789) (lf 11006910486))) (node (node (node (lf 22541666230281) (lf 115459526410322) (lf 22541666230281) (lf 22541666230281)) (node (lf 8120639513) (lf 7382548518) (lf 8120639513) (lf 8120639513)) (lf 1974385) (lf 7896107269240841109532)) (node (node (lf 114908697059469) (lf 76968364261388) (lf 114908697059469) (lf 114908697059469)) (node (lf 2105533) (lf 111058594152522) (lf 2105533) (lf 2105533)) (lf 3285391) (lf 9371765740242601426990)) (node (node (lf 1319071) (lf 909817294212382734) (lf 1319071) (lf 1319071)) (lf 5436465225) (lf 3342663) (lf 9372026969911710318676)) (node (node (lf 855780697969082510) (lf 7919747094) (lf 855780697969082510) (lf 855780697969082510)) (lf 14698569931) (lf 8855139796094808195088) (lf 11007172646))) (node (node (node (lf 7379454317793297612932) (lf 7748263089678137262088) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16845873339) (lf 137455329034278) (lf 16845873339) (lf 16845873339)) (lf 1684412239320891446) (lf 7379517371482252951582)) (node (node (lf 116558702772356) (lf 90169349685260) (lf 116558702772356) (lf 116558702772356)) (lf 696325) (lf 3244303) (lf 9371900848231422787630)) (node (node (lf 31338833174537) (lf 7748434229762512535566) (lf 31338833174537) (lf 31338833174537)) (lf 14363033811) (lf 3391835) (lf 141296371875848)) (node (node (lf 16174686381) (lf 945849391242690602) (lf 16174686381) (lf 16174686381)) (lf 6375989279) (lf 7896026197850478526480) (lf 141300800765990)))) (node (node (node (node (lf 155659) (lf 93469293854762) (lf 155659) (lf 155659)) (node (lf 16443154611) (lf 134153975922762) (lf 16443154611) (lf 16443154611)) (lf 1826977) (lf 7600842268271616311320)) (node (node (lf 918820095555379332) (lf 74771488620552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4228309039) (lf 909824986230341682) (lf 4228309039) (lf 4228309039)) (lf 1711438235534327868) (lf 7896026211044618059816)) (node (node (lf 10330573028833030774792) (lf 7453286323483111211020) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 120410416455883) (lf 3424553) (lf 9298086854736732602422)) (node (node (lf 97318390292621) (lf 97859890626582) (lf 97318390292621) (lf 97318390292621)) (lf 122060287959250) (lf 3342711) (lf 801729253887852558))) (node (node (node (lf 1543577607) (lf 10805428294) (lf 1543577607) (lf 1543577607)) (node (lf 104465954169010) (lf 945849385739436070) (lf 104465954169010) (lf 104465954169010)) (lf 16174915757) (lf 7379472334386467536924)) (node (node (lf 113810124955783) (lf 134149545967624) (lf 113810124955783) (lf 113810124955783)) (node (lf 516129) (lf 134153975185478) (lf 516129) (lf 516129)) (lf 1056893) (lf 9372026945722454507560)) (node (node (lf 14832345229) (lf 9224317869750525509644) (lf 14832345229) (lf 14832345229)) (lf 43435743043599) (lf 3506491) (lf 9298086864632337252424)) (node (node (lf 26941189349415) (lf 909824986230177814) (lf 26941189349415) (lf 26941189349415)) (lf 14564270233) (lf 3408255) (lf 141298653020182))) (node (node (node (lf 79791760605864921497911300) (lf 17247944814) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416622761) (lf 945866977925742630) (lf 12416622761) (lf 12416622761)) (lf 1974449) (lf 8855364982673246896156)) (node (node (lf 7674638256168252850312) (lf 909804095509020684) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1450145) (lf 134154512416850) (lf 1450145) (lf 1450145)) (lf 3350935) (lf 9150422825756193669166)) (node (node (lf 99517413531813) (lf 90169483902990) (lf 99517413531813) (lf 99517413531813)) (lf 7583965201) (lf 3195211) (lf 9372081014206750490710)) (node (node (lf 3288719401) (lf 93469494558758) (lf 3288719401) (lf 3288719401)) (lf 8389369941) (lf 7526983229984559317008) (lf 111061681578058))) (node (node (node (lf 2885787659) (lf 74769341005832) (lf 2885787659) (lf 2885787659)) (node (lf 12550824107) (lf 1098976177022189610) (lf 12550824107) (lf 12550824107)) (lf 13872528070710259286072) (lf 7600959365160463040542)) (node (node (lf 17044108140563) (lf 76970511876108) (lf 17044108140563) (lf 17044108140563)) (lf 1468220762355195910) (lf 3211543) (lf 9371909855430677545006)) (node (node (lf 101716168319113) (lf 909805197973864462) (lf 101716168319113) (lf 101716168319113)) (lf 5973385299) (lf 3211631) (lf 90170759151628)) (node (node (lf 1378133375436881971) (lf 1125993376337838122) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 17114587355) (lf 7600959357463881646096) (lf 17247879206)))) (node (node (node (node (lf 1089541) (lf 97867339972658) (lf 1089541) (lf 1089541)) (node (lf 12685058213) (lf 134154512793682) (lf 12685058213) (lf 12685058213)) (lf 1777873) (lf 7896107267041817853976)) (node (node (lf 1171471) (lf 1125974681820905480) (lf 1171471) (lf 1171471)) (node (lf 8523341871) (lf 7748542335944778924082) (lf 8523341871) (lf 8523341871)) (lf 69827243729007) (lf 9298059825442386935848)) (node (node (lf 14698373277) (lf 9224173754562449391628) (lf 14698373277) (lf 14698373277)) (lf 1679437) (lf 3244331) (lf 9371900852629469298742)) (node (node (lf 103915460059277) (lf 7382286358) (lf 103915460059277) (lf 103915460059277)) (lf 14899937495) (lf 3506553) (lf 88520216395790))) (node (node (node (lf 2617368583) (lf 17247944774) (lf 2617368583) (lf 2617368583)) (node (lf 12752191671) (lf 1125993373518610470) (lf 12752191671) (lf 12752191671)) (lf 16107798700) (lf 7895990175650529263644)) (node (node (lf 927837191354318991) (lf 1098993766926794760) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1564861) (lf 1126015363751493702) (lf 1564861) (lf 1564861)) (lf 2105597) (lf 7527172396562072010796)) (node (node (lf 12819095695) (lf 1126034056657453068) (lf 12819095695) (lf 12819095695)) (lf 100949364644900102929465358) (lf 3473729) (lf 9371909873022863589454)) (node (node (lf 61026049810471) (lf 115454224416790) (lf 61026049810471) (lf 61026049810471)) (lf 12765696389844770185290) (lf 3539327) (lf 115459526115350))) (node (node (node (lf 110510650499207) (lf 141304022384758) (lf 110510650499207) (lf 110510650499207)) (node (lf 16711622825) (lf 115456103563302) (lf 16711622825) (lf 16711622825)) (lf 136355885252788) (lf 9372026939125384740892)) (node (node (lf 5570453523) (lf 90169349029900) (lf 5570453523) (lf 5570453523)) (lf 630857) (lf 3514795) (lf 9298059828740921819182)) (node (node (lf 98967322140804) (lf 945833992576614414) (lf 98967322140804) (lf 98967322140804)) (lf 16174948557) (lf 3342667) (lf 17247879201)) (node (node (lf 7583703081) (lf 115459727441958) (lf 7583703081) (lf 7583703081)) (lf 14832853149) (lf 7379472327789397770256) (lf 17248977060))) (node (node (node (lf 5033517067) (lf 1125974681820774408) (lf 5033517067) (lf 5033517067)) (node (lf 9224227824150620029098) (lf 945849385739665450) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056315) (lf 9371873817837565493278)) (node (node (lf 47830836387863) (lf 134149814140940) (lf 47830836387863) (lf 47830836387863)) (lf 4899528713) (lf 3473689) (lf 9372062977818008420398)) (node (node (lf 828759099802157192) (lf 1126034056791670798) (lf 828759099802157192) (lf 828759099802157192)) (lf 16443416787) (lf 3342703) (lf 801729253753634828)) (node (node (lf 102816619602099) (lf 97867541626930) (lf 102816619602099) (lf 102816619602099)) (lf 14967038111) (lf 9298086833846011674640) (lf 17247944742)))) (node (node (node (node (lf 9463472261) (lf 141299190448178) (lf 9463472261) (lf 9463472261)) (node (lf 1499191) (lf 11006820462) (lf 1499191) (lf 1499191)) (lf 1712289) (lf 6715326497336932417564)) (node (node (lf 43433863667727) (lf 7748398197666958622728) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819325087) (lf 945853785665323058) (lf 12819325087) (lf 12819325087)) (lf 115457138711704186097745982) (lf 9371873823335123632168)) (node (node (lf 14631256220) (lf 76973733363724) (lf 14631256220) (lf 14631256220)) (lf 13758980237) (lf 3195187) (lf 9298122883533751631926)) (node (node (lf 11879686309) (lf 801734195516096534) (lf 11879686309) (lf 11879686309)) (lf 5973385289) (lf 3244411) (lf 141296774594574))) (node (node (node (lf 4765048839) (lf 141300801126474) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 97863917256742) (lf 8120639543) (lf 8120639543)) (lf 62129856700463) (lf 7896026204447548293148)) (node (node (lf 82209907429036952849072140) (lf 7453124193896525578252) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 2105535) (lf 137455329034310) (lf 2105535) (lf 2105535)) (lf 3195139) (lf 7600878309163263246382)) (node (node (lf 270367) (lf 90169483247630) (lf 270367) (lf 270367)) (lf 122059751022794) (lf 3211591) (lf 9372081009808703979598)) (node (node (lf 105015105904783) (lf 134154512121878) (lf 105015105904783) (lf 105015105904783)) (lf 138003676356811) (lf 6420169578360718196752) (lf 17248976918))) (node (node (node (lf 110511187435657) (lf 6272523563778688778248) (lf 110511187435657) (lf 110511187435657)) (node (lf 11585104751533025091626) (lf 16375463974) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 69827109511223) (lf 9297915704756752678942)) (node (node (lf 12147990661) (lf 909817294078165004) (lf 12147990661) (lf 12147990661)) (lf 598021) (lf 3326217) (lf 9150512897748741242926)) (node (node (lf 1324087979945549830) (lf 7453250295785603809294) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 1522263958689046546) (lf 3277139) (lf 88519813152776)) (node (node (lf 11879702673) (lf 137449960325158) (lf 11879702673) (lf 11879702673)) (lf 6376054863) (lf 7600842263873569800208) (lf 141299189956646))) (node (node (node (lf 24740957921293) (lf 90169080856584) (lf 24740957921293) (lf 24740957921293)) (node (lf 8389107741) (lf 1098989371161919530) (lf 8389107741) (lf 8389107741)) (lf 1702429936633724986) (lf 9298239963929923944478)) (node (node (lf 47832446984211) (lf 765688907164893196) (lf 47832446984211) (lf 47832446984211)) (lf 118761216090248) (lf 3359007) (lf 7896044233139708969014)) (node (node (lf 1342097980676988938) (lf 11006427158) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 1761367) (lf 3457393) (lf 1157540562351046668)) (node (node (lf 12483739827) (lf 111061680865350) (lf 12483739827) (lf 12483739827)) (lf 778273) (lf 9372026932528314974224) (lf 909820594022334506))))) (node (node (node (node (node (lf 155653) (lf 141298653577258) (lf 155653) (lf 155653)) (node (lf 12685058227) (lf 137449960325190) (lf 12685058227) (lf 12685058227)) (lf 1827033) (lf 7895909108658213191704)) (node (node (lf 81000834017453136196747268) (lf 1125990075923906568) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16980091061) (lf 134151827996714) (lf 16980091061) (lf 16980091061)) (lf 139654822838458) (lf 9371729708147047514152)) (node (node (lf 84023517546404981246148614) (lf 765688910386118668) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1486230763086635018) (lf 3260711) (lf 7896134305132256542774)) (node (node (lf 12483657899) (lf 11006820374) (lf 12483657899) (lf 12483657899)) (lf 65426781003799) (lf 3252619) (lf 88520215805966))) (node (node (node (lf 1351813) (lf 111061479538758) (lf 1351813) (lf 1351813)) (node (lf 65424633258007) (lf 801734195516096550) (lf 65424633258007) (lf 65424633258007)) (lf 2039977) (lf 9371657643955939688476)) (node (node (lf 113809185431687) (lf 1098976174740488200) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819226783) (lf 1125997771565678642) (lf 12819226783) (lf 12819226783)) (lf 140754602934462) (lf 9298122875837170237480)) (node (node (lf 10478164998020239958028) (lf 945832894944395276) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 44535523139655) (lf 3391797) (lf 9372062982216054931510)) (node (node (lf 12684992653) (lf 93466407550998) (lf 12684992653) (lf 12684992653)) (lf 14564384921) (lf 3506557) (lf 10804838422))) (node (node (node (lf 40133852274697) (lf 141301337997394) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639157) (lf 16375136294) (lf 12416639157) (lf 12416639157)) (lf 13577380161132323012656) (lf 9371846795140289593372)) (node (node (lf 97316510998665) (lf 765688905285681164) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515697) (lf 1126010965705211978) (lf 1515697) (lf 1515697)) (lf 3293443) (lf 7600896323561772761134)) (node (node (lf 1319069) (lf 945846091231412238) (lf 1319069) (lf 1319069)) (lf 7583965263) (lf 3490121) (lf 9372081013107238862932)) (node (node (lf 104465417232526) (lf 16375529494) (lf 104465417232526) (lf 104465417232526)) (lf 16846119123) (lf 6198817656675055681552) (lf 93469495533610))) (node (node (node (lf 7379454317793767399558) (lf 9224002615577585745928) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819325107) (lf 801734196858339370) (lf 12819325107) (lf 12819325107)) (lf 1684415537855774774) (lf 7527091324072197799966)) (node (node (lf 116560313417880) (lf 1125990076192342028) (lf 116560313417880) (lf 116560313417880)) (lf 1459212463857270788) (lf 3457297) (lf 8855401021365870575662)) (node (node (lf 10920724719606218145800) (lf 1098976175143141390) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14631469267) (lf 3318163) (lf 141296371941384)) (node (node (lf 16174686353) (lf 93469495115818) (lf 16174686353) (lf 16174686353)) (lf 8523603999) (lf 9297978747454954586128) (lf 115459526115366)))) (node (node (node (node (lf 1161938600137375748) (lf 141298653642794) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12416622757) (lf 111061681225802) (lf 12416622757) (lf 12416622757)) (lf 1810649) (lf 7379517368183718068248)) (node (node (lf 918828891648401540) (lf 909801896485896200) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228309023) (lf 945853783786176562) (lf 4228309023) (lf 4228309023)) (lf 16980599029) (lf 9297978760649094119464)) (node (node (lf 12416393353) (lf 7748434228663000907788) (lf 12416393353) (lf 12416393353)) (lf 13826097355) (lf 3457321) (lf 9371873831031705026614)) (node (node (lf 11879686315) (lf 4697931798) (lf 11879686315) (lf 11879686315)) (lf 122060287959250) (lf 3408249) (lf 1157522970298957838))) (node (node (node (lf 2617319431) (lf 17247879238) (lf 2617319431) (lf 2617319431)) (node (lf 104465954169010) (lf 93465870680102) (lf 104465954169010) (lf 104465954169010)) (lf 16980222125) (lf 7527055294175667142684)) (node (node (lf 113811198828687) (lf 7748542312855034740744) (lf 113811198828687) (lf 113811198828687)) (node (lf 466993) (lf 111058593857606) (lf 466993) (lf 466993)) (lf 1056889) (lf 9372080988917983051816)) (node (node (lf 1302559) (lf 134149814730764) (lf 1302559) (lf 1302559)) (lf 61028197556239) (lf 3350935) (lf 9298239987019668127816)) (node (node (lf 61026184060967) (lf 945853783786012694) (lf 61026184060967) (lf 61026184060967)) (lf 16711884953) (lf 3441023) (lf 141299189956630))) (node (node (node (lf 79791760605869319544422404) (lf 141304022384750) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416622745) (lf 134153975185446) (lf 12416622745) (lf 12416622745)) (lf 136905641074869) (lf 7896161312436369653788)) (node (node (lf 7674638256168252833928) (lf 134149814009868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105521) (lf 1126034061355073618) (lf 2105521) (lf 2105521)) (lf 3416479) (lf 9297996778346138517550)) (node (node (lf 95119098552453) (lf 1125990076326559758) (lf 95119098552453) (lf 95119098552453)) (lf 14027448525) (lf 3244363) (lf 9372063014101892137072)) (node (node (lf 7583703087) (lf 97867541135398) (lf 7583703087) (lf 7583703087)) (lf 8389369885) (lf 7822131135164449013776) (lf 115459728089170))) (node (node (node (lf 5033271307) (lf 765686706262425608) (lf 5033271307) (lf 5033271307)) (node (lf 138001260109995) (lf 801734200079564842) (lf 138001260109995) (lf 138001260109995)) (lf 1693423836756377656) (lf 7896107270340352737310)) (node (node (lf 30238247673875) (lf 909804095509151756) (lf 30238247673875) (lf 30238247673875)) (lf 1468220762757849094) (lf 3277079) (lf 9371927869829187059758)) (node (node (lf 12416524453) (lf 1098993767329447950) (lf 12416524453) (lf 12416524453)) (lf 6241820755) (lf 3244399) (lf 141298251169804)) (node (node (lf 1378131176279400466) (lf 97867541299250) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 14967070879) (lf 9298059812248247402512) (lf 16375881766)))) (node (node (node (node (lf 872488965) (lf 141299190120498) (lf 872488965) (lf 872488965)) (node (lf 134702859460773) (lf 115459727736914) (lf 134702859460773) (lf 134702859460773)) (lf 2105561) (lf 9372026936926361485336)) (node (node (lf 25840603766799) (lf 6567806576947399835656) (lf 25840603766799) (lf 25840603766799)) (node (lf 8523341855) (lf 909824988646293554) (lf 8523341855) (lf 8523341855)) (lf 69827243728991) (lf 7822347321140702724136)) (node (node (lf 14698373279) (lf 909804095509413900) (lf 14698373279) (lf 14698373279)) (lf 5167996941) (lf 3260715) (lf 8043744286519220420662)) (node (node (lf 12684992683) (lf 16374874134) (lf 12684992683) (lf 12684992683)) (lf 14899929298) (lf 3187075) (lf 141296774529038))) (node (node (node (lf 4764852231) (lf 141304022384710) (lf 4764852231) (lf 4764852231)) (node (lf 12752183474) (lf 97861232902182) (lf 12752183474) (lf 12752183474)) (lf 16913105068) (lf 7379517370382741323804)) (node (node (lf 927837191354310790) (lf 134149546295304) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1564857) (lf 16375464006) (lf 1564857) (lf 1564857)) (lf 2105593) (lf 7600977387255553949740)) (node (node (lf 14966579343) (lf 90169483116558) (lf 14966579343) (lf 14966579343)) (lf 100949364644900102929432590) (lf 3547567) (lf 9298239990318203011150)) (node (node (lf 61026049810447) (lf 16375136278) (lf 61026049810447) (lf 61026049810447)) (lf 14832853195) (lf 7526956208386795044880) (lf 141301337702422))) (node (node (node (lf 92919001325703) (lf 630578716099051528) (lf 92919001325703) (lf 92919001325703)) (node (lf 16711622809) (lf 134154512121894) (lf 16711622809) (lf 16711622809)) (lf 138554908508340) (lf 7600815249972386922526)) (node (node (lf 12147990681) (lf 765702106002046988) (lf 12147990681) (lf 12147990681)) (lf 5167980549) (lf 3547567) (lf 9371846805035894243374)) (node (node (lf 98967590576260) (lf 134149948358670) (lf 98967590576260) (lf 98967590576260)) (lf 14027432081) (lf 3359055) (lf 725156514947497992)) (node (node (lf 7583703057) (lf 11006754854) (lf 7583703057) (lf 7583703057)) (lf 14832804045) (lf 7600833256674315042832) (lf 93469293232166))) (node (node (node (lf 1155085) (lf 90169080594440) (lf 1155085) (lf 1155085)) (node (lf 4094124085) (lf 134151827669034) (lf 4094124085) (lf 4094124085)) (lf 69827377979483) (lf 7896161313535881281566)) (node (node (lf 30238247673863) (lf 76973733101580) (lf 30238247673863) (lf 30238247673863)) (lf 12101460473106039095304) (lf 3490073) (lf 9372080992216517935150)) (node (node (lf 1400875) (lf 11006165014) (lf 1400875) (lf 1400875)) (lf 16443449557) (lf 3375473) (lf 88520081850380)) (node (node (lf 102266796671155) (lf 134152365310002) (lf 102266796671155) (lf 102266796671155)) (lf 17114587343) (lf 9371873810140984098832) (lf 141304022384678)))) (node (node (node (node (lf 1122437) (lf 134152365285426) (lf 1122437) (lf 1122437)) (node (lf 31339772796967) (lf 137449960325230) (lf 31339772796967) (lf 31339772796967)) (lf 9445732885817342951584) (lf 7526983236581629083676)) (node (node (lf 81605370723237347941498886) (lf 1098971776693911560) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 17114325179) (lf 1098993769745367090) (lf 17114325179) (lf 17114325179)) (lf 115457138711701987074490430) (lf 7896161319033439420456)) (node (node (lf 14631256222) (lf 1125976880844423180) (lf 14631256222) (lf 14631256222)) (lf 14027432077) (lf 3227955) (lf 9371909859828724056118)) (node (node (lf 11879686285) (lf 93463186325526) (lf 11879686285) (lf 11879686285)) (lf 8120901717) (lf 3375485) (lf 1157562552718147598))) (node (node (node (lf 9597689991) (lf 1157562556744679498) (lf 9597689991) (lf 9597689991)) (node (lf 8120639541) (lf 134152364376102) (lf 8120639541) (lf 8120639541)) (lf 69826438094895) (lf 8855256896282189807644)) (node (node (lf 82209907429036952849072136) (lf 639588120282644492) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1548473) (lf 945866979804856394) (lf 1548473) (lf 1548473)) (lf 3219847) (lf 7822239238048180518958)) (node (node (lf 270365) (lf 765702106136264718) (lf 270365) (lf 270365)) (lf 999913480378728590) (lf 3227975) (lf 8855401042256591503444)) (node (node (lf 855780697969082510) (lf 115456640434198) (lf 855780697969082510) (lf 855780697969082510)) (lf 14967070923) (lf 7379400270195359711248) (lf 10805493782))) (node (node (node (lf 110512261243017) (lf 6567671468958578475016) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685107379) (lf 7919747110) (lf 12685107379) (lf 12685107379)) (lf 66528440148023) (lf 7527046288075924013086)) (node (node (lf 14295474309) (lf 945846091097194508) (lf 14295474309) (lf 14295474309)) (lf 696397) (lf 3178765) (lf 9298086850338686091310)) (node (node (lf 1324087980348203014) (lf 1098971777096564750) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 1522266157712302098) (lf 3293523) (lf 141296371286024)) (node (node (lf 16174686383) (lf 801734203166572586) (lf 16174686383) (lf 16174686383)) (lf 8523604055) (lf 7895990169053459496976) (lf 10805100582))) (node (node (node (lf 42333143965709) (lf 909817293809729544) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685107381) (lf 909820591136653354) (lf 12685107381) (lf 12685107381)) (lf 140204578660539) (lf 9372026940224896368670)) (node (node (lf 30238650327047) (lf 7453250294686092181516) (lf 30238650327047) (lf 30238650327047)) (lf 1663051) (lf 3490079) (lf 7896107283534492270646)) (node (node (lf 1342104577746755594) (lf 111061680865302) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 48934106587207) (lf 3482023) (lf 88520082178060)) (node (node (lf 1482805) (lf 115459727441990) (lf 1482805) (lf 1482805)) (lf 729169) (lf 9372062961325334003728) (lf 1157536166317735978))))) (node (node (node (node (node (lf 90119) (lf 134151828414506) (lf 90119) (lf 90119)) (node (lf 12148170917) (lf 945866983428735050) (lf 12148170917) (lf 12148170917)) (lf 1827025) (lf 7379409281792660979736)) (node (node (lf 112711552868493) (lf 765686706262556680) (lf 112711552868493) (lf 112711552868493)) (node (lf 1564735) (lf 134151828062250) (lf 1564735) (lf 1564735)) (lf 1711438235534573660) (lf 7379517376979811090472)) (node (node (lf 84023517546408279781031942) (lf 9224137725765430362124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1486237360156401674) (lf 3309863) (lf 8855364996966898057270)) (node (node (lf 12483674283) (lf 137449960325142) (lf 12483674283) (lf 12483674283)) (lf 65426780905495) (lf 3277175) (lf 141296773939214))) (node (node (node (lf 1105927) (lf 141300800766022) (lf 1105927) (lf 1105927)) (node (lf 65424633159703) (lf 93463186325542) (lf 65424633159703) (lf 65424633159703)) (lf 1646761) (lf 6715371533333206204444)) (node (node (lf 96217938927759) (lf 9224173752363426136072) (lf 96217938927759) (lf 96217938927759)) (node (lf 17114325167) (lf 134152364933170) (lf 17114325167) (lf 17114325167)) (lf 2105473) (lf 9371909852132142661672)) (node (node (lf 1286285) (lf 1098993767195230220) (lf 1286285) (lf 1286285)) (lf 44535523106831) (lf 3359031) (lf 9372080996614564446262)) (node (node (lf 6936768500368374268044) (lf 1125993373518610454) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14564368585) (lf 3359103) (lf 17247289366))) (node (node (node (lf 40134926016521) (lf 1157562557281550418) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639145) (lf 7919419430) (lf 12416639145) (lf 12416639145)) (lf 1657395039200477232) (lf 7600977378459460927516)) (node (node (lf 114908697043081) (lf 801717702841516044) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515681) (lf 134153975545930) (lf 1515681) (lf 1515681)) (lf 3318163) (lf 8043618181331607306286)) (node (node (lf 1319065) (lf 90169483837454) (lf 1319065) (lf 1319065)) (lf 7583965257) (lf 3539273) (lf 9298239994716249522262)) (node (node (lf 104465350082702) (lf 137455329034262) (lf 104465350082702) (lf 104465350082702)) (lf 16846119115) (lf 6346391609265000529936) (lf 93469495271466))) (node (node (node (lf 7379454317793767399556) (lf 639585916427550728) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819325099) (lf 7453286339975785627690) (lf 12819325099) (lf 12819325099)) (lf 2039929) (lf 7822239229252087496734)) (node (node (lf 116560313385092) (lf 765688905285812236) (lf 116560313385092) (lf 116560313385092)) (lf 47834058006599) (lf 3490065) (lf 9150548926545760272430)) (node (node (lf 1333096279248805896) (lf 78073244991502) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 14631485651) (lf 3408225) (lf 725157614727577612)) (node (node (lf 1466419) (lf 134151828439082) (lf 1466419) (lf 1466419)) (lf 14967070935) (lf 9371765723749927010320) (lf 141301337702438)))) (node (node (node (node (lf 1106053) (lf 1125993376136511530) (lf 1106053) (lf 1106053)) (node (lf 134702591025317) (lf 1126010968523882570) (lf 134702591025317) (lf 134702591025317)) (lf 2105565) (lf 7527091320773662916632)) (node (node (lf 918828892453732493) (lf 945830694041731080) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341879) (lf 97863917420594) (lf 8523341879) (lf 8523341879)) (lf 9445872513900345000124) (lf 9371765736944066543656)) (node (node (lf 14563877001) (lf 1098976175008923660) (lf 14563877001) (lf 14563877001)) (lf 14631403723) (lf 3522857) (lf 7896161326730020814902)) (node (node (lf 95119232770189) (lf 111055640772630) (lf 95119232770189) (lf 95119232770189)) (lf 122060287959250) (lf 3424633) (lf 88520216068110))) (node (node (node (lf 4764803079) (lf 17248976966) (lf 4764803079) (lf 4764803079)) (node (lf 104465954169010) (lf 134151827439654) (lf 104465954169010) (lf 104465954169010)) (lf 16913400012) (lf 7600842270470639566876)) (node (node (lf 783713206245908614) (lf 1098989368880218120) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 401441) (lf 115456103563334) (lf 401441) (lf 401441)) (lf 1056881) (lf 7527055302971760164908)) (node (node (lf 10551960982613844549646) (lf 76973733691404) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 52232104501263) (lf 3408193) (lf 9372081006510169096264)) (node (node (lf 34637770743847) (lf 97863917256726) (lf 34637770743847) (lf 34637770743847)) (lf 1794139) (lf 3473791) (lf 10805100566))) (node (node (node (lf 84122371432583) (lf 17248977014) (lf 84122371432583) (lf 84122371432583)) (node (lf 16711622837) (lf 111058593857574) (lf 16711622837) (lf 16711622837)) (lf 138555110105300) (lf 9371900838335818137628)) (node (node (lf 3422740499) (lf 76973732970508) (lf 3422740499) (lf 3422740499)) (node (lf 2105505) (lf 16375529582) (lf 2105505) (lf 2105505)) (lf 3449251) (lf 9371783754641110941742)) (node (node (lf 98967590600869) (lf 801718802353274894) (lf 98967590600869) (lf 98967590600869)) (lf 14027448465) (lf 3260747) (lf 9372081028500401651824)) (node (node (lf 7583703085) (lf 11006427174) (lf 7583703085) (lf 7583703085)) (lf 14832853205) (lf 7895918111459421437968) (lf 11007172718))) (node (node (node (lf 2885804043) (lf 74771488489480) (lf 2885804043) (lf 2885804043)) (node (lf 16845856947) (lf 9224173771055123808298) (lf 16845856947) (lf 16845856947)) (lf 16712114393) (lf 7600977379558972555294)) (node (node (lf 17044108140551) (lf 945832893064986636) (lf 17044108140551) (lf 17044108140551)) (lf 1646665) (lf 3326231) (lf 9298239972726016966702)) (node (node (lf 11342749833) (lf 134149948948494) (lf 11342749833) (lf 11342749833)) (lf 14564368595) (lf 3285391) (lf 88520081588236)) (node (node (lf 1378133375302656018) (lf 909824992270172210) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14967038159) (lf 7600977371862391160848) (lf 17248976934)))) (node (node (node (node (lf 73733) (lf 909824992068845618) (lf 73733) (lf 73733)) (node (lf 16443154597) (lf 1126015366570393682) (lf 16443154597) (lf 16443154597)) (lf 1777825) (lf 9372080980121890029592)) (node (node (lf 43432789811215) (lf 765686708141637640) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325111) (lf 1098989371698790450) (lf 12819325111) (lf 12819325111)) (lf 69826975227999) (lf 7896134297435675148328)) (node (node (lf 12483543196) (lf 76973196492812) (lf 12483543196) (lf 12483543196)) (lf 14027432139) (lf 3309867) (lf 8855401025763917086774)) (node (node (lf 11611234445) (lf 7919157270) (lf 11611234445) (lf 11611234445)) (lf 5973401685) (lf 3195259) (lf 141303619895310))) (node (node (node (lf 2617434119) (lf 111061479833674) (lf 2617434119) (lf 2617434119)) (node (lf 3825655861) (lf 909824986230177830) (lf 3825655861) (lf 3825655861)) (lf 69826572574799) (lf 7600878299267658596380)) (node (node (lf 1187857) (lf 738668413609689100) (lf 1187857) (lf 1187857)) (node (lf 1564849) (lf 7919747142) (lf 1564849) (lf 1564849)) (lf 2105585) (lf 9371756733043346669614)) (node (node (lf 122608365592719) (lf 78070023372814) (lf 122608365592719) (lf 122608365592719)) (lf 114912858300559) (lf 3178821) (lf 9372026966613175435342)) (node (node (lf 61026049777679) (lf 134153975185430) (lf 61026049777679) (lf 61026049777679)) (lf 16846135515) (lf 7895891089861657165840) (lf 17247879190))) (node (node (node (lf 110511187370119) (lf 738667313829609480) (lf 110511187370119) (lf 110511187370119)) (node (lf 1531963) (lf 115456640434214) (lf 1531963) (lf 1531963)) (lf 1135043461982617780) (lf 7822176178857304195102)) (node (node (lf 14295474329) (lf 801730903021076492) (lf 14295474329) (lf 14295474329)) (lf 696393) (lf 3383707) (lf 7896134300734210031662)) (node (node (lf 30239724216359) (lf 78073244729358) (lf 30239724216359) (lf 30239724216359)) (lf 1728595) (lf 3195219) (lf 88519813021704)) (node (node (lf 11879702701) (lf 16375906342) (lf 11879702701) (lf 11879702701)) (lf 16980353229) (lf 7379481334988652527632) (lf 141298653020198))) (node (node (node (lf 15944059559947) (lf 765702105733611528) (lf 15944059559947) (lf 15944059559947)) (node (lf 4094074925) (lf 93466407780394) (lf 4094074925) (lf 4094074925)) (lf 69827377979451) (lf 8855392005370522796062)) (node (node (lf 47832447000599) (lf 1125976880844161036) (lf 47832447000599) (lf 47832447000599)) (lf 14027399305) (lf 3391773) (lf 9371765743541136310324)) (node (node (lf 32438747488267) (lf 93469494558742) (lf 32438747488267) (lf 32438747488267)) (lf 16443482325) (lf 3408241) (lf 909815644810723340)) (node (node (lf 12215287987) (lf 97867541692466) (lf 12215287987) (lf 12215287987)) (lf 14966972575) (lf 9298122862643030704144) (lf 93469293461546)))) (node (node (node (node (lf 11074084997) (lf 141303620190258) (lf 11074084997) (lf 11074084997)) (node (lf 34638307680295) (lf 16375906422) (lf 34638307680295) (lf 34638307680295)) (lf 1974473) (lf 7600770212876601507868)) (node (node (lf 81605370723245044522893318) (lf 801715505160667144) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819292335) (lf 945853786202193970) (lf 12819292335) (lf 12819292335)) (lf 140204578693311) (lf 8855392010868080934952)) (node (node (lf 1286173) (lf 7748542315054057996300) (lf 1286173) (lf 1286173)) (lf 14832738445) (lf 3277107) (lf 9150666024534118629430)) (node (node (lf 103915460010125) (lf 909820588183601174) (lf 103915460010125) (lf 103915460010125)) (lf 8120901705) (lf 3391869) (lf 11006124054))) (node (node (node (lf 9530572935) (lf 141301337931858) (lf 9530572935) (lf 9530572935)) (node (lf 3825541145) (lf 111055641034790) (lf 3825541145) (lf 3825541145)) (lf 1648379043718479918) (lf 9371765730346996776988)) (node (node (lf 79724190736521) (lf 639588120819515404) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548465) (lf 1098993771355979850) (lf 1548465) (lf 1548465)) (lf 3227907) (lf 7896026214343152943150)) (node (node (lf 270361) (lf 801730903155294222) (lf 270361) (lf 270361)) (lf 122059751022734) (lf 3260743) (lf 9298122900026426048596)) (node (node (lf 104465417232554) (lf 1126015363751493654) (lf 104465417232554) (lf 104465417232554)) (lf 16846151899) (lf 7600761199080276983824) (lf 17247944726))) (node (node (node (lf 6198790635083801870468) (lf 630578719320277000) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12685107371) (lf 137447141654566) (lf 12685107371) (lf 12685107371)) (lf 69826975031351) (lf 7379481342685233922078)) (node (node (lf 14295670941) (lf 90169349619724) (lf 14295670941) (lf 14295670941)) (lf 5704884229) (lf 3293453) (lf 9371873826633658515502)) (node (node (lf 1384489) (lf 801718803695550478) (lf 1384489) (lf 1384489)) (lf 1522266157846519826) (lf 3342675) (lf 1157518571849728008)) (node (node (lf 11879686313) (lf 93469494788138) (lf 11879686313) (lf 11879686313)) (lf 6376054815) (lf 9297942718657935556624) (lf 17247551526))) (node (node (node (lf 42334217707533) (lf 945846090828759048) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107373) (lf 1098993769208496170) (lf 12685107373) (lf 12685107373)) (lf 139654890217690) (lf 6715398561528040243240)) (node (node (lf 47832447049751) (lf 7748398199865981878284) (lf 47832447049751) (lf 47832447049751)) (lf 50032947060747) (lf 3522847) (lf 9371846809433940754486)) (node (node (lf 1342104577880973322) (lf 115459727441942) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 52232641470535) (lf 3506545) (lf 134151224262668)) (node (node (lf 1387141674337476658) (lf 11006754886) (lf 1387141674337476658) (lf 1387141674337476658)) (lf 663585) (lf 9372080975723843518480) (lf 945849391041364010))))))
set_option maxRecDepth 524288 in
private def p17874 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf413583c3023912f60ff846d803a00420ffc4b1096e12cc0ff874e824312cc25884b70e9e09ec1e6813d024213e426985a5096612c425b874f04f60f34253848a88d31d2422e805a824b15f428640538a620ac2028c4b5096e106416782cd0196014c028842880af12c425b84b30e9e015c1e6846880af12c425a84b70e9a015c30a82430742129c23684b1096e015c30a813f00ea12cc3a7858d099a13dc0928469824e194a213c1b50fd50e7e2d4852680af0b3416482c305762db400d84b7096a015c0084279905e1eec25b84b1082a1024420838d07061d2211ec24308d2042c2c9856909e908de3ef87f9036620b20ffc4b7096a12cc25884a70832105416682c9057615dc17d842909f6133c0c8842f0da206fc213868f03fe1d342fe86f90de60d1c0a081d504f2111c2bd84d10a6608dc119805a83ff105420c82fb0d1e0aec16681bf096220bc1cf81ff0d6e0bcc3ae876303661d7a0ffc4a7047a12f40ff468f85760b340df84b10daa20243f781b31091049613d8124881f103c40f44fb896e12cc21844e589a2139202bc05700aa10a226bc4d709f604ba308c5750bcf16a427d458388ca146c2cc85828b3f141457e81ec8aef105420c82fb096e12d4259842916e2133a06bc0210021035625a84b301ae035422b4525896a12cc258875108ba1d2a287c821160a1fca285c4b7096610ba267c2cd059205ca0ffc27903fe11b429285a10b19130e10b802502a912f60f3840f85920aec3f7884f045a0e76111805a824704f41e6827b0916169426984f902450ab6268857a81b31d943ae82270eb1017626a850e80b712c425a872509661054207805b00ba0e741d087130c220de406c845080bb12c425a8725096e1c8c2598727094e106416782cd097a18fc09e83cd04f60ff424582ad0482090c2cf85a50d1e184426684d30aee13e42238125068e0d2c03a86ff0bce017406644bd896e12cc2178431096212d43928723094e12f4236858d0b1e164c26684cf09a6167c2bc84f50986184409f810b0082109c2f384f383aa0d2c22344c3896612c439384a701ae035438986f7079609e424544bd848608f430880d50ded0ff613d83cd08da122c2c681ad8b42167a02dc4b1035a1a3c1fe805b160d109e20c82cf059a109a02dc4b1096e1c8c0e984b50e4a0904253804102ce142c28684cf09a215e4279844707fe0d1c1a5810b0dfe179c02d861087fb129c25884b50e4a06b43478241096e1c8c0e98419082a0ff41cf84470dfe15e4267850b02ce010417d4427810e03320d6caff0962109c25b815f096610c416481ad0dee2dac0fd82570fde213c4178b79007621440ad85010a0a12f426185970b0e11ec23286c3875e0dec1b341ad896212d439286ff073e12dc3918347094e0b3415d823d08da163c3f78849099e15e422381ad03aa1b0c2f381c501461f4a5c2c1d3088d2e0e1e6827b024213e426985a509151f4e00880250fa52e0613781fa96ff01c41824b7d906a0ca44264b1581a62c525bdc35f0ab700342ad856f09811656137811689b3165426c4b79896612c45bbc3c508fd2cd62848b3505d52dd61108b0c96e70ec41ae4b71842e11425b7c4b107ea107211bc28b046e0ac2368c1df029605ca1a8c35105f519ae29d82ea8a5f14bc158465f8cd6026404b865e8cd719ac04a86d08cff1a3c149867e8b4f16a42d344eb8b3213aa100c201056214942d0852e8edb1db43b582d096db051c5b0841505a12dae0a58b69850608623eac7d50fae0b425b3c56f0a292d961d48b6096c7081c0704b61828e0442265c4cb02b12c9e593850096bf15342ac4b5d96ae14f25adcadb0a952d66594835e96a709ec5a94b578b0a138a5aac26d030d1276254849c96a712ac1e682b1024a14bc2d084f696a30ac42bd857d0a65166e2ac85850b352d3e0c78088969b081c10588e08ac316a42b04b4b8aea15562d4855495df2bbc5784b4982f62bde57b8510968f1414276c56f09d92cce59982e8968b15942a04b4386122d06577817e899714241af84cb0abd2cfe03781b102fd2cf601e80b08a33132c28c4b3b8a2e131e00684c5898e1312573cae705d12ce62658508966f14241768b358996150a586cb0d02b92cce2a085650a0d2cc60128010965f0ba429d84bd0a960c22596c35f16570bb4594c53b164f16642ab454d8b0a1532592c22303e11c1e21e84390e0d2c8e25a84b316460d7c1ae8369089e213c1c0882e964712d4259855d098e14840f881ef044607f4228884e9643088c1c08b14963f07bc589835c963b15942ae4b1b8ade156a58cc30b085d1c7e25b84b509621c9438f84370e112c5e01d815a962b0d7c0f88b138aba15942904b11806606dc0ae4b0f90960ca44194b0d8a0212f428d81f0961700940744b098a36166401b850102b52c1e25b84b50832105417d8428960b08843df4b0383fa07ba26ec59509b92c060cb832095ff12d42598373089d2bf62b7851e95f70c1c57cc00d0a9a12fe2c284be95ef2b6c0ac4af5831210c2579c45f0de52bc603983068e73117439c4aef8a2e15462b2855095db0ca4575c30915d30bb4573cae10a9514de2ca853695cb00f40084ae38a2e05fa570c5990a75144e2c2851295bf057456ec51115b716642804ad986520bb256bc03b02b92b5641f81b30fcd2b4e1a381d30889) (ReplayFast.packedGroup 6 0xa4e15d82c9045a036402d84b3109a1fac40d87b7052600ec067871b09f311dc58644f785760b2411680d900b612cc429884b0fe620843df883b0076033c19484f708ee1c2a1cec2bb059208b4416883510661f7c1ce881489cf14f4266c493048316142b6844080af0aec164822d0832105420482cd0306061c1c980d9046e0d9c19d8115022602cc05a8241007a063c0b98057099a0a4c41644cd8832102419d805b096e1c7c383845909990a4e42583870f6d015e02d84b7096a12cc253871b0e0a1afc38c87170cd218ec34583450526073409d827b00ad1256273849489ef12dc27b4325896e12c419286d689ef2c34383805a88bb11743ce44f383522c32273c381070e1ed20d5c383007215aa020c041096212cc240847f075e06ac13782cd057606fc25b841908120b2411683c70676036402d87070a1a133635d8b0f107506ae12b87eb10962de4137883f1036088c58a83850f6d036629287a70a1e08943ed4041835603644028811101a124c3fc84b1059a0b2416182bb037e1f5401d84cd09ce086c11b880107020102273c05b044e1eaa266c41508120e4a24ac84507061efa020c0410dd6119421d858903ff2d1417641af88f6166c1af40d985760b2411982cd057606fc06c81ab096e12cc2588415081207ec2668393035e07fc22288330fe61efc01d8237108a03441c186eb0dca1ba421b8475165908de1e1836683ff102420a8393096a12cc25884f9046e139c0d984930f4e142c01c838705da1ccc29d830b0b320d9c2ab8ad501a21fbc0ff835a835f102420a8393096e12cc2538753105a1fac425803b0f6e11141c38227035e016c38b871b092a11d438a83c3022a20fc33480d106be04bc2ab84fd0b3215a429d85010afe0bac569815a899b105420484f710a60e4c222445d85760b2411687950f0e1e6c3c6839d89260e7206cc1ab05860aec13982cd037e13cc22e82c9045a15c406c882104b214d429840d9882a10242498445099a03622b8c2bb059208b427c81b309261f6c02d82250f4d13ce27b841508120b2415d822d10a611141c583c309e5117642682c9057608b4425841508120e4c22e456b85da151e006853b0b3212ea29ac4b7096612c436786cd08ea2c643634531896e12d425886c50d9e1b2c36486b908b610dc42545278b3219aa292c50f0446089c3d641ab8356203416682bb05920b0c3ea88050ffa106420a84090ff20cec19487ab072608cc11383870e0906ae0d588390fc606cc16682bb037e20ec286c41508120b2415d83930466111227fc073096612c436f86dd08ee11d45a144f7909a06cc3fa44d789261102236cb7d104620d420a840907261f041c382250e09111625a84b10889117627f882c864b1ccc21c8730835712d42588419082a102416682c9057606fc27b833b072608cc0d58325088b11b4222845b08b21afa222c4b1096a11b402d845d0dd50c9616482bb0466102420a8393096612c458787bf0d761b7c36e86d70a1e11d407f84790db2045433041ab85920aec1198409082a0e4c25884f9046e143423c81ab0366139c24987a7070e1cca0d5c4b70966129c3a987eb0f6e06ac0d78227070e016c38b871b0e0a125423a83250e2a111408a857509ae19a2286c4b105860aec13984ff0366139c24987db04b21ca227fc7eb10361edc1118259070e1bea27dc5990ad513e642581b30fe513de25a84b10832102442687f510a606cc19d883516fa00ec36d86df08b6116427acb3702b913ce20a840907260d9a23cc2c9057608cc0fd40d98962036437684790d9d13c610d815c89d32bbc0be44e7887a10ec02044e38bb217bc04d85ca897f081c585409f8cbe17aa033c09f001a12fc271406580ce003c03244d5895e2e12269c43f060a15442b844d187d61292244c3f1071511b63608af30dcd044656e817880ab01540884469895e1112207c27b09110e861fc82a90949090e012815282430dcc1b240d9881e0364085c03d08d9036625884b308320b3416780d9019a17fc0a084b50ea2105416481110c2e090c1d081210b2213c4234872f008a042a090c4b10966106416682cf01b203342ff8041094e15e427940d98042036425984b1096e12d41678419082a102416682c905f6044430b842902e6063c0aa82070726048206cc40f096612c420c8415059a0b2415d84d1007a0bec39781bf0dea08dc179823301b21c9a268c0d709a200742078ae509a3010425884b308320b3416780cd0bfe0d2c0ea8141081e024c253841505760bec39784f30afe06fc2b486f509ce08dc17980bc897b2cd40ad440f896212cc20c82cd059e103c25e44cf89d214d42a3440f881e11b2266c3c30715103e25984b108120aec20c82cd00a2103c2ff44bd819617fc20482bb081f0cfc0e284b309621cec02086f50876103a234c419082a0bea207c4b309621cec37a80990f2909e62bf856909cd09061678419059a033401e80c8824312cc25882c9057608bc0908726847b04f45c14121896612c429281210e9507fe1b4844e824303dc3df40d589aa13fa02bc24116a2111a020c4b1096a12dc3a681210ca6015c06a8615027e07fc02084a7074208f420a840905920aec119839308d1015e0ff8057059e12c425b841908120b3415d84bd007a03243cb840f04f204e42fd867d012e025439b86f1037a)) (q (ReplayFast.packedGroup 6 0x14ce01b81068a63089c01b815c8a5b14640bd452b836a05ea294c02f10d5149e113815c8a4b03444c54523824e045a28fc4770a55142e0d8803302b9142656f817a89ff095c08b44fd84ae086c0fd44f9836205ea277c15f02a1139e01a832b15d20c12270c4c70a4207b226fc5530609135613184d489b70d5406544d584d20b42268c3ad01cd132612b817c89830a8409c44bd80720baa25dc01710d112e610584a6896f0e041c2897a896b086c5c044b396be2bc2029c1cd00a512c60fe818902a9129e13781f8894b015c17544a38a4e1052250c1270235014601c8050874312c41d0449b827a2d4a02ac25100a9103e255840e893312a424c448f8952126a05dc1410175111e2578446891712ac24544878956121a23cc5690a8911de2b484fc883314b420c44758a5a148a238c52d09dd11ae29684e088b714b426d44598aca137a222c5910a51109e2d085628803159c20042b18a660ac2006c4b900191066264800c882b12ec006412f827604ba05ec141017904c609d813088130d1c26a439d896213421a8c3a706a10dfe12586d086fb008c5a740cd82920332065c149019503260a480c88273050c09c435989621292167c4b508e10b3625884a2859312c425042c38966123a15dc1f102fa2d9c28f4237817e0232004c381076208dc003800906120a4e5af835e846f0e041d8823700162cb211bc38107622baa0e3c0d3164107060e082b7038d087601d84bc837b034c1ad4173806a2baa02dc19703090166260800c80af2b8428d4051870e0bb2020c37f008206f402b4041843a0104049841908120cfc1ac804101260aec16681c5030e102420c833f06fe0874167832504e20e7401a80590272014202cc04101260aec16681c5046e057c25984b106fa1fcc41d88530dbe1b740ac807108ea1424184852d0aa50146020803505760dfc164822d01260b340e2823702be12dc25a84b1059e1064149805b05da15042b2850700a205bc065805880a30aec1bf82c9045a010404982cd038a0a4c11b815f096e12d4258817300a2016620a82c308b61c1c0ad87ea80a308dc020809300a2016400843fd8cd2025c2f1437f808211e4204841901260cfc10e832506fe12cc25883fc86fb0df43f944158ce602542fa42c38ce202542f8405b896a12c4161873900b50b0e22c845f0e1106f65bc821c80af010421384090832024c19f82cd057606f410e84b309620b241618273064a015c36f86dd0d8a11dc429822d052508de11b821d0082024c25984b10832102419f832516ee0dfe20484190082024c19f82cd057606f4213805706fe20ec42984ff10190dfe20484190082024c19f82c9057608cc14942378082024c16682bb038a08dc3f9837f046e08740208093096e12d425984b1083210240198b79067e0c9402b86df0dba10a4419885310760bbc23a8071165d0dfe11b87f3046e01041bec1b7109508de11b821d0082024c20c840905920aec27b822d067e0a4c1acc057064b0f0c18842938d7612d425886df08b61b6a11bc187043a13dc11b8aff0fdd08de15d82c9045a12d425b842905de095c10e8041096600cc5bc81b7073a206c111823706f60bac29d85990a3607ac0fe8451109108de02d821d081210640208093067e12d411b80570e0a1164384423b8ade161a10ec3590082024c25a84b1094e106420a8409059a0b2415d838b045a0cfc0e28293084e111441987f31042211442583310dae1aec36f86db06fa0dfc10e821f047611ac239858f093216442d642938082024c15d82cd038a102420c833f06b20b241168415071612cc258818704ae142c1ce83250526139c27c8331036e111436f86dd1042211423a80d31645142e020809305760b340e2850184e2061a192c09305760b340e2840908320cfc20a838b073a0a4c198832489f320d427c885289cf14c43f940578a16015c41643598082024c25984b10832105420482cd05760e2c1ac88330fe6211423c81bd067e212c198832506fa08ec1fec26f090108ee2598041101a06c436e84b50db612c436f84a710a611dc23a86c5167e1b6408985110c5e16642808b1104760ff21acc41508120e2c0208093096e12cc16682bb08f206f4213844504360d6427385250a6201bc58885010b32144457a817a86b3111410d840908320104049833f096e12d425984b10dae1b9437584370fd620b441f803302ba0cac28388390aca0c442ae83af06b20da42278848884f109c0d881b71009109e21387d68a631f7c1c087e68a4b20041c087f88a1f0bb4286cae10a21142e1968331104d13e61c0884689ef09ac0c344e7905a0e0441f4057865620e2020c041096612c402b82710901015e020847900ad131601d8b3315ad125627382ec8483090429e447b8b0a15b223cc26b08f111b657c830888bb124c23d443982ba036600684c50a0d015e22e8041096e12cc20a840905920aec116839d00ae0e2c14980d9092a016c38d871708da124c21b84390fea13d601d84f488db0aec164822d00b60e7420a840907160a4c42987f31042211401d80d309f2016c06984b7096606a421c81870e42095c23a8b2285270aec164822d096621343f5884b103620fc111838100b61c6c23b84751629015e1ce82bb059208b420c84150812015c0d4839301b208dc02d833b09ee0a4c249846d1079) (ReplayFast.packedGroup 6 0x5543768152825f0d34367836707de0d9203bc01b15c90116144825b0a3e04ba003c411028a050c205837d06ae001c1e480450e7209c408b4045829205143a885fb03461d32003c077008a0c8c1be800b000e0ebc3ae8b2c835f0e140d74077808a0c2c03b8079829205143a440778fba0114185837d058e05240a181450572051c1d7822f0eea1bac409811704ae08ac3d78221162a180403c80770bc108be3fb806b0ee9071e3bf806b100d01260a4814305960ae43a940458b520df40a48143075e012439880b303520112024c37d06ae105c20582c70292050c15c804900d201bc3c087710dd61dcc1c7822f0ed20e1411283fc80930df40a18145075e1d9c3cc806b0f121bac3c5811704ae1e140e38604808b132c3ae82b9058e08cc1ab841708160e2c0058007008a0d7c2ab8ae115b601243f887810f7a173c0ae40498292051c00382eb0a4e1d5c02380490b6d149e0a480070a4e1dbc3ad85cf008e178a265c2b9058e08cc1ab841708160e2c0a481450eea20c43d787dd070a089c31d404586ae105c205838b0016001c02288310f5e1f741c284ca808b0ae416382330292002c003875d06be155c57084eb15b605643b787a50eb6173c17585e3008a04123aec38107061ef239dc21901c90b0e0a2814305820ae416145cf8292050c0a281470b9d18163ba80690f1d173e30280770b9d1cc60a4814316791c161e1882886fb1cec398837d0af20f0c41486eb1032210c16382b90fca08b41118843082e102c0a4814507161ecc1c3863b8bc601dc31d43fd87fa1c1239dc37d0dea1cc61be873b00d61cc42bcc2c705820b2c15c83c30af11cc60a4814506361cc4045473b86fa0f0c3ff437d8e760df43acc75900e601c43c447598ff601bc3c8437d8e7605240a287590f2201a43bb837d0f951d6639d806d00e21d9c0a4814506fa1e0a3a4c02101151cee39d875d081605240a181450836002c003833b016602c40d4800f0eb2050c0a2806d022e1bac3a4475d8292051439c808b00461d363e280730f951cee3a6875d0e7201d439880108e731cec39c475d8292050c3a680b1064602bc0d48313075e1d743af8149028a0df40a180b106460c4c1d783030a962b6c3e18149028602bc0d4800702ba05240a2837d0f42088437587c88ebf01b4003876f0ed20c0c375854b0ee62b6c110815c8ebb06a40a181450016001c3acc7e10f62045c375825716ea205a3a8c02101111d363a6814902860b2c15c87510ea706fc05947518816106c19d474d828a050c08b8257001e102c0a4841b0dd61d34036874b0e93095c0a481450352060404487488e9b102c0a481430836002c00387e10f62205c1108b0d03521d2e19d80b28e93002c00387690ede2dd43b9473b80e601ac3bb47398ee201b43fd473180421cc214ac3e5052a04ba37ac14906361bd239bc05903e1010e0a4814702be010c03287548e670c8c0584731858e0b0416582b9004a1db2397c36903fa0392394c02303460552393c20704851c96179868e8b9f173c07885b68e3f00d4195856a872b09140a94391872a10141c8419b8342066c16841998332067c168471b891a1202025c4d900951c661c1835a8e2f0d3c38ac3e9067d1c26011831b03460232383c01f0dff05bc37dc19102a11be6153829d030d19a614f8297030d063e011818f0cd21be40aa827d03b20b42125c155049605420b5c01f02d6054a37cc18f004619a412581548def0ec41af4261865a0c220cac19504c2061237ac19700420232376c2470dd91bce1f981388de30a6c09c46ed83be09fc16846eb8286051413581168dcf00940a2814716c51b9626183788db701bc20c43d78286051408b42c384e6045a142c43108660a141eb82c28db300bc01d888c8daf041c17684710a850fbe1d183ef083918ae1e0830e8ba7088406780d902b516f62de807d0102174a2dec62b00fe16f236ac02101c11b460c1829903091b3e1e883d506c91b36048808b03c2032a2bdc0e901c609345b04041808215ea26ac04109a91076020841c85a30104168418d831a060a365c0ab02311b2601a82e88d8f0ebc19183108d8b13bc0bc46c18b5e11a230dc295091d181631180f10c09180630d80f30c011afe1e281188d77025c04a852c8d7309c40c246b7844200dc586468f870e089c10e4237803608da345c127012119c6010812701d106be24981ae8cd70cac01a8ae716fd19a60c7802302a1185e11184f48c2b01cc5a085d88bff01cc5a145fd81a62c7a296c0730a5917ee138805a8adf057c2b7452d8a5a0c122fac3c7062117c60cb81828bd706b420045d980e60c122d7c2ad0b5d16a618d830c8b4b01ac0bd45a1878a0d922cdc54705d11666016803710dd164e1948304846b08d429e457181a615c2297c1ad0a5d164659d817c8b1f0f14090458d840e07e22c3c3c506cd161611280cf03e113be0c484ee8afb085c0a9457b8506075c16845798ef61de41684577967605ea2b8c22303d915be0fe81528adb08ec2824569806e056a299c0d1070a089c29944c9831213222b3c20903ed159608f80848a5b14b42a94563802e21d22aec32900a1156e0d4817e80b32bf402c42a389061204151839c846b144c0be4231846a0ad4118454581820222259c4b306bd150613784a08a7700bc17542cf859e10a229ac55b06b5))) (q (q (ReplayFast.packedGroup 6 0x20e442f4125815a034402a80130032059c1108037002200f409281770f7e06cc41c891d161a1f6c1e385f504ae0d3408e83f7067d05de0688037122e22f41c182011672142a092c8fb120222e41c1834a815b015441c80ad01a20492056c0550442034401b80ad05b20402056c05500320884068803715a5015606880ad00aa1c64283852102ed06f6068857082ef00943b1405580aa02b4068823f037a01ac0bb41bd86ae0e440f38231070a088406882fd004a06f42d9836905ba0d7c4258701075e162c41e8463042e130c233842d08ad08fe0688055015a088401b8ab7087206cc035806f161a05744b382570a0e141458e8afd03da07f40688b3115aa0d741d78adf062105de2e987e302be07f41214055815a08840f3835702ee29dc53a838504620e440128b31042e054c0de836905ae039c37e83ab00a905de05681678442034401b81910fa5040628385210e3e0572056c1010159049609289de815b03440568125844200dc4ff87bf036628145868811140102b6068803713be213437c89410bea0f1c1388501015a0472080c1010442034401b87190ae2141c290817682030e0c11080d1006e08042388b3908ea0414083810102ba056c0f681f1047e04b414881a90396095c13a81870f8e0ac408e8125075e059c17987968403150c2af82ec82e701c40b941238956048a0e6c3450399058e27988de82c3058c0b0820095d3047415281c48df3281411081e706ae27fc1c8823114060e1424986f90e392b7e055811c95ab0da4338891a95a713cc46c484d844227fc0db884d161a01a412b805b11b1262e1268218926f0ebc45dc257025a0472437c3af0239212e110803708e211d4082884b03d9214e11084f28d6f06c435b447f891a11fa428c0250fa1213e00f888a8fa71f4c0c248278442209a426c03701b208843de8736909707f408480e68fc700dc3f14849842e211e0b78242886b123421a4811878e2042422c033126d21062468430907f0e044f4483583221ae22b8c83900720e0c41a85348aaf123422841e987021b141ad85570abe2b6c23a81e90ae11d8e11081ed03d207c228ec03b036614720f4c1fd03d2054c0af8b168d8b0e043b18b248a3b04440fe81ef0a36147456d85130d8a0562088c15302aa057c0c4811102b1040609d813f020120f655585e312311d961d883290ec91c665a28b1d097a0b5c38c483b875e178a41cc2e305b6160241ac2d70f690b665a28b1d097a0b6438c483382de186a37cc6f9059120c6246842e905f068c261482d8ada1802414c2591255209e394861b03fa057c58481ec9047065c18d8432904310cc221843e903f036458847ef891a1fbc1c74455891a115240dc223162105de0ae817703e106f61c281bd0b6708842d9481584b21612408c257071d20360c884c2901301ac45d4807819605a430d4439806e08840d984388e6f00dc1108736900b06d40bf47bf806e088412c87be846f068c11b480180e60c223fec50702b51fe6110822514ad1e6e037879a8b67155c2af8adb08ea15a424ec56f0ae1035624e813101aa16ca277c1b3098e141c28b84ee8e3f1c7c0f847f5842e130c0a9818902be2d223f9c1b309df05ec27781588fe3089c0ad47ef88fe0a741ac47eb8b9e13a23f3c037044210e23cdc0330f351cee0a3841105820514163841706f21cea3f1c22109c113ce2f884f300b50c7e18e831e8fbf0f1c2f147db878e0c3a3ebc06b12151e6e263879a8fa7060c279c25709e51f061108b108f7f06cc58647bd8e3e057236dc0310db51eee112860082e70cac0b9430186020d7a3dbc40502711ed601c854709791ece57383048f5f154c2c947ad8032236a2c0c4bd16521c620b2c01911a901760b2805d0b011eae03484c68b3f167c0ad47a7870e089427347a5805e00e4438479d807225d23cdc517099514ce5a385328f332cac1ad479787062d6425e479587020baa3c6c02f05e60ba22c1c2250b051e2e13681848aef00dc0d98576897b0e0c25e431f863e107226dc12701c5024604484db01211e1e1268781874a2d823bdc145029202223b4c0d10ecb0e0c01c8b2c8ec72c4c1ad475f853e0102095c021063e04ac048453b85e614ea3aec2a5027103860a3814501c11d5e0ed80ca834b06940ce82d08e33034438c4063821a018a3a9c3e707251b1e073862b82120132176c2ed0d8e0d7a1e0c3c10c5604be097831085ff0bfc1ae475184d607e23a6c07302f91c7e12b81a9030d1bb619185a88daf03845b280e886fb034c1be46cf80e21c7a2e9c0370ba5139e01c86d6831f0a640c7446980e2139a13cc1d504f107360e68468872b091c1ca44e980e613a211ec4ab04791a2e010868a8c0b00ec0ac4055828e0152207c3cd081d0b3615482cc842b08540a7434b866206dc27a4279869602ec13c86048d830e1c175463b88f6140a30dc02303460542234c43b08d1122e1e6848a8c0b07542344601892611922f1c31b061d178610581f88b9f062426145b782de0542149c293060d15661c086168a4f0cb40da852c891f1b04247451f87ca186a27cc3ef0076150c174425d84ba07e2265c06f09f10ff60da843e819b078406643f987520de21f7c03b08310e3e246848286fb14742ac81ef06ba07f41b480e8859b0fe41664289837606e4168425b83f209140fd422f852e) (ReplayFast.packedGroup 6 0x102c20d833e811f01e403a8175029a020420b814902860b0420d82cb011e06a405980af0646009c01e82fb02fe06cc3b0882b05e6138c07b417f80d61f743ad82f301ee0ba40c48234811f0064035817f0a2e023c0df80fd098d06fe2e480d101f71c140e3408f80d600642e480390af203442dd843680f3053404085c90286051427f808f00f21d9c3ba803901f60d7418481bf0af3131c57143098efa06cc3b740fb8b921dd401c81750292050c3bb8739038e0ebc3b780fb035202cc0578323007a0c240798ae681f71dd42e480390bfe05fc19185110a2e1cc45708adb098e03cc0ae80fb05d513fe0a481450026022c373876a811f053404780790b9200c4037835d098e145c0bf81b50ef90d762e480d10b761de2047c17501020b1c0a4814505820b2c15c8043011e1b9c3b640eb86ba171c1ae85c9028a051c07586bb00f6180a1aec5c90292050c0a385cb01d616d2161c31515e1053612b83d681fb172401b80fc81eb0c8c02840818286051427f85c90102071c00380f50b76205c06787e10e6e004c00c817b0eed03d616181c7000e0ebc07a85b9059e172402a807900fe053411580f900321daa115c5c901fb009c0158011003a1d6a07cc5c901a205140a38419098e157c290835d0e5e07ba07ac2c3059e071c37a80ef8b92206406780070af2006439b87e48103050c0a281bf010203bc009817b0ed605343bf40ef8586020407785c901ea1dcc39b876e81eb05240a28197011d03be2e48149028a033c3a487728103006418a82c7057208ac07680ef0b921f64040803715f10206040830681db17240a1814701da1994075860e81db17240a1814701f203b430440ef8b92050c0a380cf01de02041838553083203d407e86088103050c0a2808081df17240678143028e07c4332860f0a4203bc26345d189261c72058c149028602c4007877a8b931ee40a687a08b8f187403d865c884f050c0a28427023116ee0a181450b7516f619183248b770f0c08c45b980fe05343e445b395ae00ec59a459f8d061a6404d865a81c307cc07045718dce1f12271c6e7034d01f60a48143028a01f427185710d5e01ec3164571812a0264337451b8292051431985dd00f61ac221bc6e70f990cee19d8b3e884f0f1c161417b829205143bd8437011503de0a481450b7a19042f4807b0d65025e19487b281030ebc08c405980b207ba03fc41708220de40a2814701c6009439d407d8292050c07b807d00fe02042e3809b0ba101fe0a48143028a16ec04d85b880fb050c0a2807f012e01f430c40f781ee01f40bd40f7829205142ea80810b7d03ce3aa82f30ee903c60a1814701e2183430380ff0c2503c607886fd01e6198a078c0f701e219b21ffc383070e210a1fdc4cb06772b7428541bf800e04620bdc143028a18bc04a861e8087146c0c4840b058e05240a282c108360b2c15c833b037e01240d180430ff6200c3ea87890ee215c40db862f0bb601f421340438a36068c205841b067601243ac82cb057206fc0c48149028a0fec1ff804310561fa43c9877d065606c40bd404387fe0b2c15c81bf029205142b880430f0a1d9c0d9817b8c5e01f42ed404385960ae40df8149028a051c2cf817b0c5e182c2ed851100fa2b8456d876f0eea181402182ef0d910fee205841b0676050c0a388250fc220dc3c88331036e182c33083fb01d61ec21ffc3ff0f1e149c415442785960ae40df840b08360cec21387fa87f7050c0a388250fc21e4419881b70f36182c33083fb01e21ec22cfc2c705820b2c15c81b5036e1f522b8c329065a1e3a28dc14b05960b0403c81a6859f102c0a181450822046408b82710791052e0a181450232052c0c887c3059e0c2c3d083250dd61f3402a87c8859f052c20d84111601071e0a181450231052e16082cb086e069c0a5814d804a085c070414b82960b041658437034e05340e3842b059d052e008843705820b2c21581c70a36003c0d3814b059d027e3ee875b013e1e12167c417058e106c17d82ce8a370b2c16081a70a36003c0a5c14b01c114b621284508a37003c2be41c7886e0b2c16081a70dce212440e87ed038e1dfc00c884703fa14143dc4437834610da282c0cf0fc5027e19882f3013d123e20d840b067e105c17d8149028620ac3b0879305e6197c04f85d70136172204fc1490286027a21bc43706361f2a21bc41108360bf4190819703460c4c17e840b0292050c20d82cb057206fc3a581890f8a1f3c2938782884f109c415878f0a4e1fda213c2c702860b0416582b9028e0ffc40187d50f121ea419681b708d2182c079866087ff0ffc3c9878503660ca429643ff8656149c29681b10fd10fee00180010a110ece1d283a906c50bd6200842707650abe17382f485570ffc15782ab07f610dc247401b803600421d5c0330a0a1ff2104c2090755141601987aa81bf07cc1b280df02351346124878082b306cc0ac4471848a1e2c3af8b5485370dcc1b2836307ce0a6c1c9446782aa05440fe815f0b3d118e4c08a1b070e27fa22bc4fb09ad10e608b82a103f50eae11781f8874707b428d8ae10d810b66045834f014a1b32097c12f061d0ac61e783a307ce107214dc4d108a508fe0368315060d075e14d827282ef09cc14d811882cf049c08c412583ae2ba2056c16f0e4d015606880ad104e015400c8017024a)) (q (ReplayFast.packedGroup 6 0xc82098c63508be191205dc397080216742d385e7073e158424c80bb027a04ec07f813107fe0e240e683270dbd04f625586250cfa0a1433940bb89561c3431f82850e4501760ea805c8137100409185a30c9218cc2e086230c86139404d81cb069202ea029c283049e02bc1438053087a19d439f873d0e1e193409d84ab0512074c11c827b0a5d014e2258239081e126432786e30e8a1d0c13d81cd088a04f4029440f8b5616b40d68445039a18c420786e088971c4c33386bd01aa1c0a21ec283049e02bc1438217034e01d4043843d0c72048c388443d81fe08e42e686210cf219dc0ea849a851b0a3434e86890cae03fc21e428d889212642d585b1035a11dc20086a50d1a196c2cf869901fe0a32224c6a70d5a1a6c3558629072e12ac142c345050910f635086570d02035434a40958c3e16fc04a862e886f0e5c1ff443387360a12200c3cb090d0ffe25583cb080206b4243439982820e641ff443188060f443f7419981fe06621dbc2a70081095607b832080bb08e40ab805c83c712340f180e1015e120c240849f076e112412a4427891a120408a847e88430f441f380b0883f10d4246843106a6113c20f846f0fde0f44058441f891a10c42278455049e112c1df814588fe0e3c24f8144868f0efc05841cf839e0d1c22342cf877202c2115c26b09ee08ac0c241f9859e0d8a072c20b03f20a54072812080f7034403d441d848a06d422b8510883706240494417805e0bcc194859a81d7016c07585f08827005c00c886b118620cc4ba441180760d2a205c1b1099600cc57b434b82b22b74168415b8446056a152c387044e0d2a06ec0dd04e21404008811d01520a9437943ff86921002148c6390c9a117c32740d5852203521f2c2a1015d0f761ed83dd0d350a2e33f828f05161a121ebc8f311de163c47b438d880e104c1c640ed8b1a081c07681f6879b03443b243c1824e1b52072c361022603921d6c421086102061c2808086bb0f0c2f1435b87e61bc219ec38106b504fe068813f027600e41c1841509d6040a19dc20b03ed0cd610581f903ee095c10d833a863f085c1b98453046a039a0a8c16902a10986038826086170fa41a680b08613034420a42fb85b61eca122c06f100907ee19586c880af07e412281fa80a3014402b858485b314ac198850d0d910b460d985a485970cb418a8b7e848b09140c381850cd201020f9c1f305450826012857c83b3064437d81850306055412581d9041103762d083c504e2037408d400f801e0b2a167c78701c50b2e09382d8858f049c04442c380a20e1c29f823b0f7506ae06881aa845707e412d804082872e040a1875084530f7411541cd8472055c114405d8812011c02e40d587ca026c21e80d48333073404d829103310b061a2843b039a2d2c19a428d851a0f8c0984281850202ba15cc3eb0791001e003856684a7094c05742b18bb201cc57c429586e60d8a144c27b09150a1609e83cd0bd6103a12ac46f016108d612a83ad16c108be1aa807c8457117c24c4053895e014a104c27d053202ba0e3c3c704e2120a0e1c329036617fa0dfc0730a1104161138387020906be00b801910ad06962c18584833716c423b829483331844098418f931a265c1c0899082ff034c0f7417b84ae120a0a6c3c51702037c253414b80e601ac4764107806e05745a38106829309ac0fd414785e616020a2c27d015d001e0038208825f001c0974143800e11c207ec007056103ee003831e81f3001c1e040f7800e0692079c007033103c6003819a81df001c14440ed800e08ba075c007031d0106003804081c3001c26a40cd800e2dba058c007083902be00382d0813f0ec4149408181a214c4593835a80fb021c066407980e20cac01a85470d9101960d9857880930cac5bf404387620c1a003c04300f20c6c0218143028a02bc2ca814b058e052415c8147046607dc003807d00ca107c024407d815e0b1c15c823303ee050c0a285950086052c210804984160a12003c0fd058e0ae411980af0dd60b2c02180790286051408c830b0092070c0408595075e16ec1eb8257000e01f42058417071a052c2e4841b05f6123c078809f01e606cc2bc851b01a20ffc07d40af8086052c03c84270306050c0a2811704ae046418585bb05960ae405781c501c202c407740e1810201e42e480550286051408b82570232001c1d7822b01f10206009817b010102be03c80070b76172440981bd10310206021814b0026006400b876b0b6e1d5203cc0430296104420d832100421dea021c0790fb6010a03fc4f103f5010e03c8143028a010c35f82ce8087010c03c807f0b420dcc040407f808601e421a8143028a165403f40818fa2214404081508127007c2db4081884210ca03cc07901021bac2b8408f87062dea03ec80f0ffe17240688803035e202a03dc38516f501e60a6808100f2023c03e80f702ea010c00c806b062a02bc2ec807b0aa6024c28c855a815f01ac0a48143064605fc0e380b3075e06a45a082c280f705240a285ef0d6a01ec323409380d605240a183230bb2154c04983d7015e009c007841901c203b2049c40b08360cf203ec08f010205d40218079029a102c20d809301d606a419e807c81d71724018817500860064035857901d603de37387ca81d7050c0a2831501d5023e04780f7061905fe373878281ef) (ReplayFast.packedGroup 6 0x24f40b288d513ba01a4069883f0ad507fe0ff80db13da0cde02a897a83ff09e40ff833391ae015446041ff83fe17d41e382790666034c0358323061600640338948866701ac191893f0032019c193c0d112f1019e0d880330af222ec03341ff838e277a06dc3c70bea036c1378adf002107e619881ff03f1012e0258538864308841c184f484f30f1c13c85f4838f1f6c35c842d038d09e6137827907ea121213ccb8104de130408e406780de00cc0d88066832b01bc13c418d832a02bc077818c863b006445b410182020bb658e8b4507020bb218cc01315ca06ba03fc1b300fe15e20fcc5070a2e07e218bc4c702010c2e132831085cf154440042d9836e135a03ac12100ea0a52156c31500da0ab2166c073058f06cc0e042c186c60d9403ac37b00e90afe1c286f68573034436d407b806201ea157c56b0d8611b2047c039011d01fe12b807e855b0fbc3d742ab84ae1ada0bfc1fd02fd002619480088453124c11442a795f208fa14dc03b03660ca40ae8297899a140a148c3810a750a3e00a8418843b0e0c110821c851b057c393428b8446138426381fd0a0e054c0af815a85130af436b4287804a001a076c02501d9072611280cf03910a16105801d05350a06019881e82d708340b5424195b20ca4120427b856e0afc1394279836a15e2132c47f07ea1fba0c2c1910309073619b81cc84bb0d543ab425580460042114c1b3045105ce1c1817284a70f0c09742478032005c42a424595b6063a11ec319062e02c211cc259019e1ada114c227045214c2116c227031e08a62b6846482a3054405741df83be094a080c2230201036e13784a7078e036c08d41f9967e13f428541f3840a09720f4c0350662143c12241e381a607861c0820083b70e9421041d585320a020e9c24703a5064e0c9818483a70a7c11941d1859a045c08e83d30571073619c80b08397088411289d881d307e407441c980720e8a0e0c0cf0fcd03761e280dc820b00dc08241ad81a21ed20d3c06f05b1067613284388337033c3df418f806e1fc20abc021058d0516037852a82830a3c114413d87a20c2a09dc0cf0ec504de06981e88263033c413412381a61b12089c0cf0e6d03f61c680fc81ff07040ed86d10389011e246804681ab066c28f40c986ea010205ec18f017a291c1c18a56817b0e141c38a40817726c411189c4813726f411189ac8133089c553409586d2010203ec07100de299a03ac3af15d9017600c88e2808f0a9c14c8480808312342278455049e107c14181e3091a1154227824f085e11bc0208199090612041ce82b7083e0a0c1db80fb042e14040d340418082011c029c47f07e21fba023c041091a113c23783e70b420e2a020c48d089e1154127841f050610bc2378431019a010403e81cb08e6011c0298341080e0c5c18e87ef08fa044c02e8075052210042d182ad01c2072422386530c7a117c3284075891a10bc227846f0862033422a824f083e0a0c020807d047a011a02ec48d085e113c2378431019a1154127841f050601f40e680b30396109409d83130312026403a823d00b901d652e8a4f12ae149c2808a3080bb02cc02e8967155a2adc0db832d0c5d0176059805d158625c4195809480bb00ec03a896b065201b404b85bf0c9618dc02e862e8133048c49788f5123622fc03ac1b7066218ba029c48d089e1154127841f050610bc2378431019a010403e80470396108c212813b08e602c41ec8099017a0fac1dd8113064201d40cb80f7033a0a1c06480530176026a064c12309560a4420083cb0136168c0d68131055a10241cc85c2817b1234217844f08de10c422a824f083e02c40a2819d06421234217844f08de10c406685f481330e841f6847e80fb0d540f0807d010e032405880af026e00f405a404788aa1234227824f083e01040e58423085e11bc21880cd084a04ec05e809901620f640234099891a10bc227846f0862033422a841f084a04ec211824f0396010405e8341080e1fbc0e6847d016602643a386ef0e4219ec3a780ff08be035204cc1d30282111c2bf847903aa10ec04c8217128d02f6395870b0dba17cc02e8734808f12342278423085e11bc21880cd084a04ec09e872d0bf21d1c3a086ef07360d0c02381d101320abc26780bc827b123422a844f049e072c211842f08de10c40668425027604f40a0c5ed0bee17942ef82e702ae10ec521413d83a605042bf84790aea15541a2813d03ab1b8437486d3072e011c157413d868a10ec04c833304f20bf409e419989060fac2404141868a111a066c34d0616033423f413b891a113c237813b02821d4c23f41418b42122209dc48d089e108c2fa848d08aa113c12781cb085e107c23981cd045a0d041aa81d5076e04ec0a086970cb21a4434e86a507c608e20a0c14107b60f7c32a4141828210dc34c86a90d261a0c2cf82e70581050634486570d021a540cc869e827704ec0a085c483ab08b41a081d5039a123422a844f049e072c20f847309020104089828b04aa0f7414681f3095609ec22f86270d0e10cc344427b88921a8212ac6970d4e1a4434e86a50d460aac1f0823987360ffa116c1d5091a10bc218844f08de0d1a0f9c6ad08be1a320eac48d085e10c422a844f049e107c23f838f0fde0a742038254839b0e8421341cb83e60a8c14b822c80830a64020413d80ea)))) (q (q (q (ReplayFast.packedGroup 6 0xa8c2468982803b0074083806f00d604b44e88a0d03660e0c113808105ae16ca096c0db025a238c03b894a825b0e6c03b893b07d62532083c1bd003b25d400e8ae5126a0cd44c140bf80ce02fc4ee897700720e0c0bc816713c102fe0338095017e01cc0f7807306520f8407181bd082606cc08340bf817e27bc4bc89cd070601944fc822913ed02fe05f83e1043e06f400c841304ee06cc19881078ab2261205fc06f00d609dc1c182b113a2250c46d81b30442041c01e80bf064204b439942b180aa24ec03b88d284ef24d403b88c0843f040c0de898483df06f44bc417986521e6459689e706d20ec402089ea81b303644eb4147806a0cc42b541038832150c1c0879505ae14d204ac09513ca28441c4888105e6040c03981ad1301040e04a8881142228244c081031432051c105836913ca19c41fa88de820726044f9805513a9025604a89e310ee25dc4f3817902060f344ee84b913d505e643b82f3097a14fc11d89e713c2059c4ee833b0436036c4f583f713d1059e02a89ca82070bcc00b83290f1a14e429b89e70a7e2c6c29e854d01a605c408189eb00820da417f82e482070ec45b982dd0605025604a807302f20f8c081840110fd040e039832902e20bcc3c680970a7a0c4c18a85130a9a20041d7810302ce2372081c3af01a20ec4081898682f3019c0b8887f037a21a20b3c68b09921282082c32901c5040e25385411699038e039859b05a60ac204ac095140e21f4017801705e625f40688383028e12f40d683690a7e01ac27688db0042049c0718109020604b417584a30a7e01ac58d88db06be0ebc0b3403f807e004204ac09501b604140bc80d110d225d40d9898505e60e042d983db1305041604a80db020a05e64bf8a1713a605861f58a14820b025406d81610706041444288750452220a082c0db02c20e0c00b82f3028e12f40d683690a7e01ac27681790042049c33880e3041604244eb8105143d05e647288d30452238a0b0c0db07c621a44ba8987036601fc460898507021bb424a4095812a019e03383bf13e1025604a89f113a625fc032819b142d02560b0806510ea25d40a3809513ad05860b08879110a21d40cd886882c30e4c1f1816112f227e44e683eb13ed0586179816100aa051c25e89db06d214fc12c867115fa2c0a0b0c79f0f4625d44c381b304b22c3410f86ed0f1a14f429f85430a262bf459c817903de056413b816087270f8c0d7840305e60e4c4bc88d700d606b21c9c39300aa06b403588d2872725d44608393130d100e42b886907eb01ac0de43f384b206921c9c1b304b20fd20e1c3291002152c56d81c309fa0fc207ec0fd07260fcc08c4343870e089c1a1440190d221d41e68383068612d444243ff82ae028429143fd96ba0272188c035007624ea0e6c1cd06210fe6198806903550fde1c0860087eb01ac2bc43f183662b5a1f5c38704510e6e46988dd11820e041cd43e780760cc40db849487c700bc01c886885b30cc416c43e180761e721efcb2906790f7646c807710f50f6e10d833a80ff0054035807e847b073411e830c87b3253451182a5130d0f4e05b808c879701b4039885a877f033c4bf43b78aca045a185c81b16b60c2a153c019054d0aee12c82ba837f08840df43ab831a2a5a1d2c033075615bc27042bb844200dc15d43a3861600cc2a8831e874311d459c849d02b5026e3fc809b13210e7e00c88d2873b01cc03688e68297052c514439b91ca08a446f41bf819e00dc2338189037d069624981a48733005c00c8860872f0064472438d878604821c5c97d0066033c110823909e627820cac25903290e2600b888085770aec0c4846686cb005c43c4361802e006442e435b802e006443243598032216a1a4c01706910d3600c88f48693006442c43478d16055c1aa8806863f141c28b87f2845b08fc11680848633174c0af815303fa1412121c20d04850be603688b685ef0dcc3384297865a06dc14b881a853f01b40388073117109e6012831e845b0ebc08f811a845700940ec408f81a2023a07ec36101f9036e06d8278831b00943fa4171802e105a094c14904560a7c27b40d586f60a52031c385045a035418c405f8a0206ec138818d003a00f40b8810d00c6017c17c82f7014e045c08e8129068d018e00e817100c50d16194855886870ca40d984f481b30ebc23f407f81b201fa1a0c127078a161c35f835b09410cfe096886e81bb03742c3433984e214042508523077e1d72199c67107f20f020ccc43510820c4c22184d2824b09c428081250d71011e24682710a020664240804706b10c9e22183fc863314cc0c7430b865a2dfa157c329055d059659c847502c90b461c3822709cd07ee5a281fa83ff2c9c0c741f9844613ca0e7c18b015d059611187bd1649019607c8064828300cc0fc406580ca03361e3830b142501963ef806480cf034c193406580ca0c640ff8065019a0f1c06d85f50646019c06984730282237c0d9855911c50506191803b00d613e41f78415098e15ac2b98adb0a2e0e0c191898103660b44220843f15ae05042d781ce819b019406d81c713ba01544bb406584f20ccc0ff803b02ca01ac00c806480cf0c2c4fa406583fe00ec0b287db0bea0d341918279078e0cfc201840507ee033403280d313e9019601d811d00ce095c032894682cb17d41918279038e) (ReplayFast.packedGroup 6 0x24022805d00be0ca40098003000202040cb85f101fe023418982fa810300640018001054501760408095008a0204066805d0f5a27441c5894280bb002404080cd06ba011418e839f025a0172066c3d913b5020600e804500bf004c002800115ca12ec1b281af10a6158a022c00900be0334022893f006a01c40bc407988f617c40cb81a910410116066805f0012007402280758be2065c07f8156808b011403c831102020ca404080cf130a01d409689d682030c4402282aa80f301144a688e5006a0b2c2a980790831033602f80cd012b27e400489f7012a072a066c05f003a03342f8805b053207140ee88230202283a066c05f019a0404083c253001104064a189d1025a2832066c94d11ca276c03481b70382261a03cc0cf130d017e00e80790652017c4fc80cd11ae01dc2f8887903521e3429e847b09ae27da066c9cd00760ca418a806d0f660bcc085887880bf01e400e8009019a0404085805e820317c40cb80d70146055a02fc3e10202002c03a805e8203040444188e300da05c2080c3e106520b0c4ba88c100da0c5a06cc06d012d033619489db0076042c442878d130e150c0678165144501e6004807913de0e344fa4079803a002408583e3019a283c4be80cf00f22742066c10b07c60e3402fc9831442275c067805f143d01e6506805f8442070a022c07105f10026004804500be0072022c0091436002450889f301a600744ea803b0446011400c8162808b00ec00e8079001228441c080d3008a28242808165062e06a42af83010c2d01e60048a110702034c0228a09003a287437b855f13aa00ec0b2405f84d6178450c4045803a04a40048a1b001227cc004801d142204044ea4009803a04a400e8009008a27c402f8067140e25144e98a15036e01c4198822306160a0416a84c480bf071c4f88a15128a0cc450b82c312fd0116004801d008a071c02f801d04ee24fc4bc89ef00e205cc0d583af003209c40b0405f819a00d4069801d00be033400e80790bf60064460407992fa00d4069807100f2106416987ae819b034c00e89350072017e1c188390672051a022c009008a017c49f8331019a235c4bc883b0ed1033649f801907f225e2022c009008a09dc066821f03d1033613b8935019a0b6c170866b12f90336069803512fa01c4040c07908320b4c26f4045820e015406989d90102276a004c01d001203640668167008a27c206cc00901b200720b3c00912fd036650b89f100ce28544bf8039070e1eec0d289d2801300740dd800900be011c4fa405f844a25e2004c1bb003a002401c838302ce14040d4805f065209043b483210922036202fc5010352274411085b305e6017c43e416783760744004c1bb003a002428081a902ce2612004c009037708c40dd89f701a200e417681f100ca27320f8c58903e106ee118801d0722071c06881ba846325e4083c107003904961d78124844b27e41e689ee83e327e44e6822707ed072e4e683e7127d02061c18039010106ee0f38231039600e400e838304022ce423a81f104ae061c0d481bb02ba0b244ec85d113b507b620684050791011623980cf02ea28545038225070e0ca42ae84e700a214f429f82570a9a2bf411d81ed08ca09d42488497090a0ebc1308044843f014412b821e84ef0ca41988942843f033c3b4833f0f4d07460f3823103d20e0c06781d1141e276c194876905a224dc02841d1844a0e4424980bf0e3a095c0e841e994460f34506408181021eea0e1c3870c0206960b2858a82cf25d41a2897c828f051c0b382f91285051e0a3856b0652250a080c03b0201041e4bf83e1020d00264bf8985130e00244be41678d9e01a446d410181a60402083c0d3130a04044ba40bf870e069200ec107017e00742c78a18820f02fc00e8167020e0a1450c4167817e00740838a1906760a5426880e4820f02fc50e89e5003a27cc083894702ce286c504832b04b201444c041678786048450c4107817e041c01d89d4829b033c4c04107821602fc4f2801d143a27cc0a68a0900e60e2444082f3020d05360a6810b04b20e244c0811313a90536035835d11bd041e4c08463019e128a05fc107003a02fc2c789e6817f041c4f58977017e27844f4855d070e124c29f823b08ca089c4e5412d903618ec16c4107803a041c0a6812c82830c54234412d803a059c13b8311020e04b40da83c506ce0dec0f4824104ae1244242412d862201cc49a893f019e0abc1a0831c820f09dc188816700e6007408382c1025a05041b989d68283070c3618140825b0c4403982aa820f09dc188816700e6007410f8105020e05e40da8329025a09641708614825b0ca44c389db025a1f041d782e70a0d0aae03a894884ef059c00e810b04ed0a8e03a88e084ef0f8c03980751306275c1a18a1e843f01cc03a89f5019e260a0f7c1b30c2d05e603a89f482cf007405f897d02ce163c5054167941e27441f58a0c82c3046c09388d6825b00141cb89f913b60aac2504107926a253449f819b127502fe129801c812b03544fa401d812a00744f28a11130206f4037806b128e01dc46f401d803a278c4bf80bf13a60d0c50a40bf92fe281c4e9806502c2285a00ec095017e00744bb803901a20e0c0bc897713c2272c03289eb13d2034401c822707ee02061768588803b007403981bd130a00244c38b8104de)) (q (ReplayFast.packedGroup 6 0xe5411980b7023e15a415084bf127204741e7805e80c700640398025040e05540c4815302be01ec0a58ad1138e03442bb806281bb2484089802500ba081c0a9815f003201ac56389b7006e0372089ca7f004a0174103815302be01ec53d8a89150e268c083c1ff03750376122830880bb0174548807b00ba2aa454e8a9714d6243c1d880730032023c4d8405d80f6017453a80dd159a2afc493825900e6006408989ba81bb2aac48c8025062a037412c83b1032a13a42a7818915fa05fc0aa40dd80f62aea02ec02501ba041c55f805d1591041e03d80dd004a034c0838073037e24cc15d88cc837f01ec03980d3004a00640f483150632154c0ca89c6820f034c01d892103ba2b0206ec03b00f62a2453f8a7b1206034c18a806d0762006457d40bb83e209542d480a50e1101ee03d80f901b9026605d822101310376076807b01ba041c0e8807b01c62a4403d80e3004a2aac55a81b3037d074603d80e3020e00940e88aa300ba2a5a0e8c07b0b0e0dec01281d100ba01cc0f7810b138222d400b831883df161c1bd834112de050449641d195822b1c0d981ef044616cc19882f312d2042c457410780f6163c53a807b0b1e00945358a85150e088c0e880cf1345038e1b98209042e1094229407b81da01ec07181071519072e019802d12c62b944514107804a076401d80e3020e01ec0128a6903f6072c54d41fb80de01ac4b1890d002217d41e381270d95041e03d80e3020e203454e410780f6038c5498a69020e2a320e5c1b3031b063454e410780f6038c012805d153501ee11580ed00f5038605780e10266148a03dc0e300f6299454884c3041206240d1815f02de242444f802d06962a3a03dc07b01c6089403981bd004a01744d7407d80e600ec4b28aa307460c7c16981fa80f7038c03d802500fa041c5728a6b15222a8c55388a5136206cc1c082f3044e16ca03eca8b14ce2a5454b803b0366130c0c681a30fad01ee071822500fa07c40e58a91039611cc4b2890f154e006403d89b081730cc405c407d81c608945458961007601f4114c1b1075508960e58a6a8297054c0a58154843f006400b886283f300b414741f18b521c2438b85e283d301ac00c83ee824b04940bc40e3804a076407181cb8412085c246852c81eb00641d240e381c603d45588ab503962aac02a89b4839706cc01281bf837e26d209bc02d002e13ba07aca7501c7072c0718ac9004a017455f809b07e2141c5a28acb137603d42fa405d80760ca4039831f168a154402e82e881c700940718137158201540f089c2826f034c01d8073159e04dc171810281c7034c01d802503ba038c0f4805503c21f7c46741e181a600ec1d081e081c700ec194807301c60c7c5a2855105d20b542c941e9936e04c449041dd803201ac27741cb804a29fc01d8a8503ba01540e589a483bb034c0e88223150d074601d84670346240c53d80190559073600b835883970e840f14193936a22ac0c98918838f01ac490415181e2054206cc9c101b223320e2c03b006e21120d2c9a91212227c547803701a20054277405f823a017c0594179853e05e44ad419587622bc20c9c015063104ee28385210275058613380ae829706240af840a8137079c04d414580720692097c39d0295049603781608103008426d405782da090a009c013000a2502009c057000a004c4fe4071800a273a009c005139e064c002801313fe02044ef8071003217ec46c4071800a064c00989ff0102277c09789ed01a601944fd832d00e200cc092846c810301940a289fa802727fc0ca812913da072c50281950102000c094801313d9020609489ed01a600cc0e3808111b10656502803313be0cd44f680d3032a096459f85170aa22c740e281cb866e27ea0e3c03300d20c5c50140138032236400983b105c20c1c093805b0a9a095c1be41c581a60ec457882df16e5070e16e8b72836f092436b4193800a2802097c26d0bc1033612f8192817301a401a878d01720ff202bc005038a070c4ef8a03139e0194502803300ae088c4ff81b7019a0dec14a8a0080af273c0328a0513da04bc02b83af04ae27fc22e859715b628041ed8b10838b00140e189df01ba00144fd8a05139e280c0e289ed052e27fa0e2c005038604a44ef41c3800a273c00281c3140a163c50041c394020cd44f6823912f504fe13585e114010316062815680f701bc1c0813f057201ec2c584a9095a118203dc0d1070600d429a807b094615ac1b6836b05e20cbc17a41c187be1e520ddc0d1057d06ae1f68138834b0e1c252858483330cac01a80e282f301a447e417386621e320b3c2f31165051e1e1814682cb008426d898b0ce1058e1b980e882c301cc4044145865a06d40378199031205142938511062613ec193883082bb19c41d483c0829b01ac2c8414782422802000c00113f504b61088556801300244ef410780820dd41bb823d0776073204fc31500da027a080c00513fd03fe09a83c881bf09cc13e8288819b20b40ae4095870a08a2040c1f91405017e1f483c8808b09ac0a4875101be148c1dc84c0800b0074094800181020014000804513e600744ea801900bd020602289f3029a01144ea803b003a27cc0838a09010201b402fc05f11bd020602289f30076007418b8a1a80bf214c4c0405d85a6164a022c009008a037400e4045803a) (ReplayFast.packedGroup 6 0x23c4fe807f01a225ea03fc003012e27b40098a010676082c085810110f600b403f80c511b1023e001809713da000c009808f14010396009801700320f7206cc1270042042c0b140c58042049c0db83c0815b028406182cf0231026610582f6812b0254101810d0781025e0018004812b07cc093819d015e03dc062408f86e6082c072810b046a114a03ec47f053a0e3a03dc19100f606140c181b901de07541d6821480f7083c0b6814e80df09ac0a4825b07c901a6135811a807700ec2cc405d84b2016602c84b10b21015618a8096801b0bcc0e4400381da000c4198003004a1bfc02e800302160094006895f14ca052c10b8a90801b000c006810b00d2049402e80250076038c02a807d14d501a6006805d071a2a44001800d071a042c02e89b112ca2a8c1528aa680bb0174383800280bb000c085800d01c601bc02e882f00ba04c44d1405d80ba00340718a7480bb000c085800d01c601740bc803b004a268c48180cf02760064263405d81760094001800d15ca0e34037805d004a000c572895911f601a407a899c80bb00341c6805d004a000c572806f800601ec049818901320fec4b78939033625ca02ec003004a2b940374003804a0764006827900062a440068279000601ec5358aa9154626c41f58aa6800700940ec800d00f609e4001805f00c60f0c04c8131136a01ec4d189c7136e271414d89c0800700940068011004e09e4047805d00f6009404a80cf0006033c056831900e6071a056c89d120629ec54382f300da0e1c251409590e223344db82f3062a0362047c253001901765558a7500e6064a001c00306b60aec0e6405594ce08a44b0400d845601540568055001a0094003872702be2ac40b389bb0d1e2b2a006c00d00aa01740128007136a01ec55d8ab9012a2ad2006c00d00aa0094008802700ba001c103872702aa057c0c480bb011e03441c18201167207a40ac892c811f23341a589c080bb009402a800700ba29d40128ae5004a001c44e8a8713460a34392405d80aa02b402e406f92ba2a1454382a513450176012803e80ab00940478ae500aa01745348025039601bc4b1405d811e0094572805d011e212402a807b12da2b3411c89ba80bb023c424805c81eb033c11080f4811f01540478a8d114626b454e820902be1c9454f406f80de06c40c6408f80aa01ec083808f156626cc0cd8aae811f0034012807b0226130c10482170312057c05d821f0076023c0d9834b10520442047c925011e26e2089c07b004a2b3412c8113019e26ea089c51d1591041e02a8a7311360bcc4d08a7f0412057c3478a8080bb29fc02ac11300ba0824006805502de085c394820902be130c0c480250022009c08e810701a20e0c1008b3903d2063c488411d804a004401388c7069626ba02ac05d041205bc006811300ba085c394805501a6130c0c4807b004a091c0088027023a034c0f0828b00d6232208ec9c9119e09640a6411380ba08240af8113133605bc44a8a6d0e4a2992089c209001a009402a816f10da269401683a103c62672047c06b0631017602e800d011e26c4089806b0176243a089c1bd1521041e484806b0349023e02e800d011e02ec006408f80aa034c0128011004e23340ee89c080bb29ac006805513450036012805d000e017426181a3001a0174104815f09860624089808f121a2a342088a9a811f01740068113020e023c261818900e609640be851115b608240af8217108e087c08e8863005a056c494411d842e211c02b84c3031201cc0be851708b2009418a80848227003402e810711fe01b4104815f14d200642e989a0811f01ec006810700ba08240af8a8312562a8403980190ba626fa006c107022601cc02e8217108e130c0c4800d076204741b0812b1212023c463412b908e0d841d8807300ae009408fc315047e152426e8085810a047c36b411d876201cc12c80d309d205f428b8b1d0385003602e820902be044c2618189042e211c03d800d1226229c016834b1549003603d805d042e211c1ad8107022601cc012831910e6234418a80d309860624039802d03f21644006855304ae1374116411380ba085c423810702260ec408e88f906c22254036823f005a154c20c80d113350476083805d042e211c089820902be047403683cb11f60bcc10e88c4823b085c42383b1039a034c012811d10b600b41458904823b08fc2a981f907de225a089c20902be01ec4838a6f06b601b42e989a6820f01740838113123e08240af84c30312085c42388ad005a0d2c55e4113820e017410484c3042e211c1cc8113023a242c450806b15160bcc0d689aa823b0e640af818904b2034c08e859100d6218448a82f3043a232a08ec03b005a22a2089c217108e01ec0128923153222c403580d3026e2b12083ca7914ce017410b8847113208240af8a71133e0bcc10e40dd840e1ca2031c12702ee128202fc0250426067c0aa405d80ae017439482130c3605a405781a3012601ec012805f0256049c0998119079210141bc857a80bf024c1a3405d80ba044c02f8927004a081c0aa818902a6057c55884111591017e012805d040e054c0af807b01ba017c4998931020e233202fc11301ba01cc012805d040e05540c4815302be01ec00c831500c60ec40ca84e90a9615242a9825715b6137428c81f501060214265821b03a6))) (q (q (ReplayFast.packedGroup 6 0x361b4818903fa004c03b80b5004e003408b806f00fe17f4503400d801a0204033c09713bd00362b1800d00e6019c2c8408180fe1d342fe851501362bf40f5406f94ce29e4538812314f901a6010812700d1013e0938021009e10341e783d100d30204045804b024e00842bd404f801e016c159806904d2148c154871b056a0acc01f803d00520864199400f807e016c15a8029024e008406b85e3063616a41da83bd0116003c1a7804f016202041e0837516d1016e02d803f002501a600d803d00520f24031405b824e016c08c8021003601dc014852301be0f1c01e803f00e9016e03b8127004201a402d808280d304d401e807700d20dfc093802100de026405880c306f2022c2268351011d01d6038800102020014004897b13da0394166406f80de00fc014807700d20dfc1418127004203dc064824f02ca0e9c03a808380be022a03ac42b085101be09a803d005201a4141801b00c60f2406b80ab0b5101a603b801b0052049c01086710782057403483770dae08d415e812d04e6148c0488135047901a603b803d024e0084034805b066501a60108127011619c401e815d06f20f3c08c805f8142035a01fc1270042020c01f81190266017c079820d024a0f0202fc03f094200840938083023204cc00d80770052037c131803d0d161514261805b015e0834199403f810601dc01e8127004200fc20281a300d21a2a01fc03f010601bc06080bb00ee00f401083d1045e0f2402f824b01c101be093802103460222034c05b0dca15ea01fc1a30d15006e2fd801b010200fc1ea81970d1500fe01f801b010201d4048826704be0f0401e81270042065c0ab8545015e17c410880a706f207b408c401b807e00f40468077003601840868339019a01a4037408d832e0232048c03d0942148c1e780fe811f0d4c214408d82ae1a2c2f8825d0146035a02dc40d07aa15ea01fc5e300b617c4291818106361a2a01ec021024e004401e837106de00fc056808b011a04d407d408d8042049c008803d06e20dbc01f80ad0116022457280290a461afc08c813d0166060414c80de807f00f41b78371004200440148127068200fc046808f0116013c06383c101620a0c1dc819700c5023e01e808d06de02440cb83410052023c13f81d6811f023c250409186de049c08c808f877203ea046c03d06de0dc4093804501620ee40464083906600fa034c18b02c101160ab83550d1500f60148045010600f4040829502420ecc3a9404581d619c4040824d00420044093806902ae1a2c02283550232076c1b1400d944e28944c48a31001a221a034c021024e01a4074403f804200fa034c5a1005219c41418063077202040108011024e013c08780fb011500a6093802904d601a429183ed030e035c054875c805300a406e81e7011e045c03f89e0811f049c01085a90636035c04580a5069e023a022c1270042055c03080a101222d8415b87b680530254014820b004500a601481e700fe0bf40228095041603744f34099804204e403b857a812b07dc1e082490ce20ea404a8b6080df049c01084a10a460fb41e4840d079e0f44040808b009e15ea022c127028609ac034852307da0f241e783d10ce21a2c102818b00dd00a606e802903ce01fc04c89e68053049c0ce80d700520112046c0fd06cd020e3388081049a035c06c816516d209f41ff406182ae012e027801a807b05940938671056609f408a402983e61d441358203039e0ffa011ca5b13ae046c51780d10046045c52280bb11e601ac07c8a55037a2652011c11b145e01cc01488910046031452240238052224400b8313062a23cc011861b034602340af80b7148a0ca4179802f00961e32014c029007a0c4c18a823711e500f65228329005200f400f811b145e01cc182854909ba05bc0498833031223cc00c8083016e0184177805500722652014c0291122027441988f2813b00a444880f5023628bc18a841b0a4d00a607a832d023628bc0da80730052291405c817305e60314479853d034e0c4c0118b5703120f4c04e40d181a229540818253022d040e08d8a2f00e6291409580f5020605c408588908207265406780ed14790346530812b01ea0344531811b145e26541c283f3021628f452288910f4a0374479801500d6040a068c0d1132904ae08d8a2f14c62914198812b083a2982095c11b145e095c12c858d1479046e11589d6822f274406aca4d022e292c42480d5147d045e4e880e31499035606a89d1149a0094528888d002e1b6440684c3000e28a40c48a3704b2034c2c8882f025d03564e88a4d01aa045c2c78a4a822f116c44682f3002e1b640768a3701a610644068209042e04bc0af862b078103562a1888d01aa292c17984bd131d03562a1888d05e61b6406a82ea822b046c0d5811680b7045402d40f5826203d4095894e81eb079c07a412b850e004a07ac95701ea04ec09840f5929e219c00b812b12a6034c4a880f505220bcc29c853f0026136458d8131004a082410b833d02be0da4363413b9092004a09bc06d054d04c64aa8003129104ae4aa80e3002503d601780f4824b09341288152823b000c03240f181e2024a089c003000a03bc0018047140104460018012820f079c03f40f580522542077c00313bd031619482f3005e1eca018c03500622632047c30f0e2a0c3203fc0970006) (ReplayFast.packedGroup 6 0x5c00780d3001a006c443802f05e60704518401d80ba017a009c05f0006004c00dc00d0032025c4e5400f8006002400740198006006a007c0291449002600880250011003600789cf001e00340008a04801b003c00f8011001e003400c801d13be00844fe83b100fe034c09b4021801e00ac4fd401991b2003e019800f000623aa007c0210062000c00c800e8043000c000800b0006008408b802d00460c5401883b104b21faa019c003007500c600e80308043007401080318006289a010c02d00060082016c011007d00ae015801100fe000c19b89fc805703bc00ec00d003a013c001813f13d90076008801d0081007e01b897a803b034c027800302ea007408988d91406281425b809e803b0074027800313f500760278003066d006e0b78209004500661438022802f0044515800313c6004600e80108027005c44340118032000c0098011020e277a00cc01101da273a00ac0030095004600880130092014c4e640118036004400a8019023a000c00989df140a011c080401980ca005600a80610026006451680150032004400d803d002628c42de82c28033003400d80150072004402d801900d600f412c8325064600b4028834c803323c401e8259017e23d200ac011006a004400d801511d600640098a27003e0964035805b098e1484036401f81f2292200ac01b006200ac085888a8023006c00e80670066045c4e78069002a009c015884f00210056475805b002a222c00f801900e60004022401591d601cc02d8015098e1484000800b04b201b62c28a4680d3007401d8033800600740728003003a019c4fd8073003600cc0804067803a004c513801301dd007600e80658006018200ec0230026007202ec0030045011602e800a805b009402e401b803600b4022897c805b0e340168022803b038c00e403d81f2002a00dc0650006004c4c48413007a016c4c9801b02090196030803d807a263202dc05b019e038c001899480b7016c030c0130039006e013801b003e0042018c031038a03d202fc067139500b600189828027013c0018005001a013c00188d90026042c0d7887b005a017c0278003025227b40ba8113140a1624500829514060dec11186010201017e030806d0252013c001805f098d01860308063812e013a030c04f000627ec0278003028d017e4f6805b819e25ea02cc0d30a490156000800a80a7038c011404f845601c2019c2c700fd00c60198030808f066c03f404580060352005c9db00460114023811714be002c524404794be008c4ed80bb11ee29240278a33008e038c52c404f832201ec0c180f5035202e2023c9db149202ec47b806b037a2662005c00b146601cc179802f00aa23dc4ed882f0045002e52f804700160bcc01780c506520154189878d11ee01e429e404794be05c403688f701d6276a022c849112501064fe803f8006290201ec00312f500ee522882f139d00d605d89ce800300040118001007600d42fa83c704c900ee000803d00760f1c2fa8265147900ee0008023007a000401d8047144900ee01e8001008a045c292803d000200344748019007606644a78a3b000200f400688e9062a01b400c803b065205c426f8889007e11ac0204045800201140278001007a28e2027c001006a03e41e385f504ca295201dc001007500fe01e8001007e2732000c1110216000c032803d000a000408089ed10f6005c08982cd12f50126001807f13b900ee01e803b146900d6006804f007e20d4097811700a603d401d80350032016c18a80490aa6016420c405b8076161c1bd814080b3033c069899080a7013c01f8835025e045c029835701a60c54011848d0986082410b81a108a2077c03e83af017a0a4a029c03b062a00640228a530b26152426e8041018a223a020c02502d6024c0788041031204cc1db404f88e60f5c01f8835025e00ec0de88c28097008c4248348807f001401dc9cf007600fc475403b808a290406989cf004611cc025803b022d012e2468a41062a203410482170986289c22881a103be01f41d780bd096501161e2858700a6008a020c26304d2054201ec26f0b1a12e40a181e713ae01fc4f3403b949217d41e38265148900860068b31004a23ac013801900d6008452480db0fb60f1c51a80d30046130c02c842d02f5008600688eb00d600645988027004a008451a8029800e008a010c0d300b9006e01d80390a51003e03f8a34801b00a400d800d02ae0114007804b007a0f0402080610a4609ec0658021056a01ba010c03d001a0f040308127008200a400d800f0a46008406f403d8052006c027800d008a012c34583d1016200fc1de803d00e9012e0ae804b009f003c00d8029094209f4031404b807a0034007868b063607b2007c03f007a003c1e3801b005201d2007c1270232003c020c00d008a1a2c0ab8671078205741ea8061016204d406582c516c1003e2508263007e00a4007804b00820592025c4a104d2098c0938119001a055c01f8029009602bc10c81e51081012e006868b07aa00f410887b706f1003e0938119001a017c0ab400d803600a402d82b3001a12841348062801b00fc02d804f07da0fa42918299001a021c0598012801b016c02783ed0a460a6412b83e9080a101c1d7800f007e006c09382b5007a00a4010808b00d200341e0806f00961b32037c07716c1)) (q (ReplayFast.packedGroup 3 0xc08b8015000200240698003022e002c12c800e802b002403980030002002c1d88287004a20bc261821700ae23a40c4811e801f003c2e7874c8027000c011882f002900360028013017600540018023050e000c011800d002e0044004801b001a000c5988027017a080423a841900d623a447a88151185006e0018058802f0024008800314ae0094104800702de28e4447825905e605144c84013800a000c02a400f801201cc28b8551163a070c0214005800a0032004c00900c60032004c0170012003400d805f0006004c00e888705e600bc104821702be003c1b480e70212013426c8539052228c2007c05f0006) (ReplayFast.packedGroup 1 0xa003400480110026000c08b8073004600640078025105e130c10b8057000e23bc0c48a39062a0004005825902fa145c22c8084801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17874 : (runProg 6 (evenMask 217) (s17874,get4 s17874 0) p17874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h98 h115 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have good : Claims4 f s17874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6468,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z7536 u18 18) u58 58) u99 99),(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,(R u48 Z2471 48),Z4909⟩,⟨⟨Z267,(R (R Z6802 u18 18) u119 119),Z267,Z267⟩,⟨(R u96 Z1549 96),(R Z7671 u123 123),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z3153 u117 117) u121 121),Z5333⟩,⟨⟨Z533,(R Z6978 u119 119),Z533,Z533⟩,Z1886,Z3500,Z5674⟩,⟨⟨Z1070,(R (R (R Z7316 u18 18) u75 75) u119 119),Z1070,Z1070⟩,Z2203,Z3832,(R Z6094 u123 123)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z6528 u123 123),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1374,(R (R Z7565 u18 18) u58 58),Z1374,Z1374⟩,(R u116 (R u115 Z2661 115) 116),Z5066⟩,⟨⟨Z331,Z6831,Z331,Z331⟩,⟨(R u96 Z1604 96),Z7717,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z3259 u119 119) u123 123),Z5402⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R Z7013 u58 58),(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R Z1972 u98 98),Z3560,Z5703⟩,⟨⟨(R u118 Z1139 118),(R Z7336 u75 75),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u48 Z2261 48),Z3875,(R (R Z6238 u18 18) u75 75)⟩⟩,⟨⟨⟨Z141,(R Z6644 u58 58),Z141,Z141⟩,⟨(R u32 Z1431 32),(R (R Z7598 u83 83) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R (R Z2813 u51 51) u53 53),Z5148⟩,⟨⟨Z382,(R (R Z6918 u18 18) u75 75),Z382,Z382⟩,⟨(R u96 Z1650 96),(R (R Z7812 u58 58) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3323,Z5529⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7086 u18 18) u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2030,Z3649,Z5848⟩,⟨⟨(R (R Z1197 u83 83) u119 119),(R (R (R Z7392 u58 58) u75 75) u119 119),(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,Z2338,Z4762,(R Z6292 u75 75)⟩⟩,⟨⟨⟨Z190,Z6723,Z190,Z190⟩,⟨Z1501,(R (R (R Z7630 u58 58) u83 83) u123 123),Z1501,Z1501⟩,(R (R Z3020 u51 51) u57 57),Z5227⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R Z6956 u18 18) u58 58),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u50 (R u34 Z1731 34) 50),Z3380,Z5570⟩,⟨⟨Z995,Z7120,Z995,Z995⟩,Z2110,Z3716,(R Z6014 u119 119)⟩,⟨⟨(R u96 Z1241 96),(R Z7504 u18 18),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2409 48),Z4840,(R Z6418 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6484 u58 58),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1342,(R (R Z7542 u18 18) u119 119),Z1342,Z1342⟩,(R u112 Z2475 112),Z4928⟩,⟨⟨(R Z294 u69 69),(R Z6807 u83 83),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1575 32),(R Z7686 u58 58),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z3182 u54 54),Z5356⟩,⟨⟨Z565,(R Z6983 u99 99),Z565,Z565⟩,(R (R Z1897 u33 33) u53 53),Z3506,Z5684⟩,⟨⟨Z1095,(R (R Z7320 u75 75) u83 83),Z1095,Z1095⟩,Z2214,Z3856,Z6122⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6574 u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1385,(R Z7570 u83 83),Z1385,Z1385⟩,(R u116 (R Z2680 u114 114) 116),Z5087⟩,⟨⟨Z343,(R Z6848 u99 99),Z343,Z343⟩,⟨(R u96 Z1608 96),(R Z7731 u58 58),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 (R u32 Z3274 32) 48),Z5413⟩,⟨⟨(R u77 (R u74 Z704 74) 77),(R Z7020 u123 123),(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,Z1989,Z3575,Z5731⟩,⟨⟨Z1148,(R (R Z7344 u75 75) u99 99),Z1148,Z1148⟩,(R u112 Z2281 112),Z3881,(R Z6246 u75 75)⟩⟩,⟨⟨⟨Z161,(R (R Z6692 u58 58) u119 119),Z161,Z161⟩,⟨(R u96 Z1445 96),(R (R Z7604 u83 83) u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u118 (R u116 Z2878 116) 118),Z5166⟩,⟨⟨Z403,(R (R Z6923 u75 75) u99 99),Z403,Z403⟩,⟨(R u96 Z1654 96),(R (R Z7827 u58 58) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3327,Z5538⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7092 u18 18) u58 58),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2048 48),Z3661,Z5859⟩,⟨⟨Z1201,(R (R Z7397 u75 75) u123 123),Z1201,Z1201⟩,Z2342,Z4774,(R Z6358 u18 18)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6765 u18 18) u75 75),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u77 Z1508 77),Z7636,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R Z3075 u58 58),Z5252⟩,⟨⟨(R u74 (R Z510 u73 73) 74),(R Z6960 u83 83),(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R (R Z1788 u33 33) u51 51),Z3399,Z5575⟩,⟨⟨(R u116 Z1028 116),(R Z7149 u58 58),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2136,Z3763,(R Z6038 u75 75)⟩,⟨⟨Z1255,(R (R Z7510 u18 18) u123 123),Z1255,Z1255⟩,(R u112 Z2429 112),Z4859,(R (R Z6434 u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z6492,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u74 Z1349 74),(R (R Z7548 u18 18) u119 119),(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2480 112),Z5001⟩,⟨⟨(R Z298 u69 69),(R (R Z6815 u58 58) u83 83),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1580 32),(R (R Z7702 u58 58) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z3211,Z5376⟩,⟨⟨(R Z616 u75 75),(R Z6990 u123 123),(R Z616 u75 75),(R Z616 u75 75)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3519,Z5691⟩,⟨⟨(R u118 Z1128 118),(R (R Z7325 u75 75) u83 83),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R (R (R Z2239 u75 75) u99 99) u123 123),Z3861,Z6138⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6594 u99 99) u123 123),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u123 123),(R (R Z7576 u83 83) u123 123),(R (R (R Z1410 u75 75) u83 83) u123 123),(R (R (R Z1410 u75 75) u83 83) u123 123)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z5108⟩,⟨⟨(R Z348 u69 69),Z6862,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1642 32),(R (R Z7779 u58 58) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 (R u96 Z3300 96) 112),Z5425⟩,⟨⟨Z749,(R (R Z7034 u58 58) u123 123),Z749,Z749⟩,Z1996,Z3616,Z5824⟩,⟨⟨Z1160,(R (R Z7350 u58 58) u75 75),Z1160,Z1160⟩,Z2312,Z3885,(R Z6262 u75 75)⟩⟩,⟨⟨⟨Z173,(R Z6708 u58 58),Z173,Z173⟩,⟨(R u96 Z1456 96),(R Z7611 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2994 u114 114) u121 121),Z5179⟩,⟨⟨(R u1 Z421 1),(R Z6931 u75 75),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1658 96),(R (R Z7852 u58 58) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3335,Z5543⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R Z7098 u83 83) u99 99),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 Z2067 112),Z3668,Z5872⟩,⟨⟨(R u32 Z1218 32),(R (R Z7493 u18 18) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2376 112),Z4799,(R (R Z6390 u18 18) u58 58)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6776 u58 58) u75 75),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u77 Z1512 77),(R Z7652 u99 99),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R Z3101 u123 123),Z5289⟩,⟨⟨Z518,(R (R Z6967 u83 83) u119 119),Z518,Z518⟩,(R u34 Z1819 34),Z3434,Z5583⟩,⟨⟨(R u116 Z1035 116),(R (R Z7168 u119 119) u123 123),(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u74 Z2169 74),Z3824,Z6054⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z7515 u18 18),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2433 112),Z4880,(R (R Z6442 u83 83) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z6506,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1355,(R (R (R Z7561 u18 18) u58 58) u119 119),Z1355,Z1355⟩,(R u112 Z2484 112),Z5058⟩,⟨⟨Z310,Z6821,Z310,Z310⟩,⟨(R u96 Z1600 96),Z7711,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3234,Z5395⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z7006 u58 58) u99 99),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,(R u118 Z1958 118),Z3525,Z5695⟩,⟨⟨Z1133,(R (R Z7331 u75 75) u83 83),Z1133,Z1133⟩,(R u48 Z2247 48),Z3868,(R Z6162 u123 123)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6616 u119 119),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1418 32),(R Z7581 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2796,Z5131⟩,⟨⟨Z354,Z6889,Z354,Z354⟩,⟨(R u96 Z1646 96),(R (R (R Z7794 u58 58) u99 99) u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z3317,Z5521⟩,⟨⟨(R Z775 u75 75),(R (R Z7065 u58 58) u75 75),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2018,Z3642,Z5836⟩,⟨⟨Z1177,(R (R Z7379 u75 75) u119 119),Z1177,Z1177⟩,(R u77 Z2334 77),Z4751,(R (R Z6282 u58 58) u75 75)⟩⟩,⟨⟨⟨Z179,(R Z6718 u83 83),Z179,Z179⟩,⟨Z1484,(R Z7617 u83 83),Z1484,Z1484⟩,Z3005,Z5202⟩,⟨⟨(R u74 Z501 74),(R (R Z6950 u18 18) u99 99),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u34 Z1727 34),Z3351,Z5561⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7109 u99 99),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R (R Z2104 u33 33) u57 57),Z3701,(R Z5968 u75 75)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7499 u18 18) u83 83) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2401,Z4817,(R Z6406 u83 83)⟩⟩,⟨⟨⟨Z256,(R Z6795 u18 18),Z256,Z256⟩,⟨(R u32 Z1532 32),Z7660,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z3115,Z5296⟩,⟨⟨Z524,Z6971,Z524,Z524⟩,(R u116 Z1864 116),Z3456,Z5651⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z7309 u18 18) u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R Z2183 u98 98),Z3828,Z6074⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7521 u18 18),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,(R u112 Z2437 112),Z4899,(R Z6460 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6478 u119 119),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1336 74),(R (R (R Z7537 u18 18) u99 99) u123 123),(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u112 Z2472 112),Z4912⟩,⟨⟨Z270,(R (R Z6804 u18 18) u123 123),Z270,Z270⟩,⟨(R u96 Z1556 96),Z7672,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z3156 u117 117) u121 121),Z5338⟩,⟨⟨Z534,(R Z6979 u58 58),Z534,Z534⟩,(R (R Z1892 u33 33) u53 53),Z3501,Z5680⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z7317 u18 18) u58 58) u75 75),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z2204,Z3852,(R Z6114 u18 18)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6532,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1375,(R (R Z7566 u18 18) u123 123),Z1375,Z1375⟩,(R u116 (R u115 Z2662 115) 116),Z5067⟩,⟨⟨Z332,Z6832,Z332,Z332⟩,⟨(R u96 Z1605 96),(R (R Z7727 u58 58) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z3260 u123 123),Z5404⟩,⟨⟨(R Z695 u13 13),Z7015,(R Z695 u13 13),(R Z695 u13 13)⟩,Z1977,Z3561,Z5704⟩,⟨⟨(R u118 Z1140 118),(R (R Z7340 u58 58) u75 75),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u112 Z2269 112),Z3877,(R (R Z6239 u18 18) u75 75)⟩⟩,⟨⟨⟨Z158,(R Z6646 u123 123),Z158,Z158⟩,⟨(R u32 Z1432 32),(R (R (R Z7601 u83 83) u99 99) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2840,Z5151⟩,⟨⟨Z383,(R (R Z6919 u75 75) u83 83),Z383,Z383⟩,⟨(R u96 Z1651 96),(R (R Z7813 u119 119) u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3324,Z5531⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7087 u18 18),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2035 48),Z3651,Z5849⟩,⟨⟨(R Z1198 u119 119),(R (R (R Z7393 u75 75) u119 119) u123 123),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R u77 Z2339 77),Z4764,(R (R Z6350 u18 18) u83 83)⟩⟩,⟨⟨⟨Z191,Z6724,Z191,Z191⟩,⟨(R u77 Z1502 77),(R (R Z7631 u58 58) u83 83),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R (R Z3023 u51 51) u57 57),Z5248⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R Z6957 u18 18) u123 123),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u50 (R u34 Z1732 34) 50),Z3385,Z5571⟩,⟨⟨Z997,Z7121,Z997,Z997⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3735,(R Z6016 u119 119)⟩,⟨⟨(R u96 Z1242 96),(R Z7505 u18 18),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2410 48),Z4843,(R Z6420 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6486 u123 123),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u74 Z1343 74),(R (R Z7543 u18 18) u58 58),(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2476 112),Z4971⟩,⟨⟨(R Z295 u69 69),(R (R Z6809 u83 83) u99 99),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1577 32),(R Z7697 u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R (R Z3184 u54 54) u58 58),Z5357⟩,⟨⟨(R Z591 u10 10),Z6984,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1899,Z3510,Z5685⟩,⟨⟨Z1124,(R (R Z7321 u75 75) u83 83),Z1124,Z1124⟩,(R (R Z2236 u99 99) u123 123),Z3857,Z6126⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6586 u99 99) u119 119),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1407 u75 75) u83 83),(R Z7571 u83 83),(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,(R u118 Z2776 118),Z5092⟩,⟨⟨Z344,(R (R Z6853 u58 58) u99 99),Z344,Z344⟩,⟨(R u32 Z1630 32),(R (R Z7773 u58 58) u99 99),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u48 (R u32 Z3280 32) 48),Z5414⟩,⟨⟨(R u74 Z715 74),Z7021,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1990,Z3595,Z5766⟩,⟨⟨Z1149,(R Z7345 u75 75),Z1149,Z1149⟩,(R u112 Z2286 112),Z3882,(R Z6248 u75 75)⟩⟩,⟨⟨⟨Z164,(R (R Z6696 u119 119) u123 123),Z164,Z164⟩,⟨(R u96 Z1450 96),(R Z7605 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u118 (R u116 Z2879 116) 118),Z5168⟩,⟨⟨Z404,(R Z6924 u75 75),Z404,Z404⟩,⟨(R u96 Z1655 96),(R (R Z7830 u58 58) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3328,Z5539⟩,⟨⟨Z920,(R (R Z7093 u18 18) u123 123),Z920,Z920⟩,(R u48 Z2050 48),Z3663,Z5862⟩,⟨⟨(R u32 Z1206 32),(R (R Z7489 u18 18) u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2360 48),Z4775,(R Z6370 u18 18)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6766 u75 75) u83 83),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u77 Z1509 77),(R Z7640 u58 58),(R u77 Z1509 77),(R u77 Z1509 77)⟩,(R Z3077 u52 52),Z5269⟩,⟨⟨Z513,(R (R Z6962 u83 83) u99 99),Z513,Z513⟩,(R (R Z1789 u33 33) u51 51),Z3424,Z5576⟩,⟨⟨Z1029,(R Z7150 u123 123),Z1029,Z1029⟩,(R u34 Z2138 34),Z3820,(R Z6046 u18 18)⟩,⟨⟨(R (R Z1276 u17 17) u57 57),(R Z7511 u18 18),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,(R u112 Z2430 112),Z4860,(R (R Z6436 u83 83) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6498 u99 99),Z35,Z35⟩,⟨(R u74 Z1350 74),(R (R Z7549 u18 18) u58 58),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2481 112),Z5015⟩,⟨⟨Z300,(R Z6817 u83 83),Z300,Z300⟩,⟨(R u32 Z1581 32),Z7705,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3222,Z5380⟩,⟨⟨(R u77 Z654 77),Z6991,(R u77 Z654 77),(R u77 Z654 77)⟩,Z1924,Z3521,Z5692⟩,⟨⟨Z1129,(R (R (R Z7328 u75 75) u83 83) u119 119),Z1129,Z1129⟩,(R (R (R Z2240 u75 75) u99 99) u123 123),Z3863,(R Z6154 u119 119)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6596 u99 99) u123 123),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R Z7577 u83 83),(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z5109⟩,⟨⟨(R Z350 u69 69),(R Z6866 u58 58),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1643 96),(R Z7781 u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 (R u96 Z3306 96) 112),Z5464⟩,⟨⟨(R u77 Z764 77),(R Z7035 u58 58),(R u77 Z764 77),(R u77 Z764 77)⟩,Z2001,Z3617,Z5827⟩,⟨⟨Z1161,(R (R Z7363 u75 75) u99 99),Z1161,Z1161⟩,(R Z2319 u13 13),Z3886,(R Z6266 u75 75)⟩⟩,⟨⟨⟨Z174,(R Z6712 u123 123),Z174,Z174⟩,⟨(R u96 Z1457 96),(R (R Z7614 u83 83) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R Z2996 u114 114) u121 121),Z5189⟩,⟨⟨(R u1 Z426 1),(R (R Z6946 u18 18) u83 83),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u50 (R u34 Z1724 34) 50),Z3337,Z5549⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R Z7100 u83 83),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 Z2070 112),Z3670,(R Z5938 u119 119)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7494 u18 18) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2378 112),Z4803,(R (R Z6392 u18 18) u58 58)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6778 u75 75),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1514,(R Z7653 u99 99),Z1514,Z1514⟩,Z3105,Z5291⟩,⟨⟨Z519,(R (R Z6968 u58 58) u83 83),Z519,Z519⟩,(R u34 Z1822 34),Z3436,Z5585⟩,⟨⟨(R Z1036 u83 83),(R Z7171 u58 58),(R Z1036 u83 83),(R Z1036 u83 83)⟩,(R u74 Z2172 74),Z3825,Z6058⟩,⟨⟨Z1281,(R (R Z7518 u18 18) u119 119),Z1281,Z1281⟩,(R u112 Z2434 112),Z4881,(R (R Z6444 u83 83) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6520 u119 119),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,(R (R (R Z7562 u18 18) u119 119) u123 123),Z1360,Z1360⟩,(R u112 Z2485 112),Z5061⟩,⟨⟨Z320,Z6822,Z320,Z320⟩,⟨(R u96 Z1601 96),(R Z7714 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3235,Z5396⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R (R Z7007 u99 99) u123 123),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,(R u118 Z1960 118),Z3555,Z5696⟩,⟨⟨(R u118 Z1134 118),(R Z7332 u75 75),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u48 Z2253 48),Z3869,(R Z6164 u123 123)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6624 u123 123),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1420 32),(R (R Z7584 u83 83) u119 119),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2797,Z5132⟩,⟨⟨Z377,Z6893,Z377,Z377⟩,⟨(R u96 Z1647 96),(R (R Z7795 u58 58) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3319,Z5524⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7082 u18 18) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z2024 u99 99) u119 119),Z3644,Z5837⟩,⟨⟨Z1188,(R (R Z7380 u58 58) u75 75),Z1188,Z1188⟩,Z2335,Z4754,(R (R Z6284 u58 58) u75 75)⟩⟩,⟨⟨⟨Z185,Z6719,Z185,Z185⟩,⟨(R Z1490 u13 13),(R (R (R Z7627 u58 58) u83 83) u119 119),(R Z1490 u13 13),(R Z1490 u13 13)⟩,Z3006,Z5206⟩,⟨⟨(R u74 Z502 74),(R Z6951 u18 18),(R u74 Z502 74),(R u74 Z502 74)⟩,(R u50 (R u34 Z1728 34) 50),Z3359,Z5563⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z7110,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R (R Z2107 u33 33) u57 57),Z3703,(R Z5978 u83 83)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7500 u18 18) u83 83),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2406 48),Z4818,(R Z6408 u83 83)⟩⟩,⟨⟨⟨Z261,(R (R Z6797 u18 18) u99 99),Z261,Z261⟩,⟨(R u32 Z1535 32),(R Z7664 u58 58),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z3131 u53 53) u57 57),Z5308⟩,⟨⟨Z528,(R Z6973 u99 99),Z528,Z528⟩,(R (R Z1866 u98 98) u99 99),Z3460,Z5657⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R (R Z7311 u18 18) u75 75) u99 99),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,Z2189,Z3829,Z6076⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z7531 u18 18) u99 99),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R u48 Z2460 48),Z4900,Z6462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6480 u119 119),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u74 Z1339 74),(R (R Z7538 u18 18) u99 99),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R u112 Z2473 112),Z4915⟩,⟨⟨Z272,(R Z6805 u18 18),Z272,Z272⟩,⟨(R u96 Z1558 96),(R (R Z7682 u58 58) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z3157 u117 117) u121 121),Z5339⟩,⟨⟨Z536,(R Z6980 u123 123),Z536,Z536⟩,(R (R Z1894 u33 33) u53 53),Z3503,Z5681⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z7318 u18 18) u75 75) u123 123),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,Z2205,Z3854,(R Z6118 u83 83)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z6570 u99 99),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1376,(R Z7567 u83 83),Z1376,Z1376⟩,(R u116 (R u115 Z2663 115) 116),Z5072⟩,⟨⟨Z333,(R Z6836 u58 58),Z333,Z333⟩,⟨(R u96 Z1606 96),(R Z7729 u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3262 u119 119) u123 123),Z5406⟩,⟨⟨(R Z697 u10 10),(R Z7018 u119 119),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1978,Z3564,Z5706⟩,⟨⟨(R u118 Z1141 118),(R (R Z7341 u75 75) u123 123),(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2275 112),Z3878,(R (R Z6242 u75 75) u83 83)⟩⟩,⟨⟨⟨Z159,(R Z6648 u123 123),Z159,Z159⟩,⟨(R u96 Z1440 96),(R (R (R Z7602 u58 58) u83 83) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2865 u52 52),Z5156⟩,⟨⟨Z391,(R Z6920 u75 75),Z391,Z391⟩,⟨(R u96 Z1652 96),(R Z7814 u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3325,Z5534⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7088 u18 18),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2038 48),Z3658,Z5852⟩,⟨⟨(R (R Z1199 u83 83) u119 119),(R (R (R Z7395 u58 58) u75 75) u123 123),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,(R u77 Z2340 77),Z4768,(R Z6354 u18 18)⟩⟩,⟨⟨⟨Z192,Z6730,Z192,Z192⟩,⟨(R u77 Z1504 77),(R Z7634 u99 99),(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R (R Z3025 u51 51) u57 57),Z5249⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6958 u18 18),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u34 (R Z1734 u33 33) 34),Z3395,Z5573⟩,⟨⟨(R Z1014 u52 52),(R Z7125 u58 58),(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3756,(R Z6024 u123 123)⟩,⟨⟨(R u96 Z1247 96),(R (R Z7508 u18 18) u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2411 48),Z4847,(R Z6422 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6488 u123 123),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u74 Z1347 74),(R (R Z7544 u18 18) u123 123),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2477 112),Z4992⟩,⟨⟨(R Z296 u69 69),(R Z6810 u83 83),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1578 32),(R Z7698 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u118 Z3189 118),Z5361⟩,⟨⟨(R u74 Z605 74),Z6985,(R u74 Z605 74),(R u74 Z605 74)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3512,Z5686⟩,⟨⟨(R u118 Z1125 118),(R (R (R Z7323 u75 75) u83 83) u99 99),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R (R Z2237 u75 75) u99 99),Z3859,Z6128⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6588 u99 99) u119 119),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1408 u83 83) u123 123),(R (R Z7574 u83 83) u119 119),(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,(R u118 Z2780 118),Z5106⟩,⟨⟨Z346,Z6856,Z346,Z346⟩,⟨(R u32 Z1636 32),(R (R Z7774 u99 99) u123 123),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 (R u32 Z3283 32) 48),Z5417⟩,⟨⟨Z724,(R (R Z7031 u58 58) u119 119),Z724,Z724⟩,Z1993,Z3613,Z5784⟩,⟨⟨Z1155,(R Z7346 u75 75),Z1155,Z1155⟩,(R u112 Z2287 112),Z3883,(R Z6252 u75 75)⟩⟩,⟨⟨⟨Z165,(R Z6700 u119 119),Z165,Z165⟩,⟨(R u96 Z1451 96),(R (R Z7609 u58 58) u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2988,Z5172⟩,⟨⟨Z405,(R (R Z6929 u58 58) u75 75),Z405,Z405⟩,⟨(R u96 Z1656 96),(R Z7831 u58 58),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3331,Z5540⟩,⟨⟨Z921,(R Z7094 u18 18),Z921,Z921⟩,(R u112 Z2058 112),Z3665,Z5870⟩,⟨⟨(R u32 Z1210 32),(R (R Z7490 u18 18) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2364 48),Z4777,(R Z6374 u18 18)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6767 u75 75),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1510,(R Z7641 u123 123),Z1510,Z1510⟩,(R (R Z3078 u52 52) u58 58),Z5271⟩,⟨⟨Z515,(R Z6963 u83 83),Z515,Z515⟩,(R (R Z1791 u33 33) u51 51),Z3427,Z5580⟩,⟨⟨(R u116 Z1030 116),(R Z7155 u58 58),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u34 Z2141 34),Z3821,(R Z6048 u18 18)⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R (R Z7513 u18 18) u99 99),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2431 112),Z4866,(R (R Z6438 u58 58) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6500 u99 99),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1351,(R (R Z7550 u18 18) u123 123),Z1351,Z1351⟩,(R u112 Z2482 112),Z5053⟩,⟨⟨Z308,Z6818,Z308,Z308⟩,⟨(R u32 Z1582 32),(R Z7708 u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z3223,Z5390⟩,⟨⟨(R u77 Z660 77),(R Z7001 u99 99),(R u77 Z660 77),(R u77 Z660 77)⟩,(R u34 Z1931 34),Z3522,Z5693⟩,⟨⟨(R u118 Z1130 118),(R (R (R Z7329 u58 58) u75 75) u83 83),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R (R (R Z2241 u75 75) u99 99) u123 123),Z3866,(R Z6156 u119 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6600 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1412 u75 75) u83 83) u123 123),(R (R Z7579 u83 83) u99 99),(R (R (R Z1412 u75 75) u83 83) u123 123),(R (R (R Z1412 u75 75) u83 83) u123 123)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z5128⟩,⟨⟨(R Z352 u69 69),(R (R Z6878 u58 58) u119 119),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u96 Z1644 96),(R (R (R Z7791 u58 58) u99 99) u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 (R u96 Z3309 96) 112),Z5473⟩,⟨⟨(R u77 Z765 77),(R (R Z7054 u18 18) u75 75),(R u77 Z765 77),(R u77 Z765 77)⟩,Z2002,Z3620,Z5833⟩,⟨⟨Z1164,(R (R (R Z7367 u58 58) u75 75) u99 99),Z1164,Z1164⟩,(R u77 Z2330 77),Z4742,(R Z6268 u75 75)⟩⟩,⟨⟨⟨Z175,(R Z6715 u75 75),Z175,Z175⟩,⟨(R u96 Z1458 96),(R (R Z7615 u58 58) u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2997 u114 114) u121 121),Z5200⟩,⟨⟨(R u74 Z497 74),(R Z6947 u18 18),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u34 Z1725 34),Z3339,Z5550⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z7104 u58 58) u83 83),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u112 Z2071 112),Z3680,Z5954⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7497 u18 18) u83 83) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2385 112),Z4805,(R Z6402 u83 83)⟩⟩,⟨⟨⟨Z247,(R (R Z6793 u18 18) u83 83),Z247,Z247⟩,⟨(R u32 Z1520 32),(R (R Z7657 u58 58) u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z3108,Z5292⟩,⟨⟨Z520,(R (R Z6969 u83 83) u123 123),Z520,Z520⟩,(R Z1843 u52 52),Z3437,Z5586⟩,⟨⟨Z1042,(R (R (R Z7307 u18 18) u75 75) u83 83),Z1042,Z1042⟩,(R u74 Z2178 74),Z3826,(R Z6066 u99 99)⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7519 u18 18) u58 58),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2435 112),Z4882,(R Z6448 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6522 u58 58),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1362,(R (R Z7563 u18 18) u119 119),Z1362,Z1362⟩,(R u112 Z2487 112),Z5064⟩,⟨⟨Z323,(R Z6826 u58 58),Z323,Z323⟩,⟨(R u96 Z1602 96),(R Z7715 u58 58),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3236,Z5397⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R Z7008 u99 99),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,(R u118 Z1966 118),Z3557,Z5697⟩,⟨⟨(R u118 Z1137 118),(R (R Z7334 u75 75) u99 99),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u48 Z2254 48),Z3873,Z6168⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6628,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1426 32),(R (R Z7585 u58 58) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2807,Z5134⟩,⟨⟨Z378,(R Z6897 u119 119),Z378,Z378⟩,⟨(R u96 Z1648 96),(R Z7799 u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3320,Z5525⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7083 u18 18),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2025 u99 99),Z3645,Z5839⟩,⟨⟨(R Z1195 u83 83),(R (R Z7381 u75 75) u123 123),(R Z1195 u83 83),(R Z1195 u83 83)⟩,(R u77 Z2336 77),Z4758,(R (R Z6286 u75 75) u123 123)⟩⟩,⟨⟨⟨Z187,Z6720,Z187,Z187⟩,⟨(R u77 Z1498 77),(R (R (R Z7628 u83 83) u119 119) u123 123),(R u77 Z1498 77),(R u77 Z1498 77)⟩,Z3009,Z5213⟩,⟨⟨(R u74 Z503 74),(R Z6952 u18 18),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u50 (R u34 Z1729 34) 50),Z3372,Z5564⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7115 u58 58),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R (R Z2108 u33 33) u57 57),Z3704,(R Z5980 u83 83)⟩,⟨⟨(R u96 Z1236 96),(R Z7501 u18 18),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2407 48),Z4820,(R (R Z6414 u83 83) u99 99)⟩⟩,⟨⟨⟨Z262,(R Z6798 u18 18),Z262,Z262⟩,⟨(R u96 Z1546 96),(R Z7665 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z3147,Z5309⟩,⟨⟨Z529,Z6974,Z529,Z529⟩,Z1871,Z3465,Z5666⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R (R Z7312 u18 18) u75 75),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,Z2191,Z3830,(R Z6086 u119 119)⟩,⟨⟨Z1307,(R (R Z7532 u18 18) u99 99),Z1307,Z1307⟩,(R u48 Z2465 48),Z4902,Z6464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6482 u58 58),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u74 Z1341 74),(R Z7539 u18 18),(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u112 Z2474 112),Z4927⟩,⟨⟨Z289,(R Z6806 u83 83),Z289,Z289⟩,⟨Z1572,(R (R Z7685 u58 58) u123 123),Z1572,Z1572⟩,(R (R Z3179 u54 54) u58 58),Z5353⟩,⟨⟨Z538,Z6981,Z538,Z538⟩,(R (R Z1896 u33 33) u53 53),Z3505,Z5683⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z7319 u18 18) u75 75),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,Z2209,Z3855,(R Z6120 u83 83)⟩⟩,⟨⟨⟨Z88,(R Z6572 u99 99),Z88,Z88⟩,⟨Z1380,(R (R Z7569 u83 83) u99 99),Z1380,Z1380⟩,(R u116 (R u115 Z2664 115) 116),Z5076⟩,⟨⟨Z334,Z6838,Z334,Z334⟩,⟨(R u96 Z1607 96),(R (R Z7730 u58 58) u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3264,Z5407⟩,⟨⟨(R u77 (R u74 Z702 74) 77),(R Z7019 u58 58),(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,Z1984,Z3572,Z5707⟩,⟨⟨Z1142,(R Z7342 u75 75),Z1142,Z1142⟩,(R u112 Z2279 112),Z3880,(R (R Z6244 u75 75) u83 83)⟩⟩,⟨⟨⟨Z160,Z6652,Z160,Z160⟩,⟨(R u96 Z1444 96),(R (R (R Z7603 u83 83) u99 99) u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2866 u52 52) u54 54),Z5157⟩,⟨⟨Z392,(R Z6921 u75 75),Z392,Z392⟩,⟨(R u96 Z1653 96),(R (R Z7815 u58 58) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3326,Z5537⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7091 u18 18) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2047 48),Z3660,Z5858⟩,⟨⟨(R (R Z1200 u83 83) u119 119),(R (R Z7396 u58 58) u75 75),(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,(R u77 Z2341 77),Z4769,(R Z6355 u18 18)⟩⟩,⟨⟨⟨Z193,(R Z6735 u83 83),Z193,Z193⟩,⟨(R u77 Z1506 77),Z7635,(R u77 Z1506 77),(R u77 Z1506 77)⟩,Z3052,Z5251⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R Z6959 u83 83),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,Z1770,Z3397,Z5574⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R (R Z7143 u99 99) u123 123),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3759,Z6030⟩,⟨⟨Z1254,(R (R Z7509 u18 18) u58 58),Z1254,Z1254⟩,(R u112 Z2428 112),Z4848,(R Z6424 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6490,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1348,(R Z7545 u18 18),Z1348,Z1348⟩,(R u112 Z2479 112),Z4993⟩,⟨⟨(R Z297 u69 69),(R Z6811 u83 83),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1579 32),(R (R Z7701 u99 99) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3207,Z5362⟩,⟨⟨(R u74 Z606 74),(R Z6989 u58 58),(R u74 Z606 74),(R u74 Z606 74)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3515,Z5687⟩,⟨⟨Z1127,(R (R Z7324 u75 75) u83 83),Z1127,Z1127⟩,(R (R Z2238 u75 75) u123 123),Z3860,(R Z6134 u99 99)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6592 u58 58) u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1409 u75 75) u123 123),(R (R Z7575 u58 58) u83 83),(R (R Z1409 u75 75) u123 123),(R (R Z1409 u75 75) u123 123)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z5107⟩,⟨⟨(R Z347 u69 69),(R Z6860 u58 58),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1639 32),(R (R Z7778 u99 99) u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u48 (R u32 Z3284 32) 48),Z5422⟩,⟨⟨(R Z748 u13 13),(R (R Z7032 u119 119) u123 123),(R Z748 u13 13),(R Z748 u13 13)⟩,Z1995,Z3615,Z5788⟩,⟨⟨Z1159,(R (R Z7349 u75 75) u119 119),Z1159,Z1159⟩,Z2295,Z3884,(R (R Z6258 u75 75) u99 99)⟩⟩,⟨⟨⟨Z172,(R (R Z6704 u58 58) u123 123),Z172,Z172⟩,⟨(R u96 Z1452 96),(R (R Z7610 u83 83) u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2993 u114 114) u121 121),Z5177⟩,⟨⟨(R u1 Z420 1),(R (R Z6930 u75 75) u123 123),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1657 96),(R (R (R Z7849 u58 58) u119 119) u123 123),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3333,Z5541⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z7096 u83 83),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2065 112),Z3666,Z5871⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z7492 u18 18) u83 83) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2375 112),Z4778,(R (R Z6386 u18 18) u119 119)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6770 u75 75) u99 99),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u77 Z1511 77),Z7642,(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u116 Z3092 116),Z5277⟩,⟨⟨Z517,(R Z6964 u83 83),Z517,Z517⟩,Z1818,Z3430,Z5582⟩,⟨⟨(R u116 Z1031 116),(R (R Z7167 u58 58) u119 119),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u74 Z2166 74),Z3823,(R Z6050 u83 83)⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R Z7514 u18 18),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2432 112),Z4868,(R (R Z6440 u58 58) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6502,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u74 Z1353 74),(R Z7551 u18 18),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2483 112),Z5056⟩,⟨⟨Z309,(R Z6820 u99 99),Z309,Z309⟩,⟨(R u96 Z1599 96),(R Z7709 u58 58),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3228,Z5391⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z7005 u99 99) u119 119),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,(R u118 Z1953 118),Z3524,Z5694⟩,⟨⟨(R u118 Z1131 118),(R (R (R Z7330 u75 75) u83 83) u123 123),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u48 Z2243 48),Z3867,(R Z6160 u58 58)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6614 u119 119),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1414 32),(R Z7580 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2795,Z5130⟩,⟨⟨Z353,(R Z6887 u18 18),Z353,Z353⟩,⟨(R u96 Z1645 96),(R (R (R Z7792 u99 99) u119 119) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 (R u96 Z3310 96) 112),Z5520⟩,⟨⟨Z770,(R (R Z7059 u75 75) u99 99),Z770,Z770⟩,Z2007,Z3632,Z5834⟩,⟨⟨Z1167,(R (R Z7374 u58 58) u75 75),Z1167,Z1167⟩,(R u77 Z2331 77),Z4745,(R (R Z6280 u75 75) u119 119)⟩⟩,⟨⟨⟨Z176,(R Z6717 u18 18),Z176,Z176⟩,⟨Z1466,(R (R Z7616 u83 83) u123 123),Z1466,Z1466⟩,(R Z2998 u114 114),Z5201⟩,⟨⟨(R u74 Z498 74),(R Z6948 u18 18),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u50 (R u34 Z1726 34) 50),Z3341,Z5560⟩,⟨⟨Z941,(R (R Z7105 u83 83) u123 123),Z941,Z941⟩,Z2083,Z3699,(R Z5966 u75 75)⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7498 u18 18) u58 58) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2388 112),Z4816,(R Z6404 u83 83)⟩⟩,⟨⟨⟨Z249,(R Z6794 u18 18),Z249,Z249⟩,⟨(R u32 Z1530 32),(R (R Z7658 u99 99) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z3109,Z5294⟩,⟨⟨Z522,(R Z6970 u83 83),Z522,Z522⟩,(R u116 Z1863 116),Z3452,Z5597⟩,⟨⟨Z1056,(R (R Z7308 u18 18) u75 75),Z1056,Z1056⟩,(R u74 Z2181 74),Z3827,Z6070⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z7520 u18 18) u123 123),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,(R u112 Z2436 112),Z4892,(R Z6458 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6524 u58 58),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1371,(R (R (R Z7564 u18 18) u58 58) u123 123),Z1371,Z1371⟩,(R u116 (R u115 Z2660 115) 116),Z5065⟩,⟨⟨Z326,(R Z6830 u99 99),Z326,Z326⟩,⟨(R u96 Z1603 96),(R Z7716 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3253,Z5399⟩,⟨⟨Z671,Z7009,Z671,Z671⟩,(R u118 Z1970 118),Z3559,Z5702⟩,⟨⟨Z1138,(R Z7335 u75 75),Z1138,Z1138⟩,(R u48 Z2259 48),Z3874,(R (R Z6237 u18 18) u75 75)⟩⟩,⟨⟨⟨(R (R (R Z139 u75 75) u83 83) u99 99),(R Z6640 u119 119),(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z139 u75 75) u83 83) u99 99)⟩,⟨(R u32 Z1430 32),(R (R Z7597 u83 83) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R (R Z2810 u51 51) u53 53),Z5137⟩,⟨⟨Z380,(R Z6899 u123 123),Z380,Z380⟩,⟨(R u96 Z1649 96),(R Z7800 u58 58),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3321,Z5526⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7084 u18 18),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2028 u99 99) u119 119),Z3647,Z5841⟩,⟨⟨(R (R Z1196 u83 83) u119 119),(R Z7382 u75 75),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,(R u77 Z2337 77),Z4760,(R (R Z6288 u75 75) u123 123)⟩⟩,⟨⟨⟨Z188,(R Z6722 u99 99),Z188,Z188⟩,⟨(R u77 Z1500 77),(R (R Z7629 u83 83) u119 119),(R u77 Z1500 77),(R u77 Z1500 77)⟩,Z3018,Z5225⟩,⟨⟨(R u74 Z504 74),(R (R Z6955 u18 18) u119 119),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u34 Z1730 34),Z3378,Z5565⟩,⟨⟨Z989,(R Z7119 u99 99),Z989,Z989⟩,(R (R Z2109 u33 33) u57 57),Z3706,Z5984⟩,⟨⟨(R u96 Z1238 96),(R (R Z7503 u18 18) u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2408 48),Z4824,(R (R Z6416 u83 83) u99 99)⟩⟩,⟨⟨⟨Z263,(R Z6799 u18 18),Z263,Z263⟩,⟨(R u96 Z1547 96),(R Z7670 u58 58),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z3152 u117 117) u121 121),Z5328⟩,⟨⟨Z531,Z6975,Z531,Z531⟩,Z1880,Z3467,Z5671⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R (R Z7313 u18 18) u75 75),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,Z2200,Z3831,(R Z6090 u58 58)⟩,⟨⟨(R (R Z1330 u10 10) u58 58),(R (R (R Z7535 u18 18) u99 99) u119 119),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,(R u48 Z2469 48),Z4903,Z6466⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17874 ok17874)
