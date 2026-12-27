import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s42075 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3506557) (lf 8707755005684329529380) (lf 1138823)) (node (lf 57727112241161) (lf 7600896323561772761134) (lf 57727112241161) (lf 57727112241161)) (node (lf 2105529) (lf 738678859909857306) (lf 2105529) (lf 2105529)) (node (lf 6376087583) (lf 7305550241306580729868) (lf 6376087583) (lf 6376087583))) (node (node (lf 112711552868493) (lf 9371909838938003128336) (lf 8781713119864653971494) (lf 112711552868493)) (node (lf 130303739125925) (lf 9298059835337991585850) (lf 130303739125925) (lf 130303739125925)) (node (lf 49483258363979) (lf 891803996489564198) (lf 49483258363979) (lf 49483258363979)) (node (lf 132507057627309) (lf 909804096046317580) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295474329) (lf 9371765730346996776988) (lf 8707773038774536716358) (lf 14295474329)) (node (lf 11879686289) (lf 9371927887421373104206) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967695) (lf 141300800831562) (lf 131405666967695) (lf 131405666967695)) (node (lf 113643749955258445950812216) (lf 882783597793673230) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12684861595) (lf 9371783751342576058408) (lf 12684861595) (lf 12684861595)) (node (lf 103916399583387) (lf 1157554855733985288) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973401685) (lf 6125057697579801018376) (lf 5973401685) (lf 5973401685)) (node (lf 3424537) (lf 7453367395972985421850) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 5829873768000938803216) (lf 8781695104366632828964) (lf 40134926082057)) (node (lf 128104447402121) (lf 9371873826633658515502) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 909811795781828634) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 8707556834106585333772) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 87420906365067) (lf 8043483061248158040088) (lf 8560181056392919564330) (lf 87420906365067)) (node (lf 1433647) (lf 9371909862027747311674) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 91270270599206) (lf 51132458688581) (lf 51132458688581)) (node (lf 140203907735727) (lf 1062926485793112076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429905055) (lf 9298239962830412316700) (lf 1062960569982271562) (lf 14429905055)) (node (lf 11363716799950966136868) (lf 9298140915524447191126) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092016033906830) (lf 1157555961688080488) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566573) (lf 8781559984283183562766) (lf 8389566573) (lf 8389566573))) (node (node (lf 10671579279) (lf 9371909852132142661672) (lf 10671579279) (lf 10671579279)) (node (lf 12685107381) (lf 1157518572118163468) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 8560036922513145774088) (lf 14564368537) (lf 14564368537)) (node (lf 3391789) (lf 8707773014585280905242) (lf 3391789) (lf 3391789)))) (node (node (node (lf 900803498022609030) (lf 6346436645261274316816) (lf 765703203903062054) (lf 900803498022609030)) (node (lf 31888924573739) (lf 9371783757939645825076) (lf 31888924573739) (lf 31888924573739)) (node (lf 48933166964805) (lf 84671053348890) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 7231871351402665394188) (lf 1777873) (lf 1777873))) (node (node (lf 7600770206283894702214) (lf 9297870665461944008728) (lf 8707908131370195288106) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 9150512912042392404040) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1044928579017981985) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107241) (lf 6125057700878335901710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 9371783745845017919518) (lf 129750291808338) (lf 1269787)) (node (lf 12819292327) (lf 9372081028500401651824) (lf 12819292327) (lf 12819292327)) (node (lf 16174948557) (lf 7453115184498247565320) (lf 16174948557) (lf 16174948557)) (node (lf 8523800639) (lf 78073245368334) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319057) (lf 9297978762848117375020) (lf 1319057) (lf 1319057)) (node (lf 4228243487) (lf 141296640360460) (lf 4228243487) (lf 4228243487)) (node (lf 104575551798932480008470554) (lf 882780299258789896) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3457353) (lf 1071941381629263898) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957921293) (lf 7527109330774125920272) (lf 891803993603883046) (lf 24740957921293)) (node (lf 33538124898341) (lf 9371846809433940754486) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107132035271) (lf 141298250694692) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355549880520) (lf 765688910251900940) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 79724190736521) (lf 9372026936926361485336) (lf 909834882371895364) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 9298086866831360507980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 141300398473284) (lf 44535523106831) (lf 44535523106831)) (node (lf 68177774944308) (lf 8560036925811680657422) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 120409073885339) (lf 9298275992726942973982) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639129) (lf 1157509775756574728) (lf 12416639129) (lf 12416639129)) (node (lf 12544200349672429731908) (lf 8707502788712033533960) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3416479) (lf 747682206042079258) (lf 3416479) (lf 3416479))) (node (node (lf 29689901285415) (lf 9371873825534146887724) (lf 29689901285415) (lf 29689901285415)) (node (lf 499745) (lf 1157532865903755278) (lf 499745) (lf 499745)) (node (lf 8389369933) (lf 909801899438981128) (lf 8389369933) (lf 8389369933)) (node (lf 3539297) (lf 8560054952304818077732) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 11208302727) (lf 5829855753602429288464) (lf 909817290185850916) (lf 11208302727)) (node (lf 57728185999397) (lf 9371783754641110941742) (lf 57728185999397) (lf 57728185999397)) (node (lf 9445588753034933305504) (lf 765696601867165722) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 8707502790911056789516) (lf 8523604047) (lf 8523604047))) (node (node (lf 918828891648401546) (lf 9372062961325334003728) (lf 1071947978699030566) (lf 918828891648401546)) (node (lf 97318390243469) (lf 9298077849736501100602) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1157536166049300518) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957301805228) (lf 909804098328018956) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 14228357272) (lf 9297996768450533867548) (lf 1044943972181098566) (lf 14228357272)) (node (lf 16174686353) (lf 9372062995410194464846) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491851) (lf 1157554860163170378) (lf 131406606491851) (lf 131406606491851)) (node (lf 140754200363192) (lf 882783600075374606) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 12684861581) (lf 8043681228427855724584) (lf 12684861581) (lf 12684861581)) (node (lf 12550758555) (lf 141296371941384) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 7453223270889304653832) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 8781532969282489057306) (lf 3375389) (lf 3375389)))) (node (node (node (lf 39585103151113) (lf 7600761199080276983824) (lf 1062939679798427684) (lf 39585103151113)) (node (lf 128105521160357) (lf 9150548926545760272430) (lf 128105521160357) (lf 128105521160357)) (node (lf 5771952199) (lf 84671053053978) (lf 5771952199) (lf 5771952199)) (node (lf 761937) (lf 6125057699778824273932) (lf 761937) (lf 761937))) (node (node (lf 96216999387271) (lf 6346391613663047041048) (lf 891806192627138602) (lf 96216999387271)) (node (lf 26941189316623) (lf 9371927876426256826426) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458688525) (lf 882798994110578730) (lf 51132458688525) (lf 51132458688525)) (node (lf 131957436039342) (lf 6051225688587089690638) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117659959279768) (lf 7379454321087469649950) (lf 8707908148962381332554) (lf 117659959279768)) (node (lf 1548469) (lf 9372026971011221946454) (lf 1548469) (lf 1548469)) (node (lf 5436465169) (lf 141303082811500) (lf 5436465169) (lf 5436465169)) (node (lf 8389500989) (lf 1062927584633438222) (lf 8389500989) (lf 8389500989))) (node (node (lf 122606218076303) (lf 9371927866530652176424) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058221) (lf 1157532865769537548) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 747672312853348360) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 1044919782925287450) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597722763) (lf 6862963493724590800912) (lf 882796791933206566) (lf 9597722763)) (node (lf 102816082665643) (lf 9371864822732938641460) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 1157518573728776228) (lf 57729259986953) (lf 57729259986953)) (node (lf 1712289) (lf 8560036924712169029644) (lf 1712289) (lf 1712289))) (node (node (lf 7600842271574514024582) (lf 9297996766251510611992) (lf 8781713122063677227050) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 8855401035659521736776) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724033677) (lf 1157555957527330858) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856721) (lf 7453223274187839537166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959660571) (lf 7600977379558972555294) (lf 3959660571) (lf 3959660571)) (node (lf 3825655861) (lf 141298653020193) (lf 3825655861) (lf 3825655861)) (node (lf 16174948497) (lf 8781280757807751200776) (lf 16174948497) (lf 16174948497)) (node (lf 140754603065566) (lf 7305649328194964455450) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 2953117733) (lf 9297996777246626889772) (lf 2953117733) (lf 2953117733)) (node (lf 12819325103) (lf 738668406630522894) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 882780301674709000) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457357) (lf 7305658340891777351716) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24191134990349) (lf 9371783738148436525072) (lf 8781559997477323096102) (lf 24191134990349)) (node (lf 59927477723179) (lf 9371900852629469298742) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035269) (lf 1157554857613033508) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621220008) (lf 882782498282045452) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114910844559503) (lf 6198817663272125448220) (lf 909834884653596740) (lf 114910844559503)) (node (lf 7583703087) (lf 9371927886321861476428) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 108857154650145) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827109511223) (lf 747675611388231694) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 837756402579759242) (lf 7600842277067709333544) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16711622837) (lf 1157518571849728008) (lf 16711622837) (lf 16711622837)) (node (lf 14832804037) (lf 6051225685288554807304) (lf 14832804037) (lf 14832804037)) (node (lf 3547567) (lf 747682208323780634) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 9150666019036560490540) (lf 100617059377319) (lf 100617059377319)) (node (lf 96718788214909369626001440) (lf 88520216166414) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853197) (lf 74774575988744) (lf 14832853197) (lf 14832853197)) (node (lf 3457393) (lf 765702104525652004) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 13355835527) (lf 7526956208386795044880) (lf 909817292467552292) (lf 13355835527)) (node (lf 97318121824421) (lf 9371846805035894243374) (lf 97318121824421) (lf 97318121824421)) (node (lf 5100863557) (lf 882790198017556506) (lf 5100863557) (lf 5100863557)) (node (lf 17114587355) (lf 6051225687487578062860) (lf 17114587355) (lf 17114587355))) (node (node (lf 25840603766799) (lf 6346382606463792283672) (lf 882798990956462122) (lf 25840603766799)) (node (lf 130304812884133) (lf 8855364999165921312826) (lf 130304812884133) (lf 130304812884133)) (node (lf 119860593524939) (lf 141298384912422) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 1071933684510769164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562887) (lf 8043699236229295472668) (lf 108859570667590) (lf 10671562887)) (node (lf 1532087) (lf 9298140914424935563348) (lf 1532087) (lf 1532087)) (node (lf 122609439662223) (lf 141300801126474) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523849787) (lf 8560181040999756775438) (lf 8523849787) (lf 8523849787))) (node (node (lf 1302559) (lf 9371864816135868874792) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 1157509776025010188) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 8781388844198808289288) (lf 5973286937) (lf 5973286937)) (node (lf 3490077) (lf 891797394118197274) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325703) (lf 6346391609265000529936) (lf 90167873273892) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 9371927869829187059758) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118210990497927) (lf 1062938033081122842) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827033) (lf 7453223273088327909388) (lf 1827033) (lf 1827033))) (node (node (lf 113811198713999) (lf 7379409281792660979736) (lf 8781559999676346351658) (lf 113811198713999)) (node (lf 34637770743823) (lf 9298276008120105762874) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132458639373) (lf 1157533967294447658) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 7305604285601620901902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056277933719577) (lf 8043555122140730982430) (lf 1062960570519355466) (lf 1261056277933719577)) (node (lf 1499191) (lf 9150666044325327929434) (lf 1499191) (lf 1499191)) (node (lf 7583965257) (lf 17247944820) (lf 7583965257) (lf 7583965257)) (node (lf 139104127525053) (lf 8707908115977032499214) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 9372062974519473537064) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 1157533965281181708) (lf 16980091053) (lf 16980091053)) (node (lf 52232909905947) (lf 765686708946944008) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375425) (lf 84670314856474) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10403045515) (lf 9297933711458680799248) (lf 882796794214907942) (lf 10403045515)) (node (lf 837765199746654346) (lf 9372026952319524274228) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 57729259970569) (lf 891802894830452772) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 747674511876603916) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361898509) (lf 7896134288639582126104) (lf 1071950177722286122) (lf 44531361898509)) (node (lf 131404458746023) (lf 9298140907827865796680) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629901) (lf 141298653642794) (lf 130306960629901) (lf 130306960629901)) (node (lf 9445818464107209818288) (lf 8781388847497343172622) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6107160603) (lf 8043735266125826129950) (lf 6107160603) (lf 6107160603)) (node (lf 3825639465) (lf 141303082745889) (lf 3825639465) (lf 3825639465)) (node (lf 6107619411) (lf 6051171642093026263048) (lf 6107619411) (lf 6107619411)) (node (lf 1056895) (lf 8707601877799440515098) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 9150485875051465343020) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 747686058359308302) (lf 12819292319) (lf 12819292319)) (node (lf 122060489179290) (lf 8707754990291166740488) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424597) (lf 8707610890496253411364) (lf 3424597) (lf 3424597)))) (node (node (node (lf 86321394720907) (lf 7600977371862391160848) (lf 1062940778772971558) (lf 86321394720907)) (node (lf 59927477723173) (lf 9150666024534118629430) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769540) (lf 141298250973220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 882782500697964556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6493974569610265067656) (lf 8043492070646436053020) (lf 1071964470836346948) (lf 6493974569610265067656)) (node (lf 3288670225) (lf 9372062994310682837068) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 1062958370958917665) (lf 61028197523471) (lf 61028197523471)) (node (lf 69277286588470) (lf 765690007481827342) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 981886983952621706) (lf 8855256902879259574312) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9150418326558640242840) (lf 1157533965012746248) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 65426915254343) (lf 7305604282303086018568) (lf 65426915254343) (lf 65426915254343)) (node (lf 3440913) (lf 7453250302382673575962) (lf 3440913) (lf 3440913))) (node (node (lf 100066833784966) (lf 9372062976718496792620) (lf 100066833784966) (lf 100066833784966)) (node (lf 1564833) (lf 1157552657113350158) (lf 1564833) (lf 1564833)) (node (lf 16980353237) (lf 1044909888126124040) (lf 16980353237) (lf 16980353237)) (node (lf 3408249) (lf 8560172045895129923620) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1122313) (lf 8043465042451602014224) (lf 1071946878650302500) (lf 1122313)) (node (lf 97318121824393) (lf 8043708253324154880046) (lf 97318121824393) (lf 97318121824393)) (node (lf 116561924391109) (lf 891797397272313882) (lf 116561924391109) (lf 116561924391109)) (node (lf 14967038111) (lf 7305604284502109274124) (lf 14967038111) (lf 14967038111))) (node (node (lf 25290780835855) (lf 7379400274593406222360) (lf 882798993238163498) (lf 25290780835855)) (node (lf 8707655931444491223180) (lf 9371900854828492554298) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119860593516682) (lf 1071947981584711718) (lf 119860593516682) (lf 119860593516682)) (node (lf 69276749652014) (lf 8781695091172493295628) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 14429659271) (lf 8855419025868775440412) (lf 8781713137456840015942) (lf 14429659271)) (node (lf 64325524299813) (lf 9372062998708729348180) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 17247928402) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8456732730) (lf 891790799464349710) (lf 8456732730) (lf 8456732730))) (node (node (lf 10551960966121102983182) (lf 9150539916047970631720) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8389107765) (lf 1157516373094875148) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 7231871349203642138632) (lf 16711885015) (lf 16711885015)) (node (lf 3490079) (lf 891797396399898650) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187435657) (lf 7895918111459421437968) (lf 765703201621360678) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 9298276001523035996206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117661167575174) (lf 88521021751322) (lf 117661167575174) (lf 117661167575174)) (node (lf 1810649) (lf 8781388846397831544844) (lf 1810649) (lf 1810649))) (node (node (lf 113810124955783) (lf 7895918115857467949080) (lf 1062942977796227114) (lf 113810124955783)) (node (lf 97318524510375) (lf 9150503904843137646664) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 93463991631905) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991999184944) (lf 8707556835206096961550) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1515673) (lf 8043600158137004769310) (lf 127551134302290) (lf 1515673)) (node (lf 1396180759832100919) (lf 9372063002007264231514) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027448521) (lf 6124949611188743929864) (lf 14027448521) (lf 14027448521)) (node (lf 1153060608667254972) (lf 8781713106670514438158) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 270353) (lf 7895990184446622285868) (lf 270353) (lf 270353)) (node (lf 4228341791) (lf 141296640081932) (lf 4228341791) (lf 4228341791)) (node (lf 6107586635) (lf 765686711228645384) (lf 6107586635) (lf 6107586635)) (node (lf 3506497) (lf 1044919783864991770) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624369291) (lf 7600842263873569800208) (lf 8560181054193896308774) (lf 13624369291)) (node (lf 102266259726474) (lf 9297996782744185028662) (lf 102266259726474) (lf 102266259726474)) (node (lf 114912455614661) (lf 1157536165915082788) (lf 114912455614661) (lf 114912455614661)) (node (lf 65978214719528) (lf 765688907970199564) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 82208726765350394861289480) (lf 9150548914451132366872) (lf 8560181070686570725444) (lf 82208726765350394861289480)) (node (lf 8781505959783715651750) (lf 9298276015816687157320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 1157552660737228868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727597867061) (lf 7231871352502177021966) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 9298140884738121613342) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 1157502079175065608) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045651) (lf 7305550239107557474312) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105599) (lf 6272640667264605274138) (lf 2105599) (lf 2105599))) (node (node (lf 12080971941) (lf 9298077842039919706156) (lf 12080971941) (lf 12080971941)) (node (lf 17114325151) (lf 1157518572252381198) (lf 17114325151) (lf 17114325151)) (node (lf 6241869853) (lf 8560199052099731406856) (lf 6241869853) (lf 6241869853)) (node (lf 3440993) (lf 7231889378995314442276) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112710479093899) (lf 9371873810140984098832) (lf 8707908129171172032550) (lf 112710479093899)) (node (lf 97318390292621) (lf 9372080996614564446262) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 1157518573862993958) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61579966644268) (lf 8707754992490189996044) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 7674638256168252833928) (lf 7527055294175667142684) (lf 1062957272118689860) (lf 7674638256168252833928)) (node (lf 11879702697) (lf 9371909873022863589454) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 141300532674630) (lf 114912858300615) (lf 114912858300615)) (node (lf 66528440393833) (lf 765690009763528718) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020239958042) (lf 8043618178033072422952) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4228341787) (lf 88519813513224) (lf 4228341787) (lf 4228341787)) (node (lf 65427317907527) (lf 8707556831907562078216) (lf 65427317907527) (lf 65427317907527)) (node (lf 3391763) (lf 8781415875692177211418) (lf 3391763) (lf 3391763))) (node (node (lf 31338833174565) (lf 9371756733043346669614) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548449) (lf 1157555955648282638) (lf 1548449) (lf 1548449)) (node (lf 16980353181) (lf 6051171644292049518604) (lf 16980353181) (lf 16980353181)) (node (lf 3506553) (lf 882795694837497892) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 1130630) (lf 3383707) (lf 8781541981979301953572) (lf 1130630)) (node (lf 26940786647049) (lf 8043618181331607306286) (lf 26940786647049) (lf 26940786647049)) (node (lf 1450145) (lf 1157515274522755098) (lf 1450145) (lf 1450145)) (node (lf 6376054863) (lf 7453124193896525578252) (lf 6376054863) (lf 6376054863))) (node (node (lf 112711552966797) (lf 9298140877041540218896) (lf 1062940779310055462) (lf 112711552966797)) (node (lf 103915460059277) (lf 9371846811632964010042) (lf 103915460059277) (lf 103915460059277)) (node (lf 5235114059) (lf 891803994342080550) (lf 5235114059) (lf 5235114059)) (node (lf 139104127393965) (lf 8560199054298754662412) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295670937) (lf 7527109337371195686940) (lf 8781560015069509140550) (lf 14295670937)) (node (lf 16174686381) (lf 9150666037728258162766) (lf 16174686381) (lf 16174686381)) (node (lf 122609439695047) (lf 1044946175029739594) (lf 122609439695047) (lf 122609439695047)) (node (lf 113643749955258445145505848) (lf 8560172033800502018062) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14832345243) (lf 7527172394363048755240) (lf 14832345243) (lf 14832345243)) (node (lf 12819325099) (lf 1071945231127920648) (lf 12819325099) (lf 12819325099)) (node (lf 5973401673) (lf 6272631650169745866760) (lf 5973401673) (lf 5973401673)) (node (lf 3473689) (lf 882790194863439898) (lf 3473689) (lf 3473689)))) (node (node (node (lf 21991843299337) (lf 6198808649475800924176) (lf 1044925281288912932) (lf 21991843299337)) (node (lf 97318121808009) (lf 9150539919346505515054) (lf 97318121808009) (lf 97318121808009)) (node (lf 47834058006599) (lf 1157536165243994138) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 8781343810401557757964) (lf 778333) (lf 778333))) (node (node (lf 96216999387275) (lf 8855139800492854706200) (lf 8707755008982864412714) (lf 96216999387275)) (node (lf 26941189349415) (lf 8855419042361449857082) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 141298385207334) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507191861423) (lf 1071933684913651724) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429905031) (lf 9372026939125384740892) (lf 1071967769371230282) (lf 14429905031)) (node (lf 12416622757) (lf 9371927891819419615318) (lf 12416622757) (lf 12416622757)) (node (lf 5436465229) (lf 141302814376040) (lf 5436465229) (lf 5436465229)) (node (lf 8389566557) (lf 909805197839646734) (lf 8389566557) (lf 8389566557))) (node (node (lf 12819095707) (lf 8855419032465845207080) (lf 12819095707) (lf 12819095707)) (node (lf 12685107373) (lf 882782497342234636) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 8707610875103090622472) (lf 16711885001) (lf 16711885001)) (node (lf 3457325) (lf 8781559990880253329434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 900812294115631238) (lf 6420223621556246741008) (lf 765703204037279782) (lf 900812294115631238)) (node (lf 3087368235) (lf 7527172400960118521908) (lf 3087368235) (lf 3087368235)) (node (lf 57729259987013) (lf 141297579900954) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 7305658327697637818380) (lf 2105561) (lf 2105561))) (node (node (lf 7600842263877932630150) (lf 7895981166252251250712) (lf 8781695107665167712298) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 9371873840927309676616) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629963) (lf 1157552658992398378) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192107217) (lf 6272631653468280750094) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080612379) (lf 7600959365160463040542) (lf 130849803452498) (lf 2080612379)) (node (lf 1564855) (lf 9372081032898448162936) (lf 1564855) (lf 1564855)) (node (lf 14027432081) (lf 630578720125583368) (lf 14027432081) (lf 14027432081)) (node (lf 8523735135) (lf 6125057707475405668378) (lf 8523735135) (lf 8523735135))) (node (node (lf 1351717) (lf 9371765739143089799212) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 141296640376844) (lf 8523341871) (lf 8523341871)) (node (lf 121510733373595) (lf 8560172030501967134728) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490121) (lf 84670315135002) (lf 3490121) (lf 3490121)))) (node (node (node (lf 42333143965709) (lf 7896044212248988041232) (lf 909818389697478694) (lf 42333143965709)) (node (lf 24741897609229) (lf 9298077847537477845046) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 1044925280483049505) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355549880488) (lf 765688910386118668) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 97316511015053) (lf 9298275989428408090648) (lf 8560199085085080240196) (lf 97316511015053)) (node (lf 3288719405) (lf 8043735291414593568844) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534087) (lf 909835981346619425) (lf 52232104534087) (lf 52232104534087)) (node (lf 65978550091828) (lf 8707610878401625505806) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 102815008776331) (lf 9372062969021915398174) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622839) (lf 747686057956655112) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230546) (lf 8781289765007005958152) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 3449251) (lf 8560036932408750424090) (lf 3449251) (lf 3449251))) (node (node (lf 3087335463) (lf 8043735273822407524396) (lf 3087335463) (lf 3087335463)) (node (lf 466993) (lf 1157533965415399438) (lf 466993) (lf 466993)) (node (lf 6241755165) (lf 1044909887320637448) (lf 6241755165) (lf 6241755165)) (node (lf 3375473) (lf 8707628904894762926116) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 13355786375) (lf 6346364587667236257808) (lf 8560199067492894195748) (lf 13355786375)) (node (lf 57727112224777) (lf 7600959373956556062766) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 765700457674129434) (lf 1613893) (lf 1613893)) (node (lf 6375989279) (lf 8781289767206029213708) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453707914) (lf 9372080975723843518480) (lf 91267384901670) (lf 918828892453707914)) (node (lf 130304007577765) (lf 9371864826031473524794) (lf 130304007577765) (lf 130304007577765)) (node (lf 113813212455051) (lf 91264968343585) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554371571884) (lf 909804098462236684) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 116560313417880) (lf 9371783744745506291740) (lf 1062958370959016006) (lf 116560313417880)) (node (lf 12550856885) (lf 9372081009808703979598) (lf 12550856885) (lf 12550856885)) (node (lf 122609439694991) (lf 1071967769371164705) (lf 122609439694991) (lf 122609439694991)) (node (lf 140754200232120) (lf 882783600209592334) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14832345229) (lf 8855337967672552390696) (lf 14832345229) (lf 14832345229)) (node (lf 855787295844155546) (lf 725157614727577612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901717) (lf 738665111182671880) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 882790197145141274) (lf 3391773) (lf 3391773)))) (node (node (node (lf 84122371432583) (lf 7895909104260166680592) (lf 1062939679932645412) (lf 84122371432583)) (node (lf 128104447385737) (lf 9371909855430677545006) (lf 128104447385737) (lf 128104447385737)) (node (lf 5772001351) (lf 141297579606042) (lf 5772001351) (lf 5772001351)) (node (lf 729169) (lf 6272631652368769122316) (lf 729169) (lf 729169))) (node (node (lf 113809185431687) (lf 6420178589958019465240) (lf 909820588720734250) (lf 113809185431687)) (node (lf 34637770743847) (lf 9150666026733141884986) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710733) (lf 1157532867782803498) (lf 59928551710733) (lf 59928551710733)) (node (lf 1144046262788145326) (lf 6125012664882062114830) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117659959230598) (lf 8043537107742221467678) (lf 8781695125257353756746) (lf 117659959230598)) (node (lf 1482917) (lf 9298276023513268551766) (lf 1482917) (lf 1482917)) (node (lf 5436448841) (lf 141303082827884) (lf 5436448841) (lf 5436448841)) (node (lf 68727329366109) (lf 1071934784022396942) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966579343) (lf 9298239969427482083368) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 891789696731193356) (lf 12685058205) (lf 12685058205)) (node (lf 6241869907) (lf 7231889363602151653384) (lf 6241869907) (lf 6241869907)) (node (lf 3424565) (lf 1062934181703204890) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10403029131) (lf 7600833256674315042832) (lf 8560172046994641551398) (lf 10403029131)) (node (lf 96218878664843) (lf 8855364995867386429492) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535120437257) (lf 1157532867380150308) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445732885817342951584) (lf 8707610877302113878028) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1187857) (lf 9371783742546483036184) (lf 1062942978333311018) (lf 1187857)) (node (lf 131404458746027) (lf 9150548940839411433544) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629957) (lf 93466273333281) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057856689) (lf 738668409717555214) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6107144219) (lf 8043699237328807100446) (lf 6107144219) (lf 6107144219)) (node (lf 3825655849) (lf 141300398063649) (lf 3825655849) (lf 3825655849)) (node (lf 50033618231379) (lf 630578722407284744) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754602934462) (lf 7453223280784909303834) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 3489988645) (lf 9371783753541599313964) (lf 3489988645) (lf 3489988645)) (node (lf 12819325087) (lf 738678859104550926) (lf 12819325087) (lf 12819325087)) (node (lf 122060556427418) (lf 7453376393276635529224) (lf 122060556427418) (lf 122060556427418)) (node (lf 3490125) (lf 7453232293481722200100) (lf 3490125) (lf 3490125)))) (node (node (node (lf 41783321034765) (lf 7600959357463881646096) (lf 909818391979180070) (lf 41783321034765)) (node (lf 59926403964941) (lf 9371909859828724056118) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 1071946878649925665) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 8560172032700990390284) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 6346391615862070296604) (lf 909834884787814468) (lf 97316510998665)) (node (lf 3288703017) (lf 9298239989218691383372) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556239) (lf 108860308865094) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 7231889366900686536718) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981871590655615114) (lf 8855220874082240544808) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12416524441) (lf 882794046778015752) (lf 12416524441) (lf 12416524441)) (node (lf 120960776315076) (lf 6125012661583527231496) (lf 120960776315076) (lf 120960776315076)) (node (lf 3383707) (lf 747682208457998362) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 9298239971626505338924) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564861) (lf 78073983287310) (lf 1564861) (lf 1564861)) (node (lf 16980353243) (lf 74774710206472) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 7305793448880598712356) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1368199) (lf 7600743184681767469072) (lf 909817292601770020) (lf 1368199)) (node (lf 101716168335525) (lf 8855355985369596788782) (lf 101716168335525) (lf 101716168335525)) (node (lf 5637734469) (lf 1157532866709061658) (lf 5637734469) (lf 5637734469)) (node (lf 14967070879) (lf 6125012663782550487052) (lf 14967070879) (lf 14967070879))) (node (node (lf 43432789811215) (lf 6420169582758764707864) (lf 8560172049193664806954) (lf 43432789811215)) (node (lf 130303739076749) (lf 9298086856935755857978) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982156300426) (lf 1157552658723962918) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574767) (lf 76973599244300) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282224793) (lf 9371864809538799108124) (lf 8707908146763358076998) (lf 12282224793)) (node (lf 12483739828) (lf 9371927890719907987540) (lf 12483739828) (lf 12483739828)) (node (lf 131405532684431) (lf 141302814277714) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389353531) (lf 8707754993589701623822) (lf 8389353531) (lf 8389353531))) (node (node (lf 34636696870927) (lf 8855364989270316662824) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107771) (lf 738667307118895116) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 738665113464373256) (lf 8120901657) (lf 8120901657)) (node (lf 3522845) (lf 8560181047596826542106) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187370119) (lf 6862900443329807499280) (lf 7231889380094826070054) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 9150666020136072118318) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117661570236615) (lf 1157554856941944858) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 738667310205927436) (lf 1827025) (lf 1827025))) (node (node (lf 96217938911371) (lf 7526983234382605828120) (lf 909820591002435626) (lf 96217938911371)) (node (lf 61026049810447) (lf 9372062984415078187066) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551661581) (lf 909820588183601185) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 7453178238191565750286) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028833030774792) (lf 7379481342685233922078) (lf 1062960570653573194) (lf 10330573028833030774792)) (node (lf 65424767508519) (lf 9298239996915272777818) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436416017) (lf 5239505895649074839560) (lf 5436416017) (lf 5436416017)) (node (lf 140754468831452) (lf 8781695092272004923406) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 270367) (lf 9372080988917983051816) (lf 270367) (lf 270367)) (node (lf 16980091037) (lf 1157536164304470028) (lf 16980091037) (lf 16980091037)) (node (lf 6376087627) (lf 8560054936911655288840) (lf 6376087627) (lf 6376087627)) (node (lf 3408193) (lf 8707908122574102265882) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11476787339) (lf 9371720687753653223440) (lf 882796794349125670) (lf 11476787339)) (node (lf 102266259734699) (lf 9298276004821570879540) (lf 102266259734699) (lf 102266259734699)) (node (lf 99135754527527676485877828) (lf 1157533966891794468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 7231889365801174908940) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175854089) (lf 9371873814539030609944) (lf 93466408157226) (lf 26939175854089)) (node (lf 131403384938639) (lf 9371927884122838220872) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1157533969039278148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9445818464106941382832) (lf 738668411999256590) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50031738740763) (lf 8043744273325080887326) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825639449) (lf 141303216980001) (lf 3825639449) (lf 3825639449)) (node (lf 49483795300435) (lf 6124958618387998687240) (lf 49483795300435) (lf 49483795300435)) (node (lf 1056893) (lf 8781388854094412939290) (lf 1056893) (lf 1056893))) (node (node (lf 98967590600869) (lf 7600977387255553949740) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325175) (lf 1157516373229092878) (lf 17114325175) (lf 17114325175)) (node (lf 6241869909) (lf 8781541966586139164680) (lf 6241869909) (lf 6241869909)) (node (lf 3539291) (lf 8781397866791225835556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 95117487743115) (lf 7896125277042280857616) (lf 1071947978161930278) (lf 95117487743115)) (node (lf 59926403915789) (lf 9372026953419035902006) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 141298250989604) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 7453376395475658784780) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7674566190327676371080) (lf 9371657643955939688476) (lf 107760059039812) (lf 7674566190327676371080)) (node (lf 7583703081) (lf 9372081008709192351820) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 1157554859894734918) (lf 61029271330831) (lf 61029271330831)) (node (lf 65978684325942) (lf 8560054940210190172174) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 1286173) (lf 9150404808059149271080) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 909815644542287880) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 7453178234893030866952) (lf 52232641470535) (lf 52232641470535)) (node (lf 3457297) (lf 765696604551594010) (lf 3457297) (lf 3457297))) (node (node (lf 100067236438150) (lf 9372080991117006307372) (lf 100067236438150) (lf 100067236438150)) (node (lf 2105535) (lf 1062927584633036814) (lf 2105535) (lf 2105535)) (node (lf 14832803997) (lf 1062924286769856520) (lf 14832803997) (lf 14832803997)) (node (lf 3424633) (lf 8707745998485074772004) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 22541666230281) (lf 8855121781696298680336) (lf 90167738777636) (lf 22541666230281)) (node (lf 128104984289447) (lf 8855364992568851546158) (lf 128104984289447) (lf 128104984289447)) (node (lf 13691846853) (lf 1157533966220705818) (lf 13691846853) (lf 13691846853)) (node (lf 17114587343) (lf 7453178237092054122508) (lf 17114587343) (lf 17114587343))) (node (node (lf 42882966880271) (lf 7526974227183351070744) (lf 882798993372381226) (lf 42882966880271)) (node (lf 8707709976289488486540) (lf 8043744288718243676218) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1071947979437228070) (lf 1679437) (lf 1679437)) (node (lf 61580100878382) (lf 1044912087149379596) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 14429905049) (lf 9150566931048665137180) (lf 1062958371630317638) (lf 14429905049)) (node (lf 1387141674337476644) (lf 9372081013107238862932) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 8781587041621250719886) (lf 17247944786) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8322236474) (lf 909805195557945358) (lf 8322236474) (lf 8322236474))) (node (node (lf 10551960982613844549658) (lf 8043744278822639026216) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4094009373) (lf 765688905285771276) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 7305658325498614562824) (lf 14564384921) (lf 14564384921)) (node (lf 3457321) (lf 891797396534116378) (lf 3457321) (lf 3457321)))) (node (node (node (lf 110512261177481) (lf 8043492064049366286352) (lf 8560054953404329705510) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 9372062977818008420398) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117661570228358) (lf 141297579884570) (lf 117661570228358) (lf 117661570228358)) (node (lf 1810641) (lf 738667312487628812) (lf 1810641) (lf 1810641))) (node (node (lf 113811198697607) (lf 8043492068447412797464) (lf 1071950177185185834) (lf 113811198697607)) (node (lf 97318524510351) (lf 9298077857433082495048) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 93469293559850) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279995991998988336) (lf 8781343811501069385742) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1777817) (lf 9371765731446508404766) (lf 127551268520018) (lf 1777817)) (node (lf 12416639143) (lf 9372081016405773746266) (lf 12416639143) (lf 12416639143)) (node (lf 16174948559) (lf 6272523563778688778248) (lf 16174948559) (lf 16174948559)) (node (lf 2089087) (lf 1062927585170522126) (lf 2089087) (lf 2089087))) (node (node (lf 1319071) (lf 8855220876281263800364) (lf 1319071) (lf 1319071)) (node (lf 4228309039) (lf 1157552656979132428) (lf 4228309039) (lf 4228309039)) (node (lf 50033349713947) (lf 765686711362863112) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522881) (lf 1062934182240288794) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13624500363) (lf 7895990169053459496976) (lf 8707755006783841157158) (lf 13624500363)) (node (lf 1417261) (lf 9371783759039157452854) (lf 1417261) (lf 1417261)) (node (lf 119310502125765) (lf 90165456699425) (lf 119310502125765) (lf 119310502125765)) (node (lf 61579698176040) (lf 8560054939110678544396) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 82209907429036952849072140) (lf 9150566928849641881624) (lf 8707755023276515573828) (lf 82209907429036952849072140)) (node (lf 8781442908838841073806) (lf 9372062992111659581512) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 1157554859760517188) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 7305658328797149446158) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 9371927861033094037534) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 639585916092006408) (lf 8120639513) (lf 8120639513)) (node (lf 64327135158341) (lf 7453124191697502322696) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105597) (lf 7231871359099246788634) (lf 2105597) (lf 2105597))) (node (node (lf 12081004709) (lf 9371864818334892130348) (lf 12081004709) (lf 12081004709)) (node (lf 516157) (lf 882783596853862414) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 8707773004689676255240) (lf 6241820749) (lf 6241820749)) (node (lf 3473761) (lf 7305676355290286866468) (lf 3473761) (lf 3473761)))) (node (node (node (lf 112711552835723) (lf 9298113855443775946768) (lf 8781695105466144456742) (lf 112711552835723)) (node (lf 130304007577771) (lf 8043681238323460374586) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 882796797234806822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68177036410924) (lf 8781541968785162420236) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 679963) (lf 7600842270470639566876) (lf 1071964471373447236) (lf 679963)) (node (lf 11879702673) (lf 8855419053356566134862) (lf 11879702673) (lf 11879702673)) (node (lf 131405666967755) (lf 141300532691014) (lf 131405666967755) (lf 131405666967755)) (node (lf 66528440393817) (lf 765690009897746446) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663781805736280076) (lf 8855274917277769089064) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 3959775259) (lf 74775448403976) (lf 3959775259) (lf 3959775259)) (node (lf 14564384967) (lf 8781343808202534502408) (lf 14564384967) (lf 14564384967)) (node (lf 3424531) (lf 765696606833295386) (lf 3424531) (lf 3424531))) (node (node (lf 22542605918217) (lf 7896026214343152943150) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105533) (lf 141296774578190) (lf 2105533) (lf 2105533)) (node (lf 6376087639) (lf 6124958620587021942796) (lf 6376087639) (lf 6376087639)) (node (lf 3391869) (lf 7453376408669798318116) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 9597689991) (lf 3506559) (lf 891802893958037540) (lf 9597689991)) (node (lf 57727649128485) (lf 8855274920576303972398) (lf 57727649128485) (lf 57727649128485)) (node (lf 2105521) (lf 747686059164614682) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 639588118403596300) (lf 8523604055) (lf 8523604055))) (node (node (lf 774704907479523466) (lf 9371927853336512643088) (lf 1062940779444273190) (lf 774704907479523466)) (node (lf 130304812884139) (lf 8043699252721969889338) (lf 130304812884139) (lf 130304812884139)) (node (lf 6040420427) (lf 1157533967026012198) (lf 6040420427) (lf 6040420427)) (node (lf 138554573168844) (lf 8707773006888699510796) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 14295670941) (lf 7896044218846057807900) (lf 909835984165224518) (lf 14295670941)) (node (lf 11879653521) (lf 9298239990318203011150) (lf 11879653521) (lf 11879653521)) (node (lf 131405532717255) (lf 1157552661139882058) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955257345633878072) (lf 8707745986390446866446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386186381) (lf 7600959370658021179432) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 1157555955245629448) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 7231862342004387381256) (lf 8120901719) (lf 8120901719)) (node (lf 3490073) (lf 8560172040397571784730) (lf 3490073) (lf 3490073)))) (node (node (node (lf 39584029343753) (lf 6346382602065745772560) (lf 1044925281423130660) (lf 39584029343753)) (node (lf 128104984289445) (lf 9298113871936450363438) (lf 128104984289445) (lf 128104984289445)) (node (lf 47284235075655) (lf 84667898535962) (lf 47284235075655) (lf 47284235075655)) (node (lf 778329) (lf 693631316213841932) (lf 778329) (lf 778329))) (node (node (lf 113809185431691) (lf 9371648634557661675544) (lf 8781541985277836836906) (lf 113809185431691)) (node (lf 26941189349391) (lf 9150566947541339553850) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 882798990016725025) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084813006) (lf 1071933685047869452) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 100066162573446) (lf 9372062967922403770396) (lf 111058459705418) (lf 100066162573446)) (node (lf 1515701) (lf 9150666042126304673878) (lf 1515701) (lf 1515701)) (node (lf 5436465225) (lf 141302814392424) (lf 5436465225) (lf 5436465225)) (node (lf 8389566525) (lf 909805197973864462) (lf 8389566525) (lf 8389566525))) (node (node (lf 14966579355) (lf 9150566937645734903848) (lf 14966579355) (lf 14966579355)) (node (lf 12685107357) (lf 882794047046451212) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 8781397851398063046664) (lf 14564270233) (lf 14564270233)) (node (lf 3506477) (lf 909811794909413402) (lf 3506477) (lf 3506477)))) (node (node (node (lf 900812294652502150) (lf 9150341744470226436112) (lf 7305793449980110340134) (lf 900812294652502150)) (node (lf 3892674603) (lf 8043681235024925491252) (lf 3892674603) (lf 3892674603)) (node (lf 40136939708425) (lf 747687700647411745) (lf 40136939708425) (lf 40136939708425)) (node (lf 1777825) (lf 7453232280287582666764) (lf 1777825) (lf 1777825))) (node (node (lf 7600842271574581174410) (lf 9371765728147973521432) (lf 1044928579823796266) (lf 7600842271574581174410)) (node (lf 96218744414351) (lf 9298113886230101524552) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1062942979205726250) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 7231862345302922264590) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 32437673631771) (lf 8043681222930297585694) (lf 1062977063327989864) (lf 32437673631771)) (node (lf 1499303) (lf 88520082333708) (lf 1499303) (lf 1499303)) (node (lf 16174948553) (lf 8559919828922833928200) (lf 16174948553) (lf 16174948553)) (node (lf 8523735103) (lf 6272631660065350516762) (lf 8523735103) (lf 8523735103))) (node (node (lf 29140078370853) (lf 7527109346167288709164) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 725164211931660302) (lf 8523341855) (lf 8523341855)) (node (lf 122610245001371) (lf 8707745983091911983112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3539273) (lf 6272640672762163413028) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42334217707533) (lf 8043618164838932889616) (lf 8560199068592405823526) (lf 42334217707533)) (node (lf 59926403964965) (lf 9371864823832450269238) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906183) (lf 1044925282161328164) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957033337000) (lf 7305793435686459179020) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 97316511015049) (lf 9372062965723380514840) (lf 8707773037675025088580) (lf 97316511015049)) (node (lf 3288719401) (lf 9371900864724097204300) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556295) (lf 909835987185123398) (lf 61028197556295) (lf 61028197556295)) (node (lf 68177573347380) (lf 8781397854696597929998) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 120407194820747) (lf 9372080983420424912926) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622761) (lf 765686706262515720) (lf 12416622761) (lf 12416622761)) (node (lf 12544308438262711230532) (lf 639585921662042120) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3482023) (lf 8707610884998695272474) (lf 3482023) (lf 3482023))) (node (node (lf 3624206375) (lf 8855419034664868462636) (lf 3624206375) (lf 3624206375)) (node (lf 466977) (lf 909805195020738574) (lf 466977) (lf 466977)) (node (lf 8389369885) (lf 1062924286098554888) (lf 8389369885) (lf 8389369885)) (node (lf 3408241) (lf 8781415881189735350308) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1171591) (lf 6420151563962208682000) (lf 8707773020082839044132) (lf 1171591)) (node (lf 89464347826477860678582280) (lf 8855337970971087274030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 46734412161093) (lf 882790193923629082) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070935) (lf 639588120685297676) (lf 14967070935) (lf 14967070935))) (node (node (lf 918828892453732493) (lf 5829873772398985314328) (lf 7305793452179133595690) (lf 918828892453732493)) (node (lf 130304007577741) (lf 7896134307331279798330) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221707) (lf 91270270304294) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399170220) (lf 1044912086343893004) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 14228553880) (lf 9150485866255372320796) (lf 1071965570347974726) (lf 14228553880)) (node (lf 1499317) (lf 9371909876321398472788) (lf 1499317) (lf 1499317)) (node (lf 131405532717199) (lf 1157555959674814538) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153058409375531192) (lf 7453376396575170412558) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14832607389) (lf 9371846801737359360040) (lf 14832607389) (lf 14832607389)) (node (lf 4094124085) (lf 1157503178955145228) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 8560027915313891016712) (lf 5973385241) (lf 5973385241)) (node (lf 3440925) (lf 882790197279359002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454791) (lf 9371648630159615164432) (lf 1071946879053185060) (lf 92918464454791)) (node (lf 128104984289417) (lf 8855419035764380090414) (lf 128104984289417) (lf 128104984289417)) (node (lf 118211393167559) (lf 1044923634571608090) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 7231862344203410636812) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 96217938927759) (lf 6641539518842936737816) (lf 8560199070791429079082) (lf 96217938927759)) (node (lf 25841409253391) (lf 9298239979323086733370) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 891806189405683745) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017433774) (lf 6272586617472006963214) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 117659959279750) (lf 9371702681051725103134) (lf 1044946172144058442) (lf 117659959279750)) (node (lf 12416622757) (lf 9372062999808240975958) (lf 12416622757) (lf 12416622757)) (node (lf 7583965261) (lf 141303217029230) (lf 7583965261) (lf 7583965261)) (node (lf 68727329366077) (lf 78073110872078) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966841503) (lf 9372026945722454507560) (lf 14966841503) (lf 14966841503)) (node (lf 16980091061) (lf 891801246301208588) (lf 16980091061) (lf 16980091061)) (node (lf 6241869899) (lf 7305676339897124077576) (lf 6241869899) (lf 6241869899)) (node (lf 3359031) (lf 1071941381092163610) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476770955) (lf 7895981161854204739600) (lf 8707745999584586399782) (lf 11476770955)) (node (lf 102815948431499) (lf 9371873829932193398836) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745221) (lf 891802890870751265) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 8781397853597086302220) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 9371846792941266337816) (lf 1062942978467528746) (lf 9346855575561)) (node (lf 131403384971407) (lf 8855419050058031251528) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 141298653626410) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818464107210014928) (lf 8560027918612425900046) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738724379) (lf 9371864810638310735902) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655833) (lf 141300800765985) (lf 3825655833) (lf 3825655833)) (node (lf 5839167571) (lf 630578722541502472) (lf 5839167571) (lf 5839167571)) (node (lf 1153061708313116862) (lf 738675006787321882) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3490021413) (lf 7527172396562072010796) (lf 3490021413) (lf 3490021413)) (node (lf 17114325179) (lf 738668412871671822) (lf 17114325179) (lf 17114325179)) (node (lf 999920078253801626) (lf 891787498513547272) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457359) (lf 747687703600218148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 41784394776589) (lf 9150485859658302554128) (lf 909818392113397798) (lf 41784394776589)) (node (lf 26941055082509) (lf 9298140897932261146678) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1071946882073083940) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930637) (lf 8707745985290935238668) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697043081) (lf 6862900449926877265948) (lf 1044942872669470788) (lf 114908697043081)) (node (lf 3288702993) (lf 9372026965513663807564) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330887) (lf 141300532396102) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826975031351) (lf 7305676343195658960910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983952629915) (lf 9150368779262130241576) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622825) (lf 1157532865501102088) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 6272586614173472079880) (lf 1761367) (lf 1761367)) (node (lf 3375377) (lf 7231889373497756303386) (lf 3375377) (lf 3375377))) (node (node (lf 100067236446375) (lf 9372026947921477763116) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564857) (lf 141296774299662) (lf 1564857) (lf 1564857)) (node (lf 14832853149) (lf 8707908112678497615880) (lf 14832853149) (lf 14832853149)) (node (lf 3506545) (lf 7453367401470543560740) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1630343) (lf 7822104113566684741648) (lf 1044925280483426340) (lf 1630343)) (node (lf 92919941079177) (lf 9298077843139431333934) (lf 92919941079177) (lf 92919941079177)) (node (lf 5637767237) (lf 891797393312587802) (lf 5637767237) (lf 5637767237)) (node (lf 14967038159) (lf 6272586616372495335436) (lf 14967038159) (lf 14967038159))) (node (node (lf 43433863553039) (lf 6641530511643681980440) (lf 8707746001783609655338) (lf 43433863553039)) (node (lf 6936768500368374268044) (lf 9371873833230728282170) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113263389532298) (lf 1157554857747251238) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856700463) (lf 76973733462028) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429708441) (lf 8043744272225569259548) (lf 8781695123058330501190) (lf 14429708441)) (node (lf 1482805) (lf 9298239993616737894484) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 141303082745938) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523571259) (lf 8781541969884674048014) (lf 8523571259) (lf 8523571259))) (node (node (lf 52228882915343) (lf 9150512894450206359592) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074925) (lf 1157515273583230988) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 738665113598590984) (lf 14564384981) (lf 14564384981)) (node (lf 3359007) (lf 8707755000186771390490) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261111943) (lf 7379409277394614468624) (lf 7305676356389798494246) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 9298239972726016966702) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 963883583378350214) (lf 1071945232335880218) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105567) (lf 8560027917512914272268) (lf 2105567) (lf 2105567))) (node (node (lf 113810124955787) (lf 7600770210677578252312) (lf 909820591136653354) (lf 113810124955787)) (node (lf 61026049777679) (lf 9372080998813587701818) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468941) (lf 909820591874850858) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946225) (lf 693632413443768334) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028833030774792) (lf 8043564129339985739806) (lf 1062977062656868434) (lf 10330573028833030774792)) (node (lf 65425170161703) (lf 9372026973210245202010) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965201) (lf 5682227753418909384712) (lf 7583965201) (lf 7583965201)) (node (lf 140754468831420) (lf 1044913186661007374) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 270365) (lf 7527055302971760164908) (lf 270365) (lf 270365)) (node (lf 4228341815) (lf 88520081948684) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 8707628889501600137224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440961) (lf 8781695098869074690074) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624270987) (lf 7379481334988652527632) (lf 7453376409769309945894) (lf 13624270987)) (node (lf 95669055742090) (lf 9372062981116543303732) (lf 95669055742090) (lf 95669055742090)) (node (lf 99135754527527676485877768) (lf 909817289648668705) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 7305676342096147333132) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 7896161310237346398232) (lf 7453376426261984362564) (lf 44531361898505)) (node (lf 131404458745999) (lf 9298239987019668127816) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 1157536168062566468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818463007429755056) (lf 738668412133474318) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6107389979) (lf 8855419026968287068190) (lf 6107389979) (lf 6107389979)) (node (lf 8120639541) (lf 17247928353) (lf 8120639541) (lf 8120639541)) (node (lf 1744981) (lf 6272532570977943535624) (lf 1744981) (lf 1744981)) (node (lf 1056889) (lf 738675009069023258) (lf 1056889) (lf 1056889))) (node (node (lf 98967590600869) (lf 8043699245025388494892) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819226783) (lf 765690004797399054) (lf 12819226783) (lf 12819226783)) (node (lf 6241869901) (lf 891787500795248648) (lf 6241869901) (lf 6241869901)) (node (lf 3375457) (lf 747687705881919524) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112709673787531) (lf 9371864802941729341456) (lf 91267250405414) (lf 112709673787531)) (node (lf 90673421238059478307651596) (lf 9298276005921082507318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560226109437932765320) (lf 765703198936973345) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68177238007884) (lf 891789697536802828) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 7674638256168252850316) (lf 7379454319987958022172) (lf 8781695121958818873412) (lf 7674638256168252850316)) (node (lf 7583703057) (lf 8043744299713359953998) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 1071965570347876385) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69277219209270) (lf 8707628892800135020558) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 51129237069837) (lf 9371765736944066543656) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124075) (lf 1157536164036034568) (lf 4094124075) (lf 4094124075)) (node (lf 65427317907539) (lf 693629114908885000) (lf 65427317907539) (lf 65427317907539)) (node (lf 3490065) (lf 8560054946807259938842) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 7822230230848925761582) (lf 1384489) (lf 1384489)) (node (lf 1548473) (lf 1157554856136638478) (lf 1548473) (lf 1548473)) (node (lf 16980353229) (lf 1071931486024613896) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 8781532974780047196196) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 40133852274697) (lf 9150269686876188377104) (lf 90167872995364) (lf 40133852274697)) (node (lf 101716168335497) (lf 9150512897748741242926) (lf 101716168335497) (lf 101716168335497)) (node (lf 14228717765) (lf 909811792090505242) (lf 14228717765) (lf 14228717765)) (node (lf 14966972575) (lf 693631313932140556) (lf 14966972575) (lf 14966972575))) (node (node (lf 42884040622095) (lf 7600761203478323494936) (lf 7453376411968333201450) (lf 42884040622095)) (node (lf 8707709974640019669132) (lf 9150548933142830039098) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 1157555957258895398) (lf 44535388921925) (lf 44535388921925)) (node (lf 69276682272814) (lf 8781713105571002810380) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 12282224775) (lf 9298140883638609985564) (lf 1071965570885075014) (lf 12282224775)) (node (lf 11363716799950966136868) (lf 8855419057754612645974) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092566125297806) (lf 1157554862176436328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8456454202) (lf 8560199055398266290190) (lf 8456454202) (lf 8456454202))) (node (node (lf 86441664369572614550798350) (lf 8855401018067335692328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389107757) (lf 765700456734605324) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 7453232278088559411208) (lf 14564368585) (lf 14564368585)) (node (lf 3506473) (lf 909811792627712026) (lf 3506473) (lf 3506473)))) (node (node (node (lf 110512261243017) (lf 9297870661063897497616) (lf 8707628905994274553894) (lf 110512261243017)) (node (lf 1400875) (lf 9372080992216517935150) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 84670314455066) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 738667312621846540) (lf 2105565) (lf 2105565))) (node (node (lf 113811198828687) (lf 8855148807692109463576) (lf 93466273660970) (lf 113811198828687)) (node (lf 131403519221931) (lf 9371864833728054919240) (lf 131403519221931) (lf 131403519221931)) (node (lf 121509793849541) (lf 93467146076202) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991730552880) (lf 693632415725469710) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12416393353) (lf 8043618172535514284062) (lf 1071986461069115474) (lf 12416393353)) (node (lf 1515703) (lf 9298276037806919712880) (lf 1515703) (lf 1515703)) (node (lf 14027448465) (lf 7231754255613330292744) (lf 14027448465) (lf 14027448465)) (node (lf 8523800687) (lf 1062927585304739854) (lf 8523800687) (lf 8523800687))) (node (node (lf 1319069) (lf 9297942734051098345516) (lf 1319069) (lf 1319069)) (node (lf 4228309023) (lf 1157554856002420748) (lf 4228309023) (lf 4228309023)) (node (lf 6107586587) (lf 7305793433487435923464) (lf 6107586587) (lf 6107586587)) (node (lf 3547567) (lf 1062934182374506522) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7453250302387237781643) (lf 9371729694952907980816) (lf 8781541983078813581350) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 8855337975369133785142) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 90170758676516) (lf 128106595147973) (lf 128106595147973)) (node (lf 65977744687144) (lf 8707628891700623392780) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 82209907429036952849072136) (lf 9298140881439586730008) (lf 8781541999571487998020) (lf 82209907429036952849072136)) (node (lf 8781505959783715651726) (lf 9372081006510169096264) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 1157555959272161348) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329169461) (lf 7453232281387094294542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558603) (lf 9298239963929923944478) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416639157) (lf 725157614459142152) (lf 12416639157) (lf 12416639157)) (node (lf 64327403610181) (lf 639585919380340744) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105593) (lf 7305658335394219212826) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 8855364991469339918380) (lf 1368103) (lf 1368103)) (node (lf 516153) (lf 882794047180668942) (lf 516153) (lf 516153)) (node (lf 8389369941) (lf 8781559980984648679432) (lf 8389369941) (lf 8389369941)) (node (lf 3490145) (lf 7453250307880231714852) (lf 3490145) (lf 3490145)))) (node (node (node (lf 95118293082253) (lf 9371900831738748370960) (lf 1044926380800540710) (lf 95118293082253)) (node (lf 103915460059301) (lf 8855337977568157040698) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 1157532867514368038) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 891789699818504204) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 18388500506) (lf 7895990175650529263644) (lf 909835981883523142) (lf 18388500506)) (node (lf 16174686383) (lf 9150566958536455831630) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967751) (lf 111056177938465) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077785) (lf 7305793436785970806798) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10478164998020239958028) (lf 9150422822457658785832) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685107371) (lf 141296371646472) (lf 12685107371) (lf 12685107371)) (node (lf 14967038151) (lf 693629117190586376) (lf 14967038151) (lf 14967038151)) (node (lf 3375385) (lf 765696606967513114) (lf 3375385) (lf 3375385))) (node (node (lf 57727112241189) (lf 9150404811357684154414) (lf 57727112241189) (lf 57727112241189)) (node (lf 1515697) (lf 141296774594574) (lf 1515697) (lf 1515697)) (node (lf 6376087631) (lf 6272532573176966791180) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 891802891676336164) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1122439) (lf 5756068777307456864272) (lf 891802894092255268) (lf 1122439)) (node (lf 31338833158153) (lf 9297996778346138517550) (lf 31338833158153) (lf 31338833158153)) (node (lf 2105505) (lf 1157516374034399258) (lf 2105505) (lf 2105505)) (node (lf 6376054815) (lf 8559928838321111941132) (lf 6376054815) (lf 6376054815))) (node (node (lf 918820095555379338) (lf 9372026932528314974224) (lf 1071947978564812838) (lf 918820095555379338)) (node (lf 130303739125901) (lf 8855355991966666555450) (lf 130303739125901) (lf 130303739125901)) (node (lf 6040436811) (lf 909818389160312865) (lf 6040436811) (lf 6040436811)) (node (lf 138554573168812) (lf 8781559983183671934988) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 12080873624) (lf 8043618171436002656284) (lf 909835984299442246) (lf 12080873624)) (node (lf 16174686377) (lf 9372026966613175435342) (lf 16174686377) (lf 16174686377)) (node (lf 113813078204559) (lf 1062960569982205985) (lf 113813078204559) (lf 113813078204559)) (node (lf 140754200363224) (lf 8781532962685419290638) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 121506572230797) (lf 7896107275837910876200) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911211163) (lf 141296371925000) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401625) (lf 7305649318299359805448) (lf 5973401625) (lf 5973401625)) (node (lf 3522841) (lf 8707745992987516633114) (lf 3522841) (lf 3522841)))) (node (node (node (lf 39585103085577) (lf 6420169578360718196752) (lf 8781713118765142343716) (lf 39585103085577)) (node (lf 101716168319113) (lf 9371900848231422787630) (lf 101716168319113) (lf 101716168319113)) (node (lf 5235081287) (lf 88521021472794) (lf 5235081287) (lf 5235081287)) (node (lf 778321) (lf 693631316348059660) (lf 778321) (lf 778321))) (node (node (lf 87420906365063) (lf 6198817661073102192664) (lf 891806192492920874) (lf 87420906365063)) (node (lf 61026184060971) (lf 9298140900131284402234) (lf 61026184060971) (lf 61026184060971)) (node (lf 59929625469003) (lf 882798996258062378) (lf 59929625469003) (lf 59929625469003)) (node (lf 139654084812974) (lf 76973733740556) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 117658348617862) (lf 9372080982320913285148) (lf 111058593923146) (lf 117658348617862)) (node (lf 12685058213) (lf 9298239994716249522262) (lf 12685058213) (lf 12685058213)) (node (lf 7583965263) (lf 1157555961956515948) (lf 7583965263) (lf 7583965263)) (node (lf 8389501021) (lf 1044913185855520782) (lf 8389501021) (lf 8389501021))) (node (node (lf 105014032031887) (lf 9298140890235679752232) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091067) (lf 882782501436162060) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 747672312719130632) (lf 16711884953) (lf 16711884953)) (node (lf 3359023) (lf 909811795043631130) (lf 3359023) (lf 3359023)))) (node (node (node (lf 900812294652559497) (lf 6420241635954756255760) (lf 7453367402570055188518) (lf 900812294652559497)) (node (lf 3892690987) (lf 9371846808334429126708) (lf 3892690987) (lf 3892690987)) (node (lf 48933166964745) (lf 765702099425329185) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105553) (lf 747674509460684812) (lf 2105553) (lf 2105553))) (node (node (lf 7600842271574581174406) (lf 8043618169236979400728) (lf 1044928579958013994) (lf 7600842271574581174406)) (node (lf 131403384971431) (lf 9371900862525073948744) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1157554858015686698) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074417) (lf 7305649321597894688782) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50029859676187) (lf 9371846796239801221150) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292327) (lf 88521021857818) (lf 12819292327) (lf 12819292327)) (node (lf 14027399313) (lf 8707493781512778776584) (lf 14027399313) (lf 14027399313)) (node (lf 115457138711701987074490430) (lf 7231862351899992031258) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 28590255439909) (lf 8043618180232095678508) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819325111) (lf 1157509776159227918) (lf 12819325111) (lf 12819325111)) (node (lf 122060556427466) (lf 8781532959386884407304) (lf 122060556427466) (lf 122060556427466)) (node (lf 3391821) (lf 7231871364596804927524) (lf 3391821) (lf 3391821)))) (node (node (node (lf 42334217805837) (lf 9297996761853464100880) (lf 8707773021182350671910) (lf 42334217805837)) (node (lf 33538124898317) (lf 9371873831031705026614) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147913) (lf 1157552658589745188) (lf 128106595147913) (lf 128106595147913)) (node (lf 136355079848104) (lf 7453367388276404027404) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 114908697059465) (lf 9372080980121890029592) (lf 8781560013969997512772) (lf 114908697059465)) (node (lf 3288719377) (lf 9298140910026889052236) (lf 3288719377) (lf 3288719377)) (node (lf 43435743043599) (lf 1157536168196784198) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511255) (lf 747675611254013966) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073868939) (lf 7379481348182792060968) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 765700456466169864) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 639585921796259848) (lf 14564368581) (lf 14564368581)) (node (lf 3514795) (lf 8781397861293667696666) (lf 3514795) (lf 3514795))) (node (node (lf 3624255527) (lf 9298140892434703007788) (lf 3624255527) (lf 3624255527)) (node (lf 401441) (lf 1157536164438687758) (lf 401441) (lf 401441)) (node (lf 14832853205) (lf 1071931485487513608) (lf 14832853205) (lf 14832853205)) (node (lf 3441009) (lf 765702104391434276) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 11208351879) (lf 6862873421732043227152) (lf 8781559996377811468324) (lf 11208351879)) (node (lf 89464347826477860678565896) (lf 9150485876150976970798) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 46184589230149) (lf 882794047985975322) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967070927) (lf 639588120819515404) (lf 14967070927) (lf 14967070927))) (node (node (lf 1171471) (lf 6198808653873847435288) (lf 7453367404769078444074) (lf 1171471)) (node (lf 103915460010125) (lf 8043708259921224646714) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416439435) (lf 91268122820646) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 1062926485121810444) (lf 1957999) (lf 1957999))) (node (node (lf 14228553884) (lf 9371846795140289593372) (lf 108859436449862) (lf 14228553884)) (node (lf 1532085) (lf 8855419056655101018196) (lf 1532085) (lf 1532085)) (node (lf 131406606491847) (lf 141300801110090) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523849819) (lf 891790797048430606) (lf 8523849819) (lf 8523849819))) (node (node (lf 8117414157133615939724) (lf 9298077839840896450600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124077) (lf 725164211797442572) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 8707601867903835865096) (lf 8120901705) (lf 8120901705)) (node (lf 3473693) (lf 7453376403172240179226) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110510650499207) (lf 6198817656675055681552) (lf 1071946879187402788) (lf 110510650499207)) (node (lf 128105521160329) (lf 9150566940944269787182) (lf 128105521160329) (lf 128105521160329)) (node (lf 113812943986823) (lf 1157552657918656538) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 7305649320498383061004) (lf 1827037) (lf 1827037))) (node (node (lf 113810124972175) (lf 6862900447727854010392) (lf 8707773023381373927466) (lf 113810124972175)) (node (lf 61026049810471) (lf 9372026955618059157562) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 891806193365336106) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 7231817309306648477710) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 6862963501421172195358) (lf 8781713139655863271498) (lf 1253401)) (node (lf 12685058213) (lf 9372081014206750490710) (lf 12685058213) (lf 12685058213)) (node (lf 5436448785) (lf 141303217045614) (lf 5436448785) (lf 5436448785)) (node (lf 114852675792886373586534460) (lf 78073245089806) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843104910) (lf 9298275998224501112872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12684992669) (lf 891789700690919436) (lf 12684992669) (lf 12684992669)) (node (lf 6376087635) (lf 7453250292487068925960) (lf 6376087635) (lf 6376087635)) (node (lf 3424567) (lf 84670180638746) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624254603) (lf 8043555114444149587984) (lf 8781532975879558823974) (lf 13624254603)) (node (lf 102816082649227) (lf 9298239976024551850036) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933166948361) (lf 891802896977936420) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 747674511742386188) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854093) (lf 9371864807339775852568) (lf 1071950177588068394) (lf 26939175854093)) (node (lf 105015105872015) (lf 9150566955237920948296) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 93466407551009) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107210014896) (lf 8707601871202370748430) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3959676955) (lf 8043708244528061857822) (lf 3959676955) (lf 3959676955)) (node (lf 8120639543) (lf 141302814277665) (lf 8120639543) (lf 8120639543)) (node (lf 6107603027) (lf 5682236760618164142088) (lf 6107603027) (lf 6107603027)) (node (lf 2105473) (lf 8560027925209495666714) (lf 2105473) (lf 2105473))) (node (node (lf 28590255439909) (lf 8855337969871575646252) (lf 28590255439909) (lf 28590255439909)) (node (lf 12819292335) (lf 1157515273717448718) (lf 12819292335) (lf 12819292335)) (node (lf 120960977551514) (lf 8560181037701221892104) (lf 120960977551514) (lf 120960977551514)) (node (lf 3391829) (lf 8560036937906308562980) (lf 3391829) (lf 3391829)))) (node (node (node (lf 41784394874893) (lf 9371846788543219826704) (lf 1044926379995054118) (lf 41784394874893)) (node (lf 33538124849165) (lf 9371927874227233570870) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 1157555957124677668) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 8781532961585907662860) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114910844559497) (lf 7600770212876601507868) (lf 1062957271447388228) (lf 114910844559497)) (node (lf 7583703085) (lf 9298276018015710412876) (lf 7583703085) (lf 7583703085)) (node (lf 52232104501263) (lf 1157552660871446598) (lf 52232104501263) (lf 52232104501263)) (node (lf 69277286588502) (lf 7453250295785603809294) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 981886983818403978) (lf 7379517376979811090472) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16711622809) (lf 891801246032773128) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 7231817306008113594376) (lf 65426915254355) (lf 65426915254355)) (node (lf 3408145) (lf 7305676349792728727578) (lf 3408145) (lf 3408145))) (node (node (lf 95668787273862) (lf 9298276000423524368428) (lf 95668787273862) (lf 95668787273862)) (node (lf 1564849) (lf 1044913185855119374) (lf 1564849) (lf 1564849)) (node (lf 14832804045) (lf 8781695088973470040072) (lf 14832804045) (lf 14832804045)) (node (lf 3539313) (lf 882795692421578788) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 13356032135) (lf 7895891089861657165840) (lf 1062939679261343780) (lf 13356032135)) (node (lf 128104447402149) (lf 9371864819434403758126) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 891801247240732698) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 7231817308207136849932) (lf 17114587351) (lf 17114587351))) (node (node (lf 43433863667727) (lf 6862891440528599253016) (lf 8781532978078582079530) (lf 43433863667727)) (node (lf 8707709976289488486564) (lf 8043735281518988918842) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860459298954) (lf 1071947978161569825) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826438094895) (lf 8707908114877520871436) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282175623) (lf 9298122869240100470812) (lf 1044943972986585158) (lf 12282175623)) (node (lf 64325255864357) (lf 9372026969911710318676) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297862) (lf 141303216980050) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8456732762) (lf 891790799330131982) (lf 8456732762) (lf 8456732762))) (node (node (lf 10551816850933027127310) (lf 9371873823335123632168) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 4094074909) (lf 747686058225090572) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 6272640657369000624136) (lf 14564384969) (lf 14564384969)) (node (lf 3408159) (lf 8781541976481743814682) (lf 3408159) (lf 3408159)))) (node (node (node (lf 92919001391241) (lf 7526983229984559317008) (lf 7453250308979743342630) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 9372026949020989390894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 113263121064070) (lf 1157555956453589018) (lf 113263121064070) (lf 113263121064070)) (node (lf 1826977) (lf 8707601870102859120652) (lf 1826977) (lf 1826977))) (node (node (lf 113811198697611) (lf 7822131139562495524888) (lf 1044928579018309674) (lf 113811198697611)) (node (lf 91277957943850287122137102) (lf 8855355999663247949896) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 1157536166317735978) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991999184976) (lf 8559982882616152113166) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1253513) (lf 8043591150937750011934) (lf 1071984262045827154) (lf 1253513)) (node (lf 1396149973103861798) (lf 9298276025712291807322) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 14027448525) (lf 6051162634893771505672) (lf 14027448525) (lf 14027448525)) (node (lf 140754468700348) (lf 1044913186795225102) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 270361) (lf 7600842279266732589100) (lf 270361) (lf 270361)) (node (lf 4228341807) (lf 76974471659532) (lf 4228341807) (lf 4228341807)) (node (lf 6376087579) (lf 8781415865796572561416) (lf 6376087579) (lf 6376087579)) (node (lf 3473729) (lf 1044919783730774042) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11476885643) (lf 7527055287578597376016) (lf 891803991187963942) (lf 11476885643)) (node (lf 102266125508746) (lf 8043618185729653817398) (lf 102266125508746) (lf 102266125508746)) (node (lf 99135754527527676485861384) (lf 909817293339967524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 65978214719560) (lf 7453250294686092181516) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 44533509398537) (lf 9298113859841822457880) (lf 891820483862380612) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 9372026963314640552008) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132620) (lf 141300398178372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867093) (lf 6272640660667535507470) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421711769739) (lf 9150566932148176764958) (lf 87421711769739) (lf 87421711769739)) (node (lf 3825541145) (lf 17247944737) (lf 3825541145) (lf 3825541145)) (node (lf 64327403610195) (lf 7231763262812585050120) (lf 64327403610195) (lf 64327403610195)) (node (lf 1056881) (lf 738675009203240986) (lf 1056881) (lf 1056881))) (node (node (lf 11544101029) (lf 9150503889449974857772) (lf 11544101029) (lf 11544101029)) (node (lf 17114325167) (lf 765700456868823054) (lf 17114325167) (lf 17114325167)) (node (lf 8389369947) (lf 909801897023062024) (lf 8389369947) (lf 8389369947)) (node (lf 3408225) (lf 747687706016137252) (lf 3408225) (lf 3408225)))) (node (node (node (lf 95118293049483) (lf 7896134284241535614992) (lf 91267384623142) (lf 95118293049483)) (node (lf 90673421238059478307602444) (lf 9372062982216054931510) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262138234951729288) (lf 765703206922960934) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68177238007852) (lf 8560181039900245147660) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 7674638256168252850312) (lf 9371720694350722990108) (lf 1044942873609175108) (lf 7674638256168252850312)) (node (lf 11879702701) (lf 9298122896727891165262) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 1157555959406379078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039929) (lf 8781415869095107444750) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962124) (lf 7379535391378320605224) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341803) (lf 74772293885960) (lf 4228341803) (lf 4228341803)) (node (lf 65426781003847) (lf 8559982879317617229832) (lf 65426781003847) (lf 65426781003847)) (node (lf 3358995) (lf 8707628899397204787226) (lf 3358995) (lf 3358995))) (node (node (lf 26940786663461) (lf 9297969756748374245422) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548465) (lf 1071934784021995534) (lf 1548465) (lf 1548465)) (node (lf 14832738461) (lf 5682236762817187397644) (lf 14832738461) (lf 14832738461)) (node (lf 3473785) (lf 882795694703280164) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 40134926016521) (lf 9297843639466133225488) (lf 8707908128071660404772) (lf 40134926016521)) (node (lf 128105521160359) (lf 9298086850338686091310) (lf 128105521160359) (lf 128105521160359)) (node (lf 14228750533) (lf 909815645750247450) (lf 14228750533) (lf 14228750533)) (node (lf 17114587295) (lf 8559982881516640485388) (lf 17114587295) (lf 17114587295))) (node (node (lf 42884040736783) (lf 7895909108658213191704) (lf 891806190211219498) (lf 42884040736783)) (node (lf 8707709976289488437388) (lf 9298122885732774887482) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162635) (lf 141298385190950) (lf 59928820162635) (lf 59928820162635)) (node (lf 140203907735759) (lf 1062926485658894348) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429708423) (lf 9371927859933582409756) (lf 1044946171204354122) (lf 14429708423)) (node (lf 1387172460931514421) (lf 9150566962934502342742) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 8781650092566125265038) (lf 1071984262045827105) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2072701) (lf 8707773007988211138574) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613844549646) (lf 9150548923247225389096) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8389107741) (lf 765688911124316172) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 747672310437429256) (lf 16711885013) (lf 16711885013)) (node (lf 3522857) (lf 8560199061995336056858) (lf 3522857) (lf 3522857)))) (node (node (node (lf 756688309946753158) (lf 9371657637358869921808) (lf 8781415882289246978086) (lf 756688309946753158)) (node (lf 32438747504683) (lf 9371765743541136310324) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453701) (lf 88521021767706) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 6272640659568023879692) (lf 1810593) (lf 1810593))) (node (node (lf 6420178585566483398790) (lf 9150296712871999160344) (lf 93466407878698) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 8855365006862502707272) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 141298653347882) (lf 130305886871749) (lf 130305886871749)) (node (lf 111225898279994892218925104) (lf 693632415859687438) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14563877001) (lf 9297996769550045495326) (lf 129750157590610) (lf 14563877001)) (node (lf 12416639143) (lf 9372063014101892137072) (lf 12416639143) (lf 12416639143)) (node (lf 14027432137) (lf 7305541231908302716936) (lf 14027432137) (lf 14027432137)) (node (lf 8523800671) (lf 1071934784559497230) (lf 8523800671) (lf 8523800671))) (node (node (lf 1319065) (lf 9371729710346070769708) (lf 1319065) (lf 1319065)) (node (lf 8523341879) (lf 1157555955514064908) (lf 8523341879) (lf 8523341879)) (node (lf 6107521051) (lf 7453367386077380771848) (lf 6107521051) (lf 6107521051)) (node (lf 3424585) (lf 1071941381495046170) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155085) (lf 9371765723749927010320) (lf 891803993469665318) (lf 1155085)) (node (lf 59926672416811) (lf 9150485880549023481910) (lf 59926672416811) (lf 59926672416811)) (node (lf 110514274869385) (lf 90168611192868) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 8781415867995595816972) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849055752) (lf 9371927857734559154200) (lf 891820486278299716) (lf 82209907429036952849055752)) (node (lf 8781505959783715618958) (lf 8855365009061525962828) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 141300398456900) (lf 44535523139599) (lf 44535523139599)) (node (lf 68177774944340) (lf 747675608972312590) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 120407060603019) (lf 9372026940224896368670) (lf 120407060603019) (lf 120407060603019)) (node (lf 12416639145) (lf 725164211529007112) (lf 12416639145) (lf 12416639145)) (node (lf 64327672045637) (lf 8559928836122088685576) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105585) (lf 7453232287984164061210) (lf 2105585) (lf 2105585))) (node (node (lf 30239724216359) (lf 9298086849239174463532) (lf 30239724216359) (lf 30239724216359)) (node (lf 516145) (lf 882783600947789838) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 909801899304763400) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 765702102109732900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479126669) (lf 9298122862643030704144) (lf 1044926380934758438) (lf 112710479126669)) (node (lf 95119232770189) (lf 9150485882748046737466) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033081294923) (lf 891803990382395425) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091565) (lf 891789699952721932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147990681) (lf 8043600157037493141532) (lf 8560199086184591867974) (lf 12147990681)) (node (lf 11879686313) (lf 9298140911126400680014) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 111059332120650) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306077753) (lf 7453367389375915655182) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361549) (lf 9297996775047603634216) (lf 10537361549) (lf 10537361549)) (node (lf 12685107355) (lf 1157552656710696968) (lf 12685107355) (lf 12685107355)) (node (lf 122060287959238) (lf 693629117324804104) (lf 122060287959238) (lf 122060287959238)) (node (lf 3408153) (lf 7305793443383040573466) (lf 3408153) (lf 3408153))) (node (node (lf 26940786663433) (lf 9371765740242601426990) (lf 26940786663433) (lf 26940786663433)) (node (lf 1515681) (lf 738675003700289562) (lf 1515681) (lf 1515681)) (node (lf 8523604059) (lf 7231763265011608305676) (lf 8523604059) (lf 8523604059)) (node (lf 3441021) (lf 8560181053094384680996) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p42075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c91c8b86a47b074433152398eb21d7453b8a690b161d6c53c86d70e9e1c143f987630ee21d7c53992290cda299433789c3063a191c31e923714de13642378d2294df017c040885f037229ba914c31d0eb21d7453b875f14e61d6c53c874f17023474233846f246e48e43f387630fe648ec9148a690dae162c38252298eb21d7453b831d170248ec68e846719e610f49148585085148ee1ac835b12ea00f44625229863a2e0468e846708de1d643af8a73246e48e43f387630fe61e045a8875d14ee1d6c53c874f0e0a1b6451f8133245148e618e87590ebe29cc3a786470c7a18d435f86b90a5a149c29a868f14ca299c42f84d901c2147a91bc2f305ea25d401d885ea45f0c743ac875f14e61d6c53c841714ca19b45c0846f1a3929be29a80de863b1d643ae8a770ebe1d6c321863d0d0a0c742c5858f14d2298420b856a863b1d7c3ad86850eb21d7453b8a790c8618f431a831d0dae1b645348a3f0ad6040c08284bf118a24040db85e5073e48bc3b0878b02f205042e48a6f246b16f4919c5bf1a0148be3ac875d14ee0d6c0db922d8efe04c218ec31d0cd61d643ae8a770ebe29cc3ad8a790e9e191c2038405245a24040da85e5073e48ac39783e306b20d6c3fd880112ea23143b087670fca1e4435f817d0a6214d402f8a6110be00f407c522d8ebe1d6c3428687063a19ac3ac875d14ee29cc3a7922d0e0a1fc43f987f90ec21d8c3b387fb0fce1e1491788c5036e04d400c91c510be48c617a85350d7d48be3ad875914f21d3c08080ff14d228fc2ee83990e5d48b61ad8355118a03fc51f522b873e1794382872f0fe21ff43fd5229820623128e2c647080e101404080f88ac71b5c2c585dd0e0a158c8e287f0a42f1aec047868f05b90c763ac875f14e61d7453b864f14c219444ba864d0cd61d6c53c874f080a10043438685242e133c20b8a690dae177452d823b0386074451f839906aa0c7439787ab0fea1ffa52dc75b0eb229e43ae8a7714d21b5c3af8a730c9e29843288975006a00f452d91c10219485e3ac875f14e61d7453b864f14c219444ba864d0eb629e432386430c7a0fec2b5847b08e229a401e86d70212485c8e6522783a208ca912c05122b5488e533860b127548862f2817ca43f331c5de826318d148763af875b0d0d296e90c840714b647cc90ac0530005296e61d8bc10eb218f41fd8407031e24043238405127604940a2813714b603e490a885f00a6018405f82491385486e14d921980ae000a90bc17f1782485c3ad875914f2000c0ae815f14b61c4c53752178016004490acbfb0eb2191c2038405170e03dc066885ea427331c69382af192948460288170a41f012c001520d894a1212905c40507e6005c00882d6a41310141f98013001a0b5a903c015087548160288002a4071d7c3ad8684a4031d6430d864aa3ff17b40af818ea3fb0f2c0b181aea3f717642fd91f4a3f30bfc0e88230a3ef1d542c285fb0c59474e2c28755069e0eec37583e90e06474c3da51eb8a7e47aa8fad1d102f9476631a875923b147ce1f98635035d05760ae8002a3e31ea419051ef837a0e941e38408a3db0bdc14d51eb882e11ca4a1c5390c1e47944a1864b091247a62ce841e8dab1d7c2a286d4974b2e945d48408a3cf1d7c36a51e58bce17a420f51e3891214628f0c7b307d14776358869a928714e48ee864a9267250c04a80931265250e4a180911415477e0e8823aa3bb116c28c51db885e000a8ecc6a70a3d475e0258084a3ab1da43f051d38ec61fca8e8c62d0f161ff43eb51cb8ba6472a8dcd1b902ed473e3fe87a0a39717ec8e5431b876a0c6a8e6c1bd0bee020c0c751cb8b02152c31685610fae47163fe87ce8fbb1d9c3ee862c8f4b0e743d247cb8c6214623d2c5e10ce609dc25b87a50fbe1f2a18dc38d06920fa48e2831aa3931ff43d451c78472005c23c51c58f521ff43d951c391821b6445f51c185fe0ea40e88294a37f05f4190878d237b1fd43d551bb87520bfc20451b98f220fa43b387b898ef31dc63c8408a36f005c00151b5865a084c0ec51b38656041a8d8c4e721ad46be1cf91ae8e8f1d443a351af8ea617941f4817d0f6646b63fe878aa3571d5c35e91a987d21fa43f587b6a34f1d4c3ab8676a34b1ff43f2443388ba10ca8d1c04d04fe02128d0c75f0eb61d645858693160925f615782b517b125ee3238407080a020407a49778ebe1d744be89770c9e25ea8cfc2a1048d46761568246a3370cac0ec51998dd619542145197826e0422592c75f0eba2c928cac4e7090d464e3af875d0cc210f42134a718ebe1d74329865514e12c9632986551649464661b80fb1a2d463e3af875b23054636260841ea31703ec61b51878ebe1d6c8c35189800e000a8c3c2810d0d461622e8660a30712fc342518183fa072a8bfc2b503cd45f6698855b19c145ee69784e519f545e62218426a2ef12ac2425175800609340ed5173805e03da8b8c0e1000a0124061516f8dda28ea8b6cc5903fa34128b5cc4b03fa33628b4cc7103fa348a8b3c04922cb00440015163894612128b0c33103cd457e19581daa2bb1d7c3ac8a2d14621a44243515b801a000a8acc04922af001400151558092000a8a9c26503994546580869315f5453e3af8759058e1a9a8a6c2af048d452e66182af1a4145262728486a28f14c417986530d79) (q (ReplayFast.packedGroup 6 0x14c43ae8a770c9e1d6c53c831d138619bc3a782ef0d7e1f9c3b18781032a23141ad81b70b1e04c218ec759032a23143e3875f14e61d7453b80ad14c2193c18e875b14f2191c203840508020fec3f986d9147e2404532866d1a3a27fc14b829f020a013442f8003010e006401080f712ea003c8fc49ff8ebe1d740e8866890bf0c743ac875f14e61d6c53c866d17021d7453b80ad14c2193c68e8195118a0d6c2c785310e9e10141f98a5b0d7e1adc17482f305ea1a3c4ff897510be088407082de94b706dc92187e692031d643ae8a77032a23141ad81b7015a29842c7875f14e6240452d808110be0bd49228a6e94b724043ac875d14ee1d6c53c87f30db228fc0ca88c506b61d7c53980ad14c2193c2c78531063a191c31e840507f6136414f840b0386074422b89750f8a0bcc107893b8ed21e7a3f9c7590eba29dc0ca88c506b61d7c53980ad14c2193c2c78531063a1d6c53c874f0c8e18f469487050cda1fdc53287650f82240422b87f308161362480c759032a23140568a61003200748e2885e832b1f1c3ac875f14e61d7453b80ad14c2193c2c7831d0eb629e43a7840507f6296c49d8103020228fc480839906aa1c140ca87f1053e1d840e191f092771f1c3ac875d14ee1d6c49d8a7894b71f1c3ac875f14e61d7453b831d0eb629e44e1866f1a5224ee36c8103147d1fce02f87590ebe29cc3ae8a77015a2984327858f0a621d3c1ad87050fe61d8c0ca81b70ee2240403e885f05ea037a0cac05f0eb21d7c539875d14ee02b4530864f0b1e1d6c53c874f24560654336885f010229923e3c0ad083a1d6c3ac8a790eba29dc53486d70ebe29cc0568a610c9e0c74323863d08021f1c53284d309b2013c02f8d290cde270c040808310be240491b835906b60d544ba88c5147e000c018801323f11f1e336840d19b502b618e87590eba29dc3af8a730eb629e45358a650cda02b453484318dae34a2056c7590ebe29cc5358a650a5a1d6c53c866d0bc2296c00c831d0eba29dc3a786470c86490420580ad08f21934218893b10be0bd435f87e50ec21f1c25b80631202041451f86d91a5124ee3ac875f14e61d6c53c8a6b14ca19b452d8019063a191c203840501ee02a405589ff14ce1aac34a8d268863191c52d80190c8602b423c864d2482102c3ac875f14e629ac532852d0eb629e433685e10e9e101c202921b00be12dc3e387610fca1afc17a885f22aa03da056d24108160c743ac875f14e61d6c53c8a6b14ca19b45a8852d0bc2296c00c875d14ee1d3c202840107e6117400a8d1d0ca225d411d823903e6486c02f893b096e10c43e387610ede1f5c3f2862d015a217c04482f501b609fc90b40ad8eb2191c203840501ee02c40569222a4371d645358a6514b600643238407080a486a920c75914d6299452d80190c8e190c203840508e60054920921b81f2486c42f524194b60064321864708e6490449dc0150eb21d7c539875b14f229ac532866d14b6006418e8647080e1014025804923e603dc5fa893b10be024c533842d0259490652d80190c86191c914847294d7296c00c831d0c8e190c31e8a6b082e47ac269923b09b129ae3ac875f14e61d7453b8a6b12ea19441ac8a5b00320c743ad8a790e9e191c321863d14d21b5c2c585dd0e0a1fc43b087cf0aca102c26984d908e648ee0279229802a000a535c31d14d634a452d8019063a1d643ae8a770eb629e432386430c7a101c20284010dae1b645348a3f082e47ac08284d309b2013c0018011002e03dc8fc808494d7296c00c831d0eb21d7453b875f14e61d6c53c86470c8618f4200866f2482270c8e2885f2452134c26c847b08e6013c02f80830c9a240421881950db228fc8db91f888631d643ae8a770b0a29ac2188002832b1d6c3ac8a79073e17943af8a730a6a0bd40dc875d14ee1d3c2038194a46f1d6c3ac8a79073e17943af8a730a6a0bd40dc875d14ee1d3c20386d70b16065638287f10fe61d843b1878b0ee21f640bd80db0c5a05040ca808f23e624ea914c7590eb629e4920875d14ee1d3c205841714d21b5c2c585dd2452193438287f10ec21f3c2b252298eb61d6453c841714d21d7453b86d70ebe29cc52d80190cde270c18e86470c86101420083fb08f208e400b81f31a461ac469682c7247e0a6a52dc31d0eb21d7453b875f14e61d6c53c8405080248a4326865112ea296c5c0823b0cde270c0e88a3f0db22e1a52dc7590ebe29cc3ae8a77245219444ba9237247600f401a803b118a217c0db85930a6a296c532924924371d643af8a730eb629e4336831d0c7a101c20283fb177a018c03289011386486c0c74a5b8eb21d7c539875d14ee48a432889750076217c01e88c5006a48ec91b831d0c8e18f420383fb2496136426b8417249a296c4e18061120249460c7924f80b2000a926c75b0eb229e43ae8a7714d21b5c5e0524b8eb21d7c53985350eba29dc2c981b72493017c923c0df248b1dc4921c76324731e04099522f80f2000a914c31d0eb21d7c539875b14f2191c31e92290cde19b44e18a65248248e491784d900be0204041885f120206e417a85e5073e29bc3b787610f1605f2920c7590ebe29cc3ad8a790cda299433789c3063a1d7453b840508020fec1ac8355247625d451f81d123f20a7c009923f80f6000a91cc7590eba29dc534875b14f2) (ReplayFast.packedGroup 6 0x258c28c80b9016a000a3b5c75d0eb218f431a876b0b922ce23b5c5550eba1d643a791cb0c022cb44b18565822a04222b0c5270a6a1f4458488890a320294001439d8bba1d743ac863d0c6a1f543eb87d90ed61d843b187950f161f3c3c085650ac21b7452a85c716721c4c2de85b90b5e2acc0bc8c23124a056407f896311ca066c1ee813087271d743ac85dd0e9e0fec1ed839f07260e744928ab313e247340a0816102b2057459c89630c021f443ffc62d0faa1dac3ca819a8fa31d643ae875f167e191c31a85270a6a2c2444480ab0a310f8690184bf0816126c2ee874f0dae162c2b287cf0fa21d843b187d70ffe1cbc1f0874f19f2343c24184dd09c618b2916c05b000548ae09b88e6a44704d44e1817ca437101c0f981250166486a910c4070876049c05a921b82ae47ca90bc04b23e547c609b812a92271f1c2288912932333cc68a85771a5523163af875b0eb223144c88b4095e3013c00147f38fe6000a576c65513592b9667084a31a21296e328898c929b191c321847b0ebe1d743ac88e111ca25344664a49803e2dfa50bc75b0eb21d745a1875f1682191c321847b15ba193c00e8b7e93b71d743ad875916861bac59749918ce227ca462c75f0eb223124a6c64f0f8e3364489c44519dd24063af875d0c86191c23986690eb22b6c47289b100421f1a467c75f0eba19a43ac8b3f11c226b456b865500422dfa462c66d0ce627b243ac75f0eba191c32184730cc1064e0c992030eb21d7c576875b15e6231433789db0fe6000c8f8875f0eb22bb43ad8af3118a19bc4ed8ae9120201f443a81b914b619343ae8af10e9e486c572858b0dae485c3828a490ff203fc3b388cf0f0a04c2480c19324061d643af8aed0eb62bcc462866f13b61fcc0018ae900be296c3ae8af10e9e191c20384051226021c0da85e5073e05f43c589010ec2264433487b305e600bc07b80a9014e285c4a683c106b20fa290dca5b0c9a1d743ac8af10eb62bcc3a78101020a233c5248593242d24063238407080a100401689010461485e36c8399063e1c143d487fd0fe147c63ae875915e20d6c1a788cf022e02b28e9c0130005471e2dc8d0ea37f11bc20d51a58ebe1d741108662918b469457488c500054696003801324062e040c98c690eb2101420091a495d3064c90187590eb62bcc3af8aed0c7a101c20283fb053e276c337921f15d221d43f38913031e015c00180070326480c3af875915da1d6c57983fb080a0a7c4ed866f243e18f42038ae910ea1f9c489818f00ae000c5de8c6908022e040668bf5001e46961188c9503f62642574c19324061d7c3ac8aed0eb62bcc1fd8405053e276c337921f0c8e101c545c0f901ea29a6029915694b71d743ac8af10ebe2bb453489910ca2064c633920314b61fcc5454abd83f6324a545c0030026324c0fd800716fd29ce00d8b7e94d3064c9018a5b0fe61014200823b0466299e004800294b7064c90187590eba2bc43ad8af30ebe2bb431e8407080a10041fd89db0cde34743278651157a2644537823b007621d43f3891314b6487c90c818e94b70224462c04d009e012c46247a186e609120c9c32b03b2296c02f81c30eb21d74578875b15e61d7c576874f03262af42c785310c9e09dc4ed81d114921b641cc83550e0a1fc43b091f084ef0bbc337839d04ee1afc8d287a08327296c02f81c30eb21d6c579875f15da064c00c803b10ea06e417a853501be1dbc3b087a114ce29240e889db0cde0e7413b4a678eb2064c01e88cf007621d43ae8af10eb62bcc36c8a668327296c3ac875d15e21d6c57981930db21b5c5248ae503a204143238407080a0234045804901ed064e52d805f03861d743ac8af10eb62bcc3238407080a064c43a80f7009229a4489808b0bca0e7c0e88a4906aa29ae0da91be94d3296c90187590eb62bcc3af8aed00fa29a20c9d2030eb21d6c579875f15da064c0e88a6883271d7c3ac8aed0a6a0bd40dc8a5b00be070c3ae8af10eb62bcc3a78a4907320d5419087a90f561d843b1876f0f661e3406d83e9032648844894193811e1d64203817f23e625340c98c3a94cf1d743ac8af10b260d543ad8af3073206e40e183210f521d849164a5b8386480c3ae875915e21d7c576840507f6296c3278651157a2644532887514ce06e4535829b03a229243ae875915e20d543ad8af307321d7c57686511322193c55e920306421ea43b0877f14e6006401e88cf14ef164c09a4a738c9a101420082391a521ac48a78d2c94df191c3218405080200d48e34a6b94ce1d643af8aed24061d6c5798a6993b619bc6944a678eb21d74578875f15da296c3278abd0ca22644532887524061d6c57986d90dae292457281d113b61f9c082891294cb191c2038405007603e252dc75914b60cac5244a618ebe1d7410b866294b71d743ac8af10eb62bcc36c8b550732296c3af8aed0c8e101c20286630cc207d41158217087a03e464f887503c6079417a841123a6337c214845d19f1296e90187590eb62bcc68e8a3f8e42348a4ffc00f0005270e3c587fd0efd25d63b287e89203003c07b48c58eb21d6c579863d0c6a0fec1f9838b0b9a217e545871315d11fce20283fb053e013414b47e782e6096c3378061011a2ef23e3cb7116da110c5bf431d8fd61f020cac4050802455c11c40ad8eb21d7c53980ad14c2))) (q (ReplayFast.packedGroup 6 0x8ec11c85b10d0a1a1c8e28161052621bc52384d50db22f040668bfb0b8301544ff45b18eba1d6456d8b870db20cac52343998ebe1d743ac86470c8618d420384050802170423c841b083a12fc26780f90ed62cfc56d88890fa226c411c83990b622dc43e78b850fa6146435247cf8eba1d6432386350d1e1f3c28b8b088b631d743ac863d0c6a11245d88ced19ce03340098be3000601442e48c1b0b762ce21ccc401080a1d743ac875f167e191c321847915b6101c07c88890fa226c411c82f5037214c43a7863d0c6a33bc5bf8d1317761afc22380cd003a1f943f48bf111ca1d843b2800f020604043c587db000629544928051073217940bc85c90c5a16c459c47d18ca629223b5c6470c86170423c841d0836133c25f8635080a10043b585190a2e1f4c11c839d080210143e982390c8e101c07c864308f21d7c3ac8b7f1a461b643e88ad710de2634523815b020623323e9c75f0eb20b4c35347d19a2633bc3ac86430c6a15fc69285770fa11dae3af87590d4a1daa3e8c881003e26823b5c5c10c8e190c23c841d080a101c20d84cf01f21dac25f875f0eb21f1c3e88ad710de06e417a87d310021394480ccf90df233ea400cd0f0fc71be468847d38eb21d7c56b85270e9e34b467b8d0d0d761b6437e84e30fd2291c3b281050fb6243c2f2862c8fa31d7c3ac864f110e1f4422487cf17091f463af875919f22dc436c801d14a2040c47047cf889213945ba47c799de34142728d208ed71d7c3ac8ac3160e21e43278b7f1a46007436c88d3020629322e0c75f0eba1984015875f0eba1d6c3ac86430b822c648f586848b8300ac2e045d7873e05f22e0c64d0ebe1d6c3ac874f0c861a14343918f23d6471458b887d037214d417a86bf0fd21d943ed85d70b822c322ebc6430c6a15fa2e0c7590c7a18d42e085c7162517062eb91f6816b244c3e38cd308923362015c02b0dae02d4901849b0b82348c66f8cf90c4f110c20845c18936337c3af875d0cc2163621e84108ac3198401a8662873b1d7c3ac839d0c9e2bb21cec75f0eb2296c56b4161880a10048ef415b8ca229ca019c75f0eba1982015c0b5240617742aa875f0eba1d6459f839d005623942c68033021204342e0815b00be1314041807f02fe27c444482ef0c4e1d743ac874f0c8e18d420391f30a32258c584860b012618b406d87670fb5056e2e080010eba1d643a786470c7a101c20283fb09aa063c0a086270ac203d424c8b091112056c0b089631566182c04983b90ed318b40ce80b90fa915863ac875d0ebe2cfc3a786470c6a122459c856111120bd428f868f0d761fa43b287db0c5a17ec3008b2d023e258a313c75f0eb61004002800f120247e434345618c8e101c20285608b831d643ae875f167e191c20384050a4e14d43e88b09111213142b0c0ab01e900ce90180330aaa191c31e84d507c318f420383fb24a20422019d203245e1554084402b873a1d743ac80b524061774323863d080e1584492839f07c200ac00185c112c604dc01984d500f601d48eb804923e517063ae87590c8e18f420384050b8200643b484d500b2189c2458055178e2c2407a809311111da63ac875d0ebe2cfc02f807b00ea05f44f888890f1e0bbc29a80df0ecf1d943b945c18eb21d743af8b3f0e9e191c321863d0c6a11cc56d85890a6200cc26a805f009247d428c860b161100ce3ae87590c86191c2398adb00b2189c6098c1b088a2d82015c75d0eb224943af8b3f0e9e191c321811112c600ac2398adb023216242988b2d0c0e47d402f80330b8100ae3ac875d0222258c00089250c8e18d4002802b1612146424484c502d61702019c6470c7a1354000875d0eb20644019816b09122c222e0c6470c7a135423e875d0eb204444b180331612122459c81470c02304c0bc855b0f2617043b487d280671d743ac86470c86101c202802b08e603e456d8889023200340498b2d08462f8a015c7590eba1d7c59f802b000a00cc018888915b626c433480930ca62fc21f0c75d0eb2480c05a8561124a0e7c1ce85dd0e9e191c31e872f10021d9c3c8817d02f2017c26a862707c2000a313c1410eba1d64203848d00aa2ce48f9814712c515863ae87590c8e18f420383fb01fe295436e83e1000601e426a8059031d0f8667c8cdf0c8e190c1f0803308e50f863af875d0eb22b6c2228443170e348c0188668873b1d743ac81b5036e249447280ff16aa1b7452a40b5a40615543ae87590c8e101c20284cf083a0f8405a81b703722394444803901f102d63ae875907c2155420e9203099e02d4312862b0b02163459688e50ac205043ac875d0ebe2cfc3a786470c86101c20281370236045407c8479015a258c444864d077a0e722b0c75907c21d7405a8581165a1634472862b0c4a155420e9203099e12fc31e8635080e0fec0c789250b921d743ac8b390eb21d743af8b3f0e9e191c3218407080a04dc08d811501f211e40568963111219341de8147073b0bd435f819b07271f8c05cc8030f2902d63ae875907c21d7c59f9203097e102c2ee874f0c8e18d41c9839d016a158431640b5a406102c25f83e10aaa133c31e840707f6189c05a818f0ed502d63ae87590ebe191c31a80b5167202e44b1860b1612145c28c8051000602ec35340b982ca056c0018111021102d63ae87590c8e18d42fe86011612) (q (ReplayFast.packedGroup 6 0x1b5c58b817901a6463c2b540d382821d7c3ac863d0c6a173491a8b3481a3033c3b0878b01a2067c3ac875f01ae0fec20280d3053e27b431e864701be135c203806104d609cc4438c4901f20c8602d9188833f1d643af80d707f61014069829f13da18f432380df09ae101c5de921f00c2016c443918901f1037e06980d70ebe1d6420283fb0326037c14f89ed118a019c5de40df8326034c06787610f161d6c3ac875f168217940da80d70c8e101c20283fb0d1a0a542eb80631516221a06cc66b0c8e18f420283fb00ae016414d84d7118a064a069c1c3019e1d843d4875b0eb21d7c5a0839f0eba2cfc069832b14a1035602a800281a71b641aa832081a31d643af875b16820e7c2f281b502f9033e3ac875f036a1d7459f877f019e23842c9835b0261033e06b87590ebe191c2038405019e221c09b80f8819f1d643ae875f167e036459485850fae1e5c3ad8b410bca06d406b874f019e0f741a780ad022604dc4af86070c5a067c06a80d116b1033e3f887590ebe033c528875d167e0364594858501a61ecc3ad8b41073e06d43a783e912261c0437580ad0226257c1dc830b155d034e3af875907c60bc417689ad13da1d643ae875f167e1d3c489813701a61c1206cc7590ebe033c52887f10f661d6c5a0839f036a035c3ae8b3f0e9e191c2038405022a046c4af80ad069e0ef41f48913026e040c07c8b17110e162c17882ed0e0a26b44f680d38c9a0582067c7b30f2e1dfc3ad87590ebe2d041cf81b501ae1d7459f874f0c8e101c202835501b2238406f86250b0a2ca408a811b12be02b41de83e9033e023c07a888701a61d7c3ac83df019e067c08a895e81a71d643af875d167e037c2c78ad70b0a2ca4312877f01b223841aa87b30f2e1d6c5a0839f036a035c3a781150236257c05683bd07d2067c17880d3135a00f45ac40df8eb21d743af8b3f06aa1d6c5a086d90e9e1fc4382877f01b223843eb80df0c9a1d643ae875f167e0d543ad8b410db20c541cf85e5036a05cc06b874f0c8e18f431a8407080a100409b80f9110e018c574856315ae0e74299823b0c5a070c19087ab0ec61e340bc81410b6e251a2b1c6470c8611ec20b810e81bf19343ac875d0ebe2cfc1aa875b16821b641cf85e501ae10142008a6b026e070c5ac823b041626b206cc355036a164c09840d78eb61d643af8b410eba2cfc02f80d711c206dc2c9835b13860364001875b0eb21d7c5a0875d167e037c52886d900ee01e44f6868d10de064a06fc56301b21d643ae875f167e035c470835b0b2606dc02f875b16820cac2ee80030092222409a877f0f021d843b1878b0ee2175c491807700e201e44f6888703260bb429780de91131d7c3ac8647080e10142008019047603dc4d6801b110d158e06c87590eba1d7c59f80d711c20d6c32680030096013c2b189a1162d158e3ad87590ebe2d043ae8b3f0e9e18f431a86d70ac630ec68785bb111126863ae875f0eb2177459f80d711c20d6c2c981b700be1d6c5a081051342248a524c7830f371fac3cd4a47836e488a2eec75b0eb21d7c5a085e50bba248c0828b168f6b0fa409987b513ff1fd43c049f1929a000a4e1c9230bca26862eb89c30261258e3da83e8929b101c0249216928f172c59a47658ebe1d6435344ed8a261aaa06cc0d9001a191c2038405000e03da06cc00701b110c63af87590c8e476435540d981b21d643af88870c8e1014200801508622b5c299800d006608e405a81eb23b213b2218c00d0ebe036400a86430c8e11cc0008635080a10041f9843109da14648ec84c103d60b5c044827f046113b606c87590ebe221c3ae8b3f01ae23842c981b700be1d6c5a0874f160e249451b86ab012a0b9c5fc8be301b613b4272877317ce1d9426087db0326178431649258ebe1d6420283f303d6233e35282de81b31d643af88870002035c47081b700be26b400d82f1000e233c49287630ee2037c06c8529011e2c1c8ed8430924b006c3ac875d0ebe2cfc1ad8593036e48e2466c1b7248d220658b810514a110c63ac875f0c8e101420380f7110e190c31a85290a6614bc5838ad703261464260847281af017c3ad87590ebe2d043ae8b3f0e9e191c203840508620444003811702320034440895f015a2ca407b892303660d3c1de85850c0e1bac44385e5073e46bc8fa80d7171110c63af875900060124025804f0862248c46689138eb61d643af8b410eba2cfc36b86d9162e040c528490f85663272472c8030f5923363ac875f080e47cc4af863d0c6a30ec0a388898b9a2cd2440c75b0eb21d7c5a0875d167e040458b86d70eb21d743af8b3f022e04640568b290dd634c2218c75b0eb21d7c5a0875d167e01e403b81930d1a27b4080867308622c5a437c6731a5120068e8817a8fcb1f7c3c247cf888633842bb8cd68ed70ba435f45b181520e64221914b19250e666428cb1055e33da015c75f0eba191c321839908e6198401540a9995633741578c7c8057190c323839908e600ac3af875d0eb2101c20280b515ae2b6c56385b1169e348c36c8a47020a040c487894d06b61dac4c682f302b621bc07c80f700be01248d78003014e02a44a383c114211dae1cc80b50c86191c23987590eba2b6c2d88d230db2291c3af875b02c21a1a2d8c63d0732190c3ac864708e602d43ae8adb0ebe1d6c2028401073a) (ReplayFast.packedGroup 6 0xc1258057035e1a1c4b280930fe503463af87590eb6191c2028407026603dc44587730f2e1d743c586630c9a037c067853505ea2d0c3a786430c6a0fec3478431229e1af40f482950fd229e44f987eb069e03443fb91eb1636162c381857f13b51e2e3ac875b0c8e1014203813301ee222c3cb875f0eba10043c3c2310cc51dce3ac875b0c8e1014203813301ee222c462875f0c8618d41f9877308f229843c3843105ae1a9491685188ee7037c3ac875b0c8e1014203813301ee222c3ae8b43019e2b74327803317e22dfc0668bba8c571d7c3ae864308e62b7433080b481bf23143ad875901be27c44b240df918a2bc43ad875901be249c02f80cf0c8e1014203813301ee222c29a82f50c7a18d428c8b0b0ee605040a386298b9a2cea1f0c4c1009e021a06fc8c50eb61d641f0896501be000a1f0c8c513e1037e3ac875b0c8e1014203813301ee222c067875f0c6a013c03b80790a3227cc3468af3161619c406f41338eb61d643ae8b43019e0064099864f0ca22b744d987c5007a00ec473888b036e0d6c2c98535248e1d643ad80cf0eba2d0c099864f15ba19444d9803b111600f432386430c9a11c43e28019118a0f8410a87870d1e017c06785350eb61d643ae8b4311ce164c1ad81b70e9e04d43c287df0fda1aec06c89270f16018c4f98af303a2105c08640d9880e18f41fd818f01b2000a1f0c05f019e1d643ad875d168604cc3278add0ca226cc01d888b0a6a00f4473859306b606dc32386430c9a11c43e28019118a101c31e863507f604d43c087f50ee20374314800302120f840c7851902ae1ea4585462980be1d6c3ac84070c7a10141fd841715e6018c032892713e6063c90c829482671d6c3ac875d168604cc3f881330f561d643ad8629111606e400c862b0fbe1e143ae8b4311ee26cc01e8a7711cd23de0fa87608c571d643ad8629111604cc3d5807f0f8a00643ae8b43019e1d3c3ce87ed0d7a1a3c3c381dd044226cc1ac820c8c5304cc00c88c50eb61d643ae8b43080e191c20280f5007600e44d988e706b21d643ad885315e61d745a1859300be000c0388073124e27cc2f188f680ff00643ad87590eba2d0c06784070c8e101431586290a6a14b44458af301ea00ec01c808100fe017c4d988e713e6249c1ac88f78736291a3d5c1330f8a033c3ad87590e9e101c32386430c6a10145f8847119de1eac47b86bd0a6a149c296888b16162bcc07a84c10a3123de00c875b0eb21fa43f5922b0f062d3c3ad87590eba2d0c3fcc35b14ed1f16067875b0eb20bcc17a89b30076222a099c75b0eb204cc91547ab8eb61d6432386350d1e13c428f8b0a8f0f191c31a840507e623da099c0330eb61d643ae8b430e9e0d6c56e858f003206dc09987850fbe1fe438180cf0a621e1c3de87c508aa1f843218635122618b42bc87aa9227033c3ad875915ba14c400c875d1686163c0db835b02661e1c3de87c508ae04bc46284070c8e1014020800301ea01d40278af3094234123f9cbcf118a1d6c3ac80030fe627cc5fa827304ca2e340268bd8918b001c46248f78a3e0b7c47048c5802a2312467c2df14792316067875b0eb21d745a188c515ba193c323863511ee2fc467788cf1a0a14642738b0a91ef231401948e18eb61d6458580cf147a1a5447b48cf8eb21d6c3238405080e03dc44580cf0eba2d0c4628add0c9e2fc45bf80b5019a106c2608bba918b1d7c3ad87590c8e18d4470888b118a136c2178519000e4764470875f0eba191c321840508020fcc23c84730cc607ac11882d7119e244c8c98b71019a2ec2489c00104fe242e2608088919f464c5f148c58eb21d6c470888b0ebe10141f98b0b118a004c46788f78eb61d64585875f147a1aac04a8bf891e71fb43ef877491c3101c323840522e523163ad8759019e10141f9868f0d2a28f400982de91131d7c3ae84070c8e101407b802f005a19a2440c2f50a6a036a437c1b70265214e03a800282b7222c0ad89b2905b34142e48c2f0ff716ec59d47f186b20d6c4d987d1807a239a3d9c5770f5715fc59747958b8e123400147738372024c30580db0eda1dcc40187eb0f2a1e3c0ce83db02ed1ea604989648f2f033c3ad87590c8e190c2028401047611e44d987d115b91e461328c6686ab1d7c3ad835503251e2e067875b0eb219bc03089268eff117c20d47638fbe1e423b0c75f0eba198a397c45f0089181e0d082de82a7181c48f890b02a623ca303c6071282051c55447058c7a18d42e6439f8ebe1d6c0c9868d118a0e7a380d1a90d7d1896067875d0eb22acc32889808c0f05340a2895a8bbb0dec12245338ebe1d6435243df8eb61d6451e8a310e2628221cfc759080a0fec5de829b073e20b40338852873f018c03288f681af117c02040cf873e001c1fd80d70c7a101c3ac875f019e248c0c7875b1682000c0ae91ff155e1c4c59a439f87be035c5e087590ebe191c202840701ae03e444383df073e2e1a1efc7590ebe033c491875b16821d7459f86d70db222021eec05122c90e7e0668bfb0c7a035c1fd84070eb21d7c0678923244a063a1aac68d118a2ef20cfcc2309562e4206fc09317e9034e14a8686805719ac01540d187f6101414a875f0eb6064c34688c5243d033e3ad87590ebe2d041cf85e5036a1d7459f874f0c8618f406787610f161fec068866b0e5e)))) (q (q (ReplayFast.packedGroup 6 0x2d0c06784070c8e190c31e83fb009201440c78927036a04d4327865115ba26cc23c803b00321f1401e888b11ce14d41ad8593248a037209ac03900aa34140288c2f0eb61d6431e86351a2617243fd407f881600e43ad87590eba2d0c067874f080e18f431a83fb0842004403f8add0a62193c2c78453169e1efc3fa87d922aa000c5dd805100aa30bc0c78d05124e05d431685b50c51037e162825880ff117c01c801100fe101c31e83fb22aa000c0288053031e1d7c3ad840507f60cac0ed856301a31a1414d407f80721d6c3ac875d1686033c202840107f608ec4d9865118ce000c8aa805317760a54661826313e500e63ad87590eba2d0c06784050802034401c807f01be1dcc5f8864f0ca22b744d9845f0475037e03f8be117f61d6c3ac86430c7a0d645f640d9852a1354346407f81a223143ad8759080e191c31a840507e6037c03f846701ee222c06c8135035e04540898a7913b62e24066920f178504d601c80d101be01fc2338401080a04d4118876082b7013400141358eb61d644b280df01a2191c202840700fe119c07b888b01262c2c21688c502670d1409640d98072100420280d101be01fc23387590eb6239c323840701ee222c22e8703003626cc11881dd019a1d745a1859306b606e4462863507e60d140988a79024a1df43c081af10061fd40a087ad0f1a0cdc1ed83b502ee2ad40ac892680ff037c3ad87590eba2d0c06781330ca226cc06788c500721014200823b01a2117c3ac875b0076222c3e2807f00321d745a1803d11ce164c1ad88cd01b21d3c0dc81350f0a1f7c3f686bb0d1e08cc203863507e6000c1a281f3024a0b7402b81ae8267037c01c875b0eb210142008c670266239c09b8b7f0476056c55e89b282671d6c3ac875d1686164c099415b8072348c462875b0eb21d745a1840508020d1469281f10df608ec3e8813382b6006403f813282b700e43ad87590eba2d0c06784070c8e101420080f70476056a099c75b0eb21d745a1835b0072319c5a7843d01a2033c3a78b7f026a1f1422f878519b21f7c3ce87ed0d7e1af4347813303ba083420886710391037e06884210eb61d643ae8b43019e2b74298864f0b1e037c22a87c10fd61e0c0198b4f02c2239c1ad813482c31d643ad80cf0eba2d0c56e864f01be00cc09b8b7e81bf1d6c3ac8add00721d743af84070c8e1014200801901ee222c00f89b30cc208ea01cc8c50eb61d643ae8b43019e101c323863d0c6a101401c80f71116037c001816115ba00cc3278bf1019a2eec907804f105a344a0b0c75f0b0a1d74331843d02c204bc06f81f5005116162c28161118a1d6c3ac800301be191c2028407007203dc445875d1686033c321840108f608e44d981d903ae19440818bf1083e033403d8bba8b0b23143ad87590006037c0678647080a101c01c80f7111614d40dc80d10eba2d0c3a786430c6a0fcc530847b0f2e10b459785850f3e06bc0ab816302ca249c55a8b3b07221e2c06691fa8f3f29840b088c50eb61d6400180df0c8e1014203803901ee222c3ae8b43019e2594096878b019a024451e81e9136607640eb865102062eec03d841e8f2f298406881610eb21d6c3238405080e00e407b888b118a1d745a18b0b087604544b280930f172fec5f886f917f90586462875b0eb2000c06f8647080a101c01c80f71116034431a83f311ce007400d8add13661e2c10b8a170f2e10b447081e9024a486c0b047978c8e101420380f70c6a0fcc093922102c306bc4a68109020e015c20b8161073d1e2e3ac875b0c8e1014203803901ee222c0dc875d1686164c1ad81310f021fd43b887850fbe1fb406f801b1366007456e88c50006033c29a82f501a21d3c31a840107e608e4326845d0d7e1af406c868f11020b7c51e88e1056a14740278b9881bf00e406880df0e061dce22e80328e072db45c3875b0eb2190c31e8b7d06b315ac2ad8b1a81bf2e1c3ad87590eba2d0c5bf86f9171100e60e1875b0eb21d745a180cf0032037c3e28703007600e44d988e70ca20d643c581b70b26292409a470381be034422f807f0f8a0064462875b0eb21d745a180cf0e9e10141f9888b03721dcc32889b3007a08544738797193e0d6c2c98135119a2fec3c280d90fbe1fb438186ba8f2f1d643ad80df0eba2d0c06787730ca226cc01e88e7042a222c0dc80d108be01fc3e28019118a1d3c20283f30dfe1bf409a88cd0f0a1e043ef87f50fda1dc406e80d90d761a3c16f8a3d056a0acc64a918718f1036602f875b0eb2191c31e866b01b21364493806315e51dce3ac875b111606e406f807f0f8a00640e1875d1686033c3a787730d1e1af43f487ef0fd61ef43c1879f0f1626cc01e87f911cd1e2e1ac820e8ee7034406f8467118a04cc10a8137007d04ce6908bf10eb61d6420283f30266324a06fc01901a21084462875b0eb21d745a180cf0e9e10141f98add0a62193c2c784550f861f7c3f6803317e2037c445804305ea085435e8c930e071a3c099c2b5119d037e019875b0eb22b7446284070c8e101407a80df10a6106a06fc0cf0eb61d643ae8b430c9e190c31e8cd90ad62c6c3ad8759081a214c57940d18eb21d6c3238405080e04cc07b888b0ebe1d743b9879701be034433040df8ee610141f987590eb6191c203813301ee222c31a851f11c20b7458588c50ebe) (q (ReplayFast.packedGroup 6 0x310c2de91891a4a328c3238643080a100411c8479171208044c44a518c8618d42bf8a51138e295619882a103cd29463238643080a10040968007047211e44d9896f92de0e72526ccb11986110c6554a498eba1d6c56c870f159d291e67b86b119e528de37c86f2929b1d7c4a68a370caa194455f4a378ebe1d745818653158125be4b788e0945b08040f24a1d8dae289a4b7c6ed12dd25a63af875d12d228743288a1a932f033c5848651132d28ae00580029453251c6974839812a025c41c4a218c6a18f42e586430afe1d7c3ae8759144226a457e8afb16021b9c3498d2e92cf1d744b3494d8ebe1d744a64987930e33424ddc75d137625da50cc1f503c5285650c8ca2934733bc69285771a2526263ae898892e7191c321918908f125b61fd83f3071525ae50b8a1519ed259e4b5897312da193c4b3498993462694327898894431d6c3ac863d0c6a2be457b89f30e22172c1c48a8c921f243c15682b51991243e4878c78943332142bb8c90930f32fc2bb8cb091c31d744708986942f13ac2788ce6928f33dc2bb8d1691c31d744a38b2511c128562738d0c930f251c5658651130d283e552865112f126a64d49233185526a62de85b91845221e3ae8759019e2ce432889a8815b221c43880ac941716f45544a058eba1d6439e86eb167102b63ad80ad110e1c445364a018ebe1d6c0678b330e222a8a4fec7210e3527ee8bc8cde933b0e744b78693133a268c64885bd180d1df63af87590ef927ce3ad875915ee2be43878af4919f1d6c3ac88cf10e22a843878a9e93e315dc21549d38ebe1d646978d111a3613942dc89d2936326c462149ed8e7a1c724f3c3890b99276e2df848693a7454450c48cf8eb61d644678a9a938f324407d8c0693471d7c3ae8acd166219544d1496b8ebe1d744b541cf83fa073a4e1c1fd039126ee3288a7e92e300344b849b7961228743498b02928f1d7c4a349b39a2603ec61749b181f6346a4d6c4db13570a8435549a1873a1d7c3ae88c50e2225dc555865514f923163af875d0eb623124cec75f0eb6077c34989ab0e1e268a4cac4db0855251e4ce8b2515910e763ae8759019e0e744a3865315b525ce3288653141d25ae519896b0caa28324b8c1a1025925be3af875d12de29c452e865114bd25be3af875d12e225cc327896e930b28143888a3493031d6c3ac8a21143e257e3878486929b264c4ca864f1309251e3ae8759073a26c2491c73d0d391af63ae87590d79247e3af875d143a286c3278a0a8d7b1af448f86e90dce27ea48fc7590eba1af405686eb1455244e00681a10191240e1b9824691ef096c34348e18c9e267a467cb210e222c8a466c56d0855231659e89ab0caa2b52443c75b015a295c3878a5890e31c543898038826b04d420d4861906e2c043888afe90bb349c2728cf290af1cf41ef48538936121241bc75b0eb22a3c54a870f152520b63ad819315121c3c54247fb8946304a3fcc9bb0d2226da3fbc69114591fce5cc826b19291fc63ac89e10c8e11f431e84d70ebe274c4ee89b70d261f123f3c405011e0fcc16e847d0c7a18d41fd838b0b9a1f9c3f88a01151e0acc3ce47f188fa18f431a85cd080e023c8f984eb0f3a24f404b8a028fcf1d6c3ac8797056613ac5108711143d1eb638789c886b311f431e83fb080e063c1ac864709ae1d7c3ad863507e60e2c2e687f30fe21eb40cf886112062a1c3f38a88833f11f42df819e8f5b1d7c3ad87ac8fe31fcc323847d0c7a135c3ad823f0fe21c4450a47f388fa18f431a85cd0eb61fcc0cf85bf0f551fce23e863d0c6a173432384d70f811fc623e837b033d1fa65df826b1a4d1f4610a81d68f8b2efc2558d268f83271438a89d48f5b2a8c4838aa70fce21920cfc19f18651eae4e3871113cd1e7e3cf87a98d2e1a54067479f8ebe0f7c348871514091e762df8c368f2f0dec61b478d90ae21c404b88368f0b024c04a89348f070cac087478183261d7c3ad8adf0d22274c3378ae08efb282c5618693157d1dd6499886a8e071d5c17986530d7d1bee18080f48d7b27f48b78a2888ef1a6432886f088eb11d432084768c5714dc8f146298a7e17a432545f18eae1af22dac54701e9161617486ba8ac717c439b44b78eb60da4385445386020a6a1edc62f0c66135a1aac5970c2a14e4325417d881a14ac25b4177801a02fa0b0c1b5072205340bc40d181a22174174888681a30bd41738a3680ff06d41cd806102f900e601c807f00a6058203fc039001a01fc8aa803880ff18f4323807f02ee135401c805522ae03420bbc03901a200143ad8759080e18f420283fb15e6480c14d89f306aa019c4939205031d05d669082af192503463ad87590ebe101c323840507f603e4445817501a21d643ad8af313e601941aa41758c8e101420380f900fe00e43ad875f0c8618f41fd83f309aa136402a81750022141c061853305b210dc23d8a6101a505d63ac875b0c8e18ac03fc7590eb618f401c816100a20fec2038049031e249c32384050eba1d7c03f805300aa05d407c888b019e06d4047874f0c9a0d6433592310fda1f7c3ba888100c227cc0318af30ee6190c0bb866323d6470408743598c8e18f420283fb0536135c1cf420d855646aa0bbc03300fd05d6237866080ff01fc0b0c003001a00e209ac003000a11e203fc07f0072023c3ad87590eba) (ReplayFast.packedGroup 6 0x3d3a574c2d303dd2b860f98adf8542090a56ec4db086d2b5e15086af0d512b361a281f29597128c2414ac98392090c0fa82a103dd2b1e07d8f6495870e8c14d4ac181f63d7255ec26b095619ea557c0fb1e852a8626d8482953f120c54ec43d1537126c20d4a95809605fc0b74a9388be002c0204a918956120a528c73b0ddd293607d8f62930f00549074803862a07323fec4e708551fd60bf810e8fd71aec4ba87d686b308f41ac47958bd21e523cfc5a90f3d1f9e0da91b88fc308f43f345b1832a16c23efc68f14a109de3a982768fb7065452647d9832a261a2c2c7570b0905f62ed817c873306541cc476b8eae1daa2ebc1b50bad00ae01580388f7b0d948dd417b836a05ea0bcc1b502f1036e0dc80da8d731d5c35c46b78eae1ada35fc7570d7d04c60db81308d771d5c35d47938f7a1e4a3e1c7df0f851e663ef87988f9b1fac3e647c98fd61f223d1c7eb0f451dee3fa877a8f7f1fd43df47af8fea1eba3bcc7fd0ef103f640180fc8c5b1f8431647d78fb618b23eac7d90c591ee63eb862c8f6f1f5431643e98f720fa23bbc7b707d103f63bb80fc8ef31de407e477b8ef603f20ccc1b30331066e0d9819a833b06cc0ce41978366065a06ec1b901b91c0e29887028c57183c31545638eb6158a37dc1c10df516d60e085b4910306e444041618bb20582547c75724612a362ce91ea951706f48ff4a87837647f253ec7a9234103e60e080f881e7070407940f1838203c207bc1c101ed03d60e080f4831f06f40c746d38ebe1b4a368c75f0da11b3e3af86ce8d9b1d7c3664a798eae451a386c75d0e191c2e3ae870a8e131d7438447078eba1c1a0d7c1bb035d1d363ac874c8e971d643a547498eb21d2239cc75b0e711cde3ad87368e6b1d6c39a47338eb61cca52bc04d14ad29de02d849894e706546584a71800e47c23ddc3e90c5a47543dd4a6d83fa28a613281c8940b077c0e447b18f620fa24f9c3e90f7a1eea4e3c1a1018126c628980110875244e02480e1011121d60fe81e48a430144489451b8b72121a170c5210c66146a16dc2db07de0b823d3c4a308211e0e8d28874880f15b44b841d590061e9a0cac4070f06191c31e8635080a0fcc0ca805b119e147c16f89b0832b0754642878319ee33ec39e86430c6a15fc67687590c8e18f428b8ce70b8e16e45918b01140a1ea40ca81f503c106563b0819483ab101c467878307e6101416f86350c8e147c31e81d500b626c624c89b104b1233e029915a83ab0754467499d87121af20eac63d0c6a171c32387830a2e190c2bf89f3138e26740ea883713521ea427281e7140a34424cec373071226a438e873d22923442467c63d0c6a171c321857f0f0628a44678389133929ae12d825681bf014c06f4a5f80ae29761c4825894b716a42434133802604ca52cc75d0eb2033c584864f1585295e143825694a325ac2728be6942b0d144e949f38c7a18d42e386430afe285464484e513e5065620381949443016c8e949d3858a003c0f944078c8618d42bf840700260d140f9812d058a48648f949c78c7a18d42e3875913e6233c27283891a2226a439e8b22832b190c31a857f032a324c6518a15138e1be464f49c78eba1d6c3ac863d0c6a2cac59687110e1e2a7458f89b18712172a4bbc65312ed26763c1919083ab10141f9805703a920de41b887110c1181e067875f0eb6181a430c75b0eb22182303ca910e222c12127c73d019d07560b8860704b106563c1875d0eb218f431a81d50b96065412741d583aa07743c1840507e6015c12c915b05bd1af60d09210832b07543c181dd080a0fcc35e82df032a014c12b419583ba1e0c0ea86bd07e6101416f86350c7a172c1258195093202f405d82a10c8615fc8b0812c832b18d431e85cb0c8615fc3c189a9119e28a44d18195110e1cf44d846bd8c6a18f42e586430afe1e0c3ac84070c8e0fec12c805300b6013428f91f3031e274c4678a290aee1cf40a98c2a83ab1e0c3ae87590c7a18d41c485cb03aa093e67b8cfb19de306c6768cf90e7a1be42de8b3883ab18d431e83890b960c44321857f0f06191c4ce81d500b6126412a851f017602f409641d58ebe1d6c4ce868707120c3c18883730f06077420283f30d7a26a415082df049e06540ea81e30e3645b48b4872113222174215499d8c6a18f41c485cb06221e0c0ee875f0c8e093412486bd0932136c8ec84270856065421e8a29134626744b346bd8c6a18f42e586430afe1e0c3ae86470a2e26a44e986bd14421f1c3d489471a5a1be458f4989819a02724b9c44312df156c20947838eb21d7c35284db229e1e0c6428a1508551e0e3ac875f0d4e0a843ae87830f9f286433147838c8e1d643af86a50c6a1a9c166851900b61e0c1c482570542453c3e7916119de33ec32186350afe1014200831312e6489c4b747cf8eb21d7c35382a122c21d643af86a50d4e0b3432386350a32016c3c1838909b60c4c4b989c71312268c3e78426938f18d420e841b0c5604140b749898eb21d7c4ca86a48f07191c3ac875f0d4a18d435382cd0a32016c31e85cb092e101c8f982a1229e190c2bf89890f060cc40f389c68f071d7c3ae84070c8e190c31e840508020fec0968007006611cc8f584c10cc6063c3c182309313453c3ac875f0d4a1a9c20382cd23e6191c31a851900b618f42e58a511a36))) (q (ReplayFast.packedGroup 6 0x33dc3238643080a11e45c280f708361124267886b019a2efa015ca110c8e1d9431a85170c8600ac3be847901a213ac3d484e517c600140018a731422065431e863507f60fcc0288c1b0b9a0e2c2df837b14050a9e10a928e81a31dac32386430eca18d4508851700561df423c81950eba1d641538cc301a24a3c4878bd9000a181c4cb40d18efa29bc01d803d0c0e0344566890e81a31d7c3ac80d100321dc2303ca7d0ebe0fec1f986930e1e181c3e18afa854f1dac32387650c6a284428b8a7d0c8600ac3be84790eba1d64153928f02ea257c4cb42a785660a9c32387650c6a284428b8a7d003200ec01e895f0ee31d743ac80cf161221e4469853501ba0d6c2c9877113fe21ba3e1c38b02cf059c001476b8c8e1d9431a8a110a2e2602015ca110c8e1d9431a8517142613944c08a1309ca16c420586470eca18d4508851719f64a34335875d0eb214c4349876b16121fb42c787c308ae0064015528d819e4a2639e8d2499f7191c3b286351422145c53e8a1309ca10f452cc95f14b128ce24d8482942710f432387650c6a284428b8cef1426296439e8cfa942729cc3af875b0f52259c32780cf146a1c4412349678f521d7c3ae875914661a4451d45b18c8e1d9431a8a110a2e190c23892890efa16c46828ce7088633522d8d28914264a6427285b1251a33622d8c6430c8e11c43b286351422145c944877d016a06544b3891f0b624a7494d52998c86191c23887650c6a284428b92890efa02d46778cd3253e247c25284eb253245c45f1529b8c86191c23887650c6a284428b92890efa1f6c31e82b3253e2f842218bf09427190c32384710eca18d4508851725121df405a875f0c7a4a6c946929f130213ac5f1917109aa064c3488a12a53f190c32384710eca18d45088517251233bc4b3877d0fb602d40ca82b30b622f8c94ec21525394a36321864708e21d9431a8a110a2e4a243be87db016a06542728443130205d494682b3042a2fc494ed17101b14a6e8e88cd2a5131d94690876519ba33dc221875f0eb64a2420840d98ebe1d6c323863d080a0fec06c49bf83fa082c0fa8c9d251e2e123fcc9e10ff226fa94cc40508020fec1f98bbb1762110c5d249e18f521d7c3ac89dd0d26278294bc04f098a1252946c0b5251e16c2508d293251a190c323918f08e21d943af875b0d0e1a1412d849b098a284494b877d016a4a3c2d89294a51f00240f7496792ce1ea44a64a1187f60654202829504b6190c3238471251e02d43be8a0d882233723bec75f0eb21df43d48a0d0d222842947d28f252f337467b86271a414a3e10a81f5032a4a3c6618c9302ea078a947c21503ea4a3c3d49295832a090c65587db08214a4e8c781950ebe1d743ad86470c8610141fd86610d0e1a143318473098a08ac14a529184c60722947d28f14e60e64121528f884e16c422181e318f94a3631a86470eca147c06a86470c6a1d94006851ea5172e14690820119394a2624d8684a50f1d7c3ad868d080a0fcc299849504960b72942c2fb241e03d21f1c1b90fae1f543b389ff01ba0f8c4375283800203d4079830500894a060c783ab021949fe2f983a5031d49f61d7829aa4f70bf43685279802e07ca93bc2db05ba005c17c81f0a4eb0f540d752738d6219e25f0cbdd17c2192a938c6f90cb149be21e8664a4db0324060926b85f603e2934c6f70de5499e2bb8c78a4cb384c0248eaaa42f485c1215263868a07c2928c2ad24a1498612d81db062a126c339925f883e1554372525d85fe0a6a92dc3a905ee1022615c56d0ddd2ee65dc8bb50811309e6158c270811496637c865ca4af156c37252519432494292ac54123cd494e24d877ea4a3075c926c25b0485492e25584a31c81492611581d8a48f483c73752459d5e11146a752438d5e196a920c33103c948e612d8244a35f16a48d7523784b6457a91ac577085148ce29d8436a463085c0f7522f88a21e9a915c25b0f41489e07d8f88a447150c37d522184d601b290dc43d0ada10e290bc4830ce21a6a8ffc01700223b7a56ecadd090d454627e9150a3fb07a4570436386c61c2a8fdc4fd08c210da8fcc4e7153d47de1328ac8953f2a7c2134571888215c421451f588ba106a57ec43d15f90db61b6870aa3e708bc38551f1863a1f5a8f5d049055a3c028f1c54f0829477e0718084a3b310f421b421f843e0cfc0f851d581f63d1a8e8c4e50905473607d8f48a39714ec36851bb8d62196a8dcc2bf043607ba8d7c3731529061e0b581bd030e192a8d2c70b0cc54686237841ca323004c0f7517381f63e5a8b7c017179d45a622f841ca2a3116421b514b88ba10da8a3c1fb039132c6159824298f313942154c6789ca109261dc79907d130be15681e698270cd419987ba980f1f343eb4bcf88ba10e25e3c5990e152e4607d8f5a971b04dc0224b898402078a5c3c43d16ff155420e4b7d855a2dc60fd81e296db0ab41214b61889210a25a7c25b169e07d40eb4b5986622d560fa81f0969f126c338841b087a196a59fc0fb1efd2cbe10a81d2965b1be43714b2989ce120a592c1a102ed2c8e25185bb09092c862a180f6963f169c0864b1b865e076a58cc53523552c5e266841e881f128c2ad840e961b12ac585c0cd00d92c1e1328af895ff11142144afd954210da57cc20b03912bde0098acc95eb136c21d4aed81f6) (q (ReplayFast.packedGroup 6 0x28bc512840507e61ae48c380d505b91ae651186b90ebe1d6c343825b0d0a126c51a83bf18c128d63ae875b0eb210540e6855b0db61b743cf8b428d7328bc3ad875f0d0a126c35c8a22945f1d7c3ac85050d49288e0158a2f1446141469684db0542248c6984a23a31e337c9498cf91a46110c5119202945f00ac2998a350002289424a849b145d28d6299918f19be00ac20283f314de0b749438195093628d2551c25b039129be8c78cdf00aa125424d8a2f146b163421b4a2fa31e337c9498cf90c4e348a512c40507e6004400b82de9447463c66f8a1d8936104250bc2b503c520de3ae875b106d284e2ad8a112436104a508c55b0aa5283e0058438941b0a1c026825493f3004490a49f5894a120a4dfc2470f52121a3e1c7c3048526163af875b13091f0e12d87c2937701444dbc1a1017d265e323840501ea03dc0258a2a931700ec07b497d8aaa104a48fd21b0cb91dc64b3875f0eba1d644db43df8d2228d2056c75f0eb6120c243849b10e248e434640a990e20912015c02b01a20f7c3b880ad0ebe1d6c343868500561d9432386430c7a18d448f80a918fa0a1c15a84d517c225a602d9164923f25a4056875b0ebe1a14015875d0eb218f431a84bf0ee6171c48f8ca31926322464886f90e7a16e459c491f80561dcc05683df055e1d6c3af8685097e247c3af875b0d0e096c65b828122da072462c491f8eb61d7c48f868492d31d6c3af86850ee2337c25f8d0f123f02b41ef87a914650f7e48f87710eb61d7c3428969097e1d6431e86350b8e28c41ef897ba38e34621efc75d0eb228ec01c86d913f20c3c1ef49698eba1d6451d80390c8618f466f856b1439247e056879f0ee21d6c3af86850c7a18d439e8ce1097e34442e385b922b9210e24485c68ee300ac00a8770906f288c51286d913e91e7e39e8d1a8ee31dc43cf875b0ebe1d8434247f78e7a33423cfc75b0ebe1a143b880ad07f60fcc001805900b612341c588370ebe1ea43cf87f707bd1dc6205875f0eb61a1c34286470c7a48fc26a47618916000a056c765015a34348c78cdd1a5a1d6c3af868509361ae668b83bf8ab61052056c76516a600ac335875d0eb21d3c31e863508fa02b41989279193a34bc69683330b8e345c2dc8335077e033c01c8a3116720ba439286f913e61fbc35c43bf86661ba41df875f0eba1d6c3a78a2f166e2cc40ef82e90e4a27cc3f785850d7214c432e40ad815a00ac068c34524f102b6056802b002a1d945fc875b0ebe1a14343897b0c8e11f431a851d04b600ac31e8405080210dc0688761177e13543b8845f230e2e1411c928b121e033442147618ebe1d6c34286470c86133c3b0847a815b11f405688d389b6231e3af875b14661a123b8c7731a4231bc4df81c88ec31d6c3af8685093600ac3b2843d08be2832056c02b00221d7c3ad86870d0a10dc21d80ad24f207bc382803b23891c1609080c6815b00ac008843b086e1d6c3af86850c8e10140688761099e117c07c80c3018e014c028896d0e0a048405647618c8e190c31e847b22e21352068c75f0eb61a1c34286470c7a101420087610ee6119c26a8293046100ae3b286470c6a284428b802b01a233dc1cc8bf91a2e14848c5439992d6464a068c02b0ebe284432387650c6a145c0ca875b080a0fec3b880d10732298414a868d0ff2126c8e88a7318a6098c5d8439980561d7c3ae86610ee2198c0fa843d118e109c3b2802b0ebe1d7433181f50ee2284446386470c6a145c1cc48c78f5213940f18c8490f313ac2728be290d7464c1cc486185660abc5e9439987322602068c7710eba1d7c01586630cc2284432387650c6a145c0ca80d110d608ac8b8887912fa21845f18a17130121e6015875f0eba198433180d110d6191c3b286351422145c8b88771032a101420083fb07e6321463b84e517a60acc4c0486b8ebe1d6c3238643080a10042398231099e0a4c34640d18ebe00ac3ad80d10f051f7e009920e8ee30fec0ca8a1100561dc4202921d052a339c3ae875f0cc210f432387650c6a145c4308c8910d61f7c213486b801e4552430c75d0ebe198c202840103ba464c11891710fbd1fe63af87590ff11dc60ca8cb70eba1d7c33181f514c232241f1c2af03c500ae50886470eca18d428b81950ebe1d6c20283fb005632dc68683e30d0e096c14a8771054e32243f0c2af04851dc66738d050c8e190c5ba847908921df2303c30b03b516c61bd824687c716c43af875b01a3133c342402b8eca00ac6908195199216c432386351422145c303800107c62fe44b580d10fc2483c3b8928f121e25a23b8c765177e28444b581951992191c31a85171302243c10a8c6f0ed7098c56443e38c0e00043b2802b1a4233dc0ca8cc90c8e18d450885170eba1d6c3a7863d07f6023c8aa8051031e1dac00c877110d600ec01e896d0f3a1e5c2e68861120e2a9455388c710ca138c26e85e50b260f8a435ccc90ebe1d7431e863512da1e743cb85cd141e2a8a3e1c49b0d191dc650881950eca33243af875d0c7a18d44b6879d0f2e17345518aa50c9e29ea3b5c7650056014400081951a4233dc3238643080a100423c8b8508921dac56682388ed73484664875f03de4a2c4b6898b0f2e26ea303c02b000600343b28d210b62191c31a8a110a2e06545fc896b01a20024487891f14de25a2068cbf91a42) (ReplayFast.packedGroup 6 0xe744bf897716650e760158d09015a033c388870f01a6331c1ce8655118a349c226c73d1a550e763af875d0c7a18d459889e71555034e387871100561d7c3ac895f09b626fc12389ab1a4d02b6056843d0ca6193c1ce8481005625346638b510a621d3c069849b0bc2234c693888705de1aec3f6897919e6106c66d8451089a2e043ee800b0b662b724bcc43d0056110c20d8cda91a700ac32386350d1e234c42e851714b1234e347802b11a6121c4bbc5b91a29034e0158483118e136c69380d310b92536358866f0e42238666688871a59120647086b10cda06544a68d2f0902259e00a84368903191c31a84db0a3a1204008870f185610e24a6caa10a6523860ca802b0c8e18d44628d2701a6147400884390ada34ac3b8c73d0ddd034e069877091a7136c0698966918b00ac3b2914f0542078c64a439d815a193c21e802b0eba1d6c323863d0c6a1f0c1ce88c50ce22bbc269841d0aaa171c59b85b90dbe3462463c75f0eb2120c24284db10e2467c35548c58c9e2314056439d873a2316015875d0eb618f431a8d150b8e16e459b439d8c9a1ac433d849b094612ac20d875b0eba27bc66e8ba9073a32ac443c0a904950e76202840104fe453c119424b8ebe1d6412189ad090d035626d86aa8177074414b40ad8c9e00ac3ae875b0c8e18f406a8cd509a602b4577840d017503560158d090066193c21e841d0aaa02ee36f8d0e815b00ac68480338e42343a015c75f0eb6191c31e802b01aa02b421e80330176341412586850d0e0a1c12484d512f20e743e189a10e2225da125c75f0eb61a1c12d80d5017632dc56f802a817702ec469824a8fa707f40f147c3887a1d743ad88c50ca6193c4d7424b815a10f4015853301a7289421b40bb81762bec53940bb8176092c2998033015a10f406a80d30f8e108c2728443089233745c2841b099e00ac20283f3032a092c29982dd001e02b421e875f0eb60fec3438295042a28d4022811b11c1034e01582a10ebe1d6c3e180bb0496065401980ad087a1d7c3ad840507f61f6c661841b099e11245b4894d042a034a125c0d501b3191c31a85170fa6146205dc195005610141f9897b05b100ce056843d006502b6015875f0eb610141fd83f301b202b43b981950d0e1a14267829514c20b6416b8533017602dc00140ad80561d7c3ad80ad110e092c3434887918e0354682888712f7234c29948f789b628ca443c8c7015a00ac20283f305ba01444d940ad81aa231c6828887032a2a0c0568cc2910f00ac44388f723b629ea47bc02b2416000a06cc02b0c8e190c4d388f7159e482c4bd8a7f09b614cc21d843708f6000c015840507e60b7406a80490146036410a8a35023600fa567c8c711ee29fc541c0d509b614cc3e34a7f918e269c47b8cc301aa02b468248f7934e00ac20283f311ee1e0c16c85332406136c24d84112326334a47bd20309361d743af86630056269c4bd81e924161d6c2088cab11ee2b824d3c0d50ebe1d6c323863d0d0e1a1414384d492f3461c0ca80d50056191c31a8405080208cc11d914f058a07ac22f897892ff18f431a85c692f3147421b47c38f86120a463c8c700560a843af875b249a1a1a312c9790c4925ee015875f0eb210141f982d905ae144c35248c792f600ac4638195243a092c8ed8887800614cc51246258c4a21c444349798ebe1d743ad897910e21c3c5568ab10ca225fa4bcc75b140229bc32889a70e2225e2537c75d0eb6291659b87111549231e4bd8cd1199a1d7c3ac8a450e7a332435284db01aa231c65b4a458df200ac3af8759080a0fcc378865d066207d451a86a509b6291416b85131493109c5394a458eb21d7c35280d50056191c31a82d303e210bc28c4a35880a0fcc16e82d9001e07c24bdca3512f60354015875f0eba1d6c3ac8a45149233546888cb70df22b6456d871114fe092450e868c9493291451a897b0c9a1d743ac8a49195633848c386f915b61cf466e865d229e45ac63e4a49948a28d44bd8a6f01aa00ac3ae87590c7a18d4567920b19a22a0c37c8adb14922b4690785cc959f25ec06a875d0eb61d6431e8635159e1be456c8adb0e2229244f38a7e959f1d7c3ad841109361294346828717852916537802b047a482c21b84db015a2912541c0d50ebe1d6c323863d09aa1a12522ca6f0056482c4bd80d50eba1d6c3ac863d0c6a344437c8ad915b61c445248a7f02ce173251ac97b01aa00ac150875f0eb629ec51a868704b629144388240948b106c26780d50eba1d6c31e8635080a0fec14a85c7159e2b4419586d9148928d63ae87590c7a18d451a4a7b80561d7c3ad8a7b0d0e09245414a7b81aa00ac3af875b0c7a18d434382490b8e29ea4bdc0d51a1e25ec429920292f703544bd47f78fee3322541c8710eb61d645414a7b8eb61d6453d8ad30e222b42541ca830e1e2a0251aca3519a129be0ca8a6f199a03546878afb80560a843af875b0486091c12d887110a61a32537c19501aa1d7c3ac8a6f1a22334405684db0d4a45ea537c0d50eba1d6431e8635146b1be456d85c71491288e3af8759080a0fcc16c82d70a1a1a9206ad18f01aa4a4c01582a10ebe1d6c34286870936096c94a40d5a31e00ac150875f0eb6035451191870d0e49346554a23945e00ac512875f0eb610141fd86850d0e131491682948d731be437740d58056))))) (q (q (q (ReplayFast.packedGroup 6 0x2b82019c7ff0066004412782a1005634243af875d12ba198421b8d0509b6144c8ee8d0c92bb093c20283f3134e0b640158d091a1a1ffc1508c890ebe1d740f181f50cc634148b686b104021d945ba8bb308be33540eb84b312b9269e3ff80330a2614ca3ffc24f080a0fcc0ca8ce701060b64682919309db136c29943df80a2271a127cc890ebe1d641ef824f032a32dc15786a71a19093e644875f0eba093c33181f52482322401984ed07be34341578cb70eba1d7c127866303ea198421e846716ea014c0088029004e04bc06580c3085a04aa127c03309da3434682824f1a2113b63af875909d9093e0158d090d62093a3e7d15514c90f7e1ef8d0d005634243e787ff1a091f3e644875f0eba1f3a1efc0330ebe1d64355851309b6339c04191931a0900ce6448be7134e32dc156840507e60b5c0158d090ebe1d6432386350d4e343428e803307bd269e0ca8015243226ac0ca80150c7a18d42e3802b1a121d6c1f981af184626a44d389ad006624765538145123926b631e83fb02b6063a4d5cd01071203ec61149a7805634243ad803312b1268602b81709327483c61949918b7e12124c7c40508020fec1f9898f09562e94251898f8056336c2528bbc93070d14092497f809a02224bdc6470c6a10141f9851d05ba1fe24bcc1eb05b125de36c81ca92bb096c33c49218eba1d6c577866f13ad2436029825491c345545dd4887a3ee32aa436cc5909ca314a400c01703e119463af875d0eb62bac4c7865115dd1fee025817f01151e4601587911a391f16695826518e51eb602d8257092e0dcc3c0c5a90e350f7e01c875f0eb60f7c50f476f80561d6c20283fb07e6125c02c804f00b60e2c14d87ab10e21eb2396cd250d6219da395c0cf0cda00e237fc0cf00721ac451f46fd847a05043ac863d0c6a0fec1f985bd06f6172c1c58aa914021a4c12345d78e1e25022c7c05b04ad103e015837b1866099460143c580b609620e8c04f0982125209ac6710cde2a2205dc055231102a6081812681071d7c3ac80830d4a02ec05487fb0c9a191c31a84db0a3228cc02486470c8604d205dc083015225743fd81950a66136c24184ab174200ac4438b4f0e4d020e05d895d0ff602b401586470c7a18d428b808309ae074449084ab176107460ca840507f600ac14d864d0ebe191c32183c509ca1e0420781d108f10f1620283fb00560a6c3ad8bbf0f8a3324135872113b1020e32386350a2e02ec05487fb12ba02b4326875f0eba1d6c321805f078a11e420d849b0dfe103c24184e70b1e1bf456c866f0e5627440418081121a21b4440876f235a175a2c7c75f0eb6163a37fc02b0ebe1d6c523858f8e422b521e2c19500561d7c20283f311c20f145398a4719ee45645f182dd09d6163a1e2c01903a20f1421346fd8df234ba0e8c4a7093e00ac3af875d0eb61d3c20283fb0d6213940678b03160a1bfc37e86730db21cb44ee8a4b052e07444c991dd18ce0b941e188010c0a2d243dd492180561d7c3ad8a470e422baa470c8e119ee120c275915917c5238600c91d109060f1627383c481771fec05d864d0c8e190c49084790ff606546668cf9015225743af875b0c6a126c2558bc111c2145c69686b109ca2c14339880123b923860ca8cf90d1e47e45fd804901c2022412d88e0924302a43fd8a9b017702ec67c440f8d62139455f40bb8ebe1d6424184db09ca1a9469640a98ff62574056864d00561d7432386430c7a134c238840f0152337c251819315721b9c69840a98c8e18f401584d30c86193423881950176128c4908cab0152092a207c0ad12ba103c3fd49218ebe1d6c49040bb80561d7c3ae875b080a0fec55b8abb1572234c36c8651139a02ec521440f881e10a467c440f885233b42078cd292bb02b44ae895f805626424aec02b085233ca4a6d20908612486338867315a9234e3af875b156e19bc55d48c58ce22802400c02b080a0fec15089e1052e0a6c153917110c102ee05d89828ff702b43fd84db1a2200ac684875f0eb21a9468686b10cae1be468747fb815a1fea3ffc6b10ffe033a212c6e708491ffe686873d1a211fee2138ce68fdb0b4c3dbc00f15991e2600b84388ecb09fc0eb4729921e2fe2393d21f0e4e31241358b948e4f09941398ba0873b00241ce458f8566286a1e2cbf922b22e121cec21500890e6e69486f91a55092e2518243090e092c3d48cdc815b02b4067839d07361c3c39083c50b1d178600884368b1f1214687448182f612043c443c5873602b4067870f0ebe1d741e2897f16610f161cd839d0ce6126c39080ad019e1c3c21e875f0c7a18d41fd83f308360f140a085cd140227941c582490eca2b94298c73d1a590f1621e80ad09360e7420d80cf078a1cfc57243c5873a10f424d839b08361784394858f0a561c9c3a787b9078a46b429847299696128c5a645e18ff6308a298c63d0c6a10f4056839d019e0e6c38787270e52171c24d875f1232106c0bd84b3095633521e2c39d07361c9c2c7874f0a561edc05c849b015a033c387843d0ebe18f431a85c71402106c0ac8ae512aa1d040cd439b873a02b4067875f0eba1d6c3a7863d0c6a2cf42c785c7166621c42ff89a9155a050433a86770a5617541cd892102b20f144ae439b836a0e6c0338800878b06cc1e287fe890302e40cd439d815a00ac3af875b1a12) (q (ReplayFast.packedGroup 6 0x284c69440b7885a2caa056c0b7015a00ac09a80d3198d04d605b80ad0066034c65f85b901060e6401983590aaa121424d84a3083e32aa069c39902b502de01980b701a600cc01586470c7a135c0418399090a0d641cd898e81a700ac202840107f60fcc68a9177177102de01586470c7a135c019875f0eb6101420083fb07e616e46898d15177212ac0c9870f15d61ac424184ed1a2d02b605b803301a616e411e85a910e202b41258245026a067c31281f50cb60e7c33891bb118e345a1cfc02b1a2904d605b80d30056191c31e84d701061dfc218840501f208f41fd829b0e4e076c20f8135020a0e7a09ac23d080a0fec015829b0e4e076c323863d09ae21c4387830f00561d7c3ad8867155a019409a8bbc886308f420283fb00560a6c43885a90eba1d6c2008193105a1c3c3288aef13b208ec0ed830b0fe21ba4531424b81a600cc11e802b0ebe1d6c323863d080a0fec269824b131e0a6c0c9870f13b22bac2418691118e1fa2125c6470c7a00ac269823d01a616a443880330b72067c416802b1a2a128c66b419f87320fec1f9920f0715034e31e86350b8e00cc24280d3006600ac0cf8cdb1a2a00cc04183990056121c26d843b0ada2844694419f81b2092c1b988c481a7067c0198083073200ac24d80d30e56345420f855506b1034e24d80d308620e6e2aa841e81a702dc019802b01a60dcc1cd8a6e81a7034c38d443180660e64202840107f60fcc255843117720364202840107f60fcc1bd920f184d10c6019808307320d662a9856d087605d626d848681b30914339871a816f020c1cc80d909b610ec2b680b702ea0d6424d841f0aaa154c6894359816e067e242803282eb02dc0158d1d0066458c66c40b7816e00ca06cc033090e02de2dc8d1281071d7c3ac8195010602dc0ee80d91986067c15086a702e9067e04180d9032a02dc0ee80330c8e18d420283f3033e145c16c87c71301067e0198083032a03646618359093e231a06cc0b703ba06543af8759080a0fcc06c82d90efa067a06cc63d0c6a0d6406c85cd016e06544b6864703ba00cc218868f0a2e21ac34787a910ae45ea218c63d0c6a0d6406c85cd032a25b43af803300561d6c3ac819f09b61aac3ce8d2719921e5c5008aa70cda12120cfc03306b203641cc802b0906121c8aa819e86b302dc0ee819500661d7c3ac86470c6a10141f9851905ae1aac1ac843110d51df626d86a4886300cc43c896b17f10d660ca86470c6a146404180330f8e1e9206cc0510732000a05bc77d0ebe1d7406c86610cc6191c31a84310a32145c0ca8399005610141fd80b714c20b4c3e7829722aa26ec01586470c7a135c019875b0c6a0fec1f9838b0b9a063c1cf87c1033e1eaa05bc75f0eba036433086630c8e18d42188519032a0e64019802b080a10041fd83f318ee1f3c8aa8003053602dc02883588efb03643238635086214640ca83990056101420083fb07e61df463b91550fe51df60ca802b14c2455439340d98862020c06c8c92893f00ac68e8399006612ac4704431810610c46498791093e1df23d2cd2100563474661840507e62fc416e82b30f891df601580831a3a00cc5658cd8893f1e443be802b010634740ca80330ebe1d6c20283fb093e0a5c4ef89dd0cda120a3c8c08319de00cc3af87590f8e139c35582d317e1127e0ca8399005610141fd83f30f221f44153829b22aa127a3c8c08319de0e64019802b0c8e190c31e84790836126c26b915516522fc23bec02b010634740ca8cc3073210141f9825b0f2209ac5dd87d122aa1df424fc53305b910c624f8c85005632541f98405032a00cc3d282d717a610c4273890f0f891e9624f8033005632543d284ab17320e648aa47a5893e3214019848309ca14cc64e449f8a6606541fd84050056298414b875f0eba198421e8663073200cc3f1849f10ba1e94436826523fa1fe23d2c49f005600cc42e875f0eba198421e8a610fc6198c0fa87a4893f1d7c3ae8661087a29843f1802b0cc607d424f8d270f4b28a4637449f80661d7c3ae8661087a1f8c015849f084e33ca24fc7830816120c24384ab093e21c4123824505c629f413287a48fc700cc0ca8a7319921586272842687330054006856114e606543ae875f0fc6198c32386350a3224945ec843107311f8e2b08015032a020c6614561802a00342b047c58ebe1d6c3f18a1e8ac31f142b0825b047a10141f982d708621ca412147e3890619b450d47c5847a0fec202802b0ac20a5c01986470c86005c004800f14c2020c677847917e2347427384830936128c20d8cd88efb020c677803317e2139c323864308f218d428c84311a421df4519841b0169158600985608f0f00ac3e24561a2be1f8c3af875d002a020c3c385610f211ca611e88610e511e1e3af875d080a10043c387908fe300ac695826b17851f8e0068015047a253432386350a32020c0008033005610141f9897b05ba2fe4690896b11121fc4519808880671f8c01980831a0a298462c875f0eba198c0fa802b1a1206545148cb68fc7343c3ff8d0d005634244ae8d050d6202b43f1865692bb1dcc66a803314c231643af875d0cc210f433181f5005634243ad81c90396104420986710ce62cf436d8d0e8fff1d7c3ac86a70066453c1508cb7005634240198017048e090c1bd826b1846483c5d9424f84ca) (ReplayFast.packedGroup 6 0x1d6406786a7054200ac05a8241848e331a05ac033032a1d7c3ac80cf0d4e288c5308a2f0c8e190c120825b0cde19c41ac847107e6234c3e880b486b300cc0ca875f0eb2033c3538a2314c214cc51786470c86075c3e881eb08f21d8420d424184820654019802b0eb610141fd839908020d642d4876f09820a6c3c789c8880300cc1f987810edd0fce3218647006606543af8759019e1a9c5118a61145e11c4299802b0eb618f424584d907e602d4540830f000607ac0ec43f380121f4410a808100850e661208033032a1d7c3ac80cf0d4e288c530870f0e420d6401980cf145e14cc26d8cf913f6348a1acc033032a1d7c3ac80cf0d4e288c5308533145e191c321835908361dbc23c848f14cd0d6601980cf0a661434517819500561d6c20283fb0c56130414d878f0f55090601c866f0e421d7c3ac80cf0d4e0a8412081e1832a3332067c1e1007200ac0ca803307f60fcc1cc835906e60e2c1888059019e1c84695840113da248c2d484db093110060158cc70542484c15981f3001e2fd2067c19506b20dcc0f08039019e00ac6948ccd0cde09121acc1e100720e64067802b032a1d7c3ae83591a52333433786ff0cc607d412182af193e29840e48c7086b3078401c839906b200ac0ca8033080a0fcc3908cc706f630cc02c8d2b0802109416c82dd001e14c468e86f912461dc426d856d0876257a298c02b0ebe1d743318a6103ea07a463484ed8626127e18a81ca884b078401c839900561c84019875f0eba1d64321863d14761b5c37c8923144e347426d856b0cc2105c24a440183c200e4390802b032a127c663439980561cac693435983c200e4067819500561d6420283fb07e60d646948ccd0cde1bfc4e5829714c20b6464f82af14110d663ae875903c22acc01c80330e421b5c36c84ed1532290402c810502de16a438e434f89360a8e26d849483c319b4019875f0eba078469782a30a620d3c37c85a90b7a348461b866100b210f424c84db084a476c67b42a383c234b415181e11a5e00ac693819500661d743ad86430c6a0fec1f9872115620e2c188805914ea1bb459592290afd0a8e0f08d2f0e7e1d040ca87f70cda0dcc438871106ea0dec298834f05460c4c18a86e0854734bc0ca80330eba1d6c20283f3061a294c1518b2b128e00541a2843b05b2141c3948a3885472d4c3ae875b0e9e10141f9812102360d144b088e305b232740cd835314720a8c61d434f8ebe1d7437386f91a421984508843d19ba10a43b98cf683c31cf4698802b0e7a34ac0ca87f70cda00cc3af875b080a0fcc39086fd188601641cc837303c20d3c20089eb0f0e08fc1ac800312f2075a200c02b1a5606543af875d080a0fec12d8297247a1cb21a7c03300b200ac6958721032a190c31e840507f61e742b58003069e0a6c26081d102fe1004043434f8ebe1d6c4f581db0f0d07860ca87f707320dd41b9866d0e7a00ac69587210e8a1d0c3af875d0eb610141fd86930d661ad43be866303ea0d3c189833103c2328c53081e9052e1e1c4de434f805634ac390803316ae06543ad874f080a0fec18a830d0dca1b842aa858b22fa15643dd918d069e0a6c3f889c0873300ac39e8d2b0e4206543fb875f0eb610141f98791061e2ab4349839905b2281a3c8c66d032a1fdc39e80330dfa310c02c802b1a561c843c887970eba1d6c20283f30f3a1a4c1cc82d913ee20dc36d8a388f3b1d7c3ae875b167a293c36d8b148f2f1d7c3ae8661005634ac01986430c7a15ac20b84970b5227f23c8c02b0e7a34ac3af875b0efa1cb4556825b0f0e1e3e18781da8a6314c4698477d8d624a22336c66d007200ac68a87211a311cae3908d2c832b00cc02d9229032919b63cf8d168ca324744ac46258c8e10144c545cd828e2422276c02b18661d6431e86351a2a172c505449f8542484c15987b717e911365038a090e1e280a218c1f50391100632386350156265c28f439f893619ea1ccc0390e7a1ac49448a610f0e09021acc985019d09de26091be849707d40ec419f8a0e12620c9c91112960514542414d91d624c40a6892e81a7024c24140b78ece1e3a056c1f50cb9020e32e8b590de500ce041802b0c8e18f4056877309a602dc0698033089a064a09ac5b9090900ce04180ad0ee600cc1cc863d0c6a263c5688033010602b43b9898f0056034c1cc81350b7e264a09ac02b015a034c3af875d016e198c0fa813514c231a4695802b0eba1d6439e8039167225dc6944135810602b4069875f0eba19842338663080a100409a823081a702dc323863d0056020c056877309a6067c39e80d2833f1cac0c940d3810602b43b9875f0eba198421e8ae50822338205bc75d0ebe02b433184050cc2020c2338401016e08c406987730732092c66e8c4b229e221a05bc0d3010602b43b9875f0eba198421e803314c2067c13b80b7015a00cc3af875d0cc210f43d340b78eba1d7c056866303ea198404187730eb61d6466f8c7d0e4200e40f182a103ca1aac37686e9016d09de05680830ee63384125c033015a1d7c3ae8661087a1e9c069419f8f4e337209ac1c3006600ac68a85b90c7a18d42e38083015a1dcc66d864709a61d7c326875b0eb2190c694856b0ab62b8c5898b11161e129424e898f0e2209dc54b89e304fe067a069c02b1a2a00cc01580ad01061dcc66d85b90732))) (q (ReplayFast.packedGroup 6 0x1f942c887b486af19141ff870a85e30d5c17849e38c8a0d8a3dac01d10dd0bc600d82f10f69053e0a788f093c31ec447283388b9b18dc1f8874b0b99255e48d814512ad17960a285e512b1277e0dd81bd037e22ec0a288a093bb16443dd45cd837606f40a9863f07f21ce44ee85cd037624f40de8143120d27760dd81bd0e2a1c4432845cd837606f438785cd127d275e0e081bd07f2100c14b829f009a021a4e8cc1f171e12ac61849cd9202033a4e5c2f7053d21864d688609393110c21449c7836a06e403449c1858a07ba4dfc2b30d3526f62f6818e93770c0407c49b3897e125a4d7c2cd04b126b621c8539087526ae37d853d0a921aaa4d4c3b105ee0a524d3c4970a6e12624d1c2931242133c359c6890d661a2a4cbc45f141d1cb61c4805706560c4c52e825703b20bdc1e7827d0e59264e2aa810e931f0e242c7498b8c3e1d2a4c2c55b16590aee16482bb0169260e22d841c930314cc307849692ff1174332497b84e607224bcc1c1037a021a4bbc2c70d5125b60928129002a15fa4b5c00d0181258621e81f50ccd257e0e081bb12bb004428380c0929b1c8433d4947826227fc4b1494393fe04c21b0c36103e1215e29e885692630d941ae81f0925f0ea41d6868a924b114420949218526076a063c5e70c1a1722062c0c50002031a48ec467001610da14ec03f008a151c37d429985320fdc14e491186ba0762487c4f122f117c617a85350be124362cb857e8fab14bc2ed87d49217127425087d4920316742ca843891c718bc31d851c91c30a4414580b491a70a2414780b491a30eb42b148c780aa141c24a48c58daa48cc8f348b9802e1eac21d859708f522260078ae8910f143424a48798b321c1a438c013068e07ca436c215001248c40ec87d110d707c41e7835d00550e7601f85b50739218623d843890bb0f6430f81ae8ecb09fc12a8257080a1d9242bc2fb016203d241bc3d7079a0f123e7c3cf078e0f123e1c05b0f86076c0eb825707421f3a416c3a704ad1ffe30d858a8ff30f343a547f780b61fc43c547f38d4a1ab417e91e68483090430a841d0b2a033a3f8c41f092e106c2ce860f0bce14e406747e98f1629dc3f1c43708760d5630683548f8b129420847bd8c3249d23b2c27f0eca1ef43e281da8fb7015c12b47d9854209523e3c00104ae09540eb81db0f860e843e347c587421f123e7c58f04aa1f1e1e487c585f202d23e1c1db06ca075a113c22703b11f0622884108f7b09fc3b2836503b51ede30c81ae8f57005c21b47a9819a009a3d2c5450da51e7e10a87908f3b003c16981f28f2f17bc067479183ae0ea40ec478f802e10ea3c5c05b09291e1e22284108f070dac092475980a60b14007875901bd1e0612c83a304a91df615c8307060607bc00082548ee70b1c12a476f84424a3a1aac59706a91d8627584868e9f005c0f7874f04b11d7e143897e8ebb12f422d80ce8eb7016c00b83c50eb307bc3a7c255078e0d7c39f474384b21cfc12a4647858e1d1432383cb150e095400981f303de0cfc39f4647858e1d14323825907a21d0a3a2c61d0c3e1ab23a1c057035d1cfe17f83a301691cb61af80b48e5716fc38e47298a8a11e237ec1c1037e002437e4727837606fc4c146ff837606f41c481688dfb085401f46d9838206ec36c46e7837a06fc8d946d9858a02fa36bc49b08291b3621e80468d6b07040dd81bf11a2205c04988b88d670eb433e86938ac6107a337c6870d120eb4336c5f50e6d192e29d86a305fa1b4a323c2c704b200040f946438a8a1b3231ec007241d18d630a80ce8c5710a437581e48c5303e407982fb121918962cc870c82f717948d691cf02f60dec13a45a58c2e162e1e9874a8a6712fc24a4531861203e226cc5970b4a04aa0c4c189020d134630c8a868917169c386447188d6199a212c13f08da0102207c2c714191026267841a880b013412a83c904ad100636083fb07ae1a921fdc6c10d510fce0458087060203da1ccc4d106b31b04344402b8056496a0c3c02b030d0d560158628848300ac1aa41eb8056250a0f0c02b0f79065601591ee819f00ac32540b58056102201cc27b04a900ce015825503de07cc13d835f081100ae01980cf0a6600ac5178a7309b61f64215402b83c206541fd8405005600cc3af8759019e1a9c511803914c20a5c299850d0eba19843318625145e1e0c05a840f0e4e016448541e18ebe1d640678adf0d4d00e601980cf145e14cc26d803919f234644f88d30807300cc0678a2f03c202d443883730ebe1d6435382a10a661d743ad8721007209040f58901167a29bc12186710912096c49041eb8066033c51781e104821c8431a86430afe14cc286875d0eb607ac3c58bfd17da15dc59541eb8c6a190c01980cf145e15fc0ca875f0eb21a9c51182a10a66136c04f842703221f0c0f581e90259090601980cf0a66136c5178cef134610aa0f0c033019e14cc26d8a2f005633cc4af842a816b02d4120875f0eb2033c35382a1048e18d43218033019e28bc2bf875f0eb607843ec8721164d02d63af875d016a198421e8759019e1a9c15082470066033c29984db145e292205ac0b50066033c29984db145e06540158359198631245398427087a1f6c329841b09821c9c0e443598ebe1d64067919f0d4d09063af8759019e1a9c15081950056090205ac1950ebe) (q (ReplayFast.packedGroup 6 0x20ec06981bd0cfe01fc0a64153811e06ec06b8651028a18dc0de864907e21a3c279894f0a3e10b44a986050e9a054a341c1b10ca20e448f0817b0eee25d43b381c10376035c0a2883b01a619ac31b81bd07e2036c0308063029a064c3418681090217fc3f585d70d1e1d320bdc1c10376035c328814510760e44069866b037a14bc29a81930bfe19f43408481029a01840bd465181ae06ec0a1893c8c030bd429a87008bff06ec0de8919028a2552226c0d7089a2a92240c0d7037606f4328444d837606f44ab419d809e125a041c6f90105037e13181cc81af06ec0de816d01ae120460240d7837606f40b680d3033a302c06b82a104a6096412d82810002300421881ee81af034c0dd81bd02da067460580df0c6e0fc43a58a57171e0ffc0e08649080606fc2ff82c707821ab41e2825304b21a9c28c8c1f0502000433f868103de113442f823b094a035c60745ff837606f40b68bc5033a302c61a85ff037606f40b68923187d17fe26d84eb14ee307a240c1bb037a05b40ce8c0b038212045e280530bfe136c4b545ff837606f40b6819d1816014c61f89af186a0964294c2a1124512060dd81bd02da023c2408c1f07e20ffc1fc840313d606ec0de816d011e120460f863707e21d2c29482a1056a30d40bac1750d5914a60dd81bd02da034c0ce8c0b0a5230041408a1903ad14a60dd81bd02da023c2408c1f0c6e0fc43a580d30bfe136c2758c350d4a1b0429445ff837606f40b6808f0902121c60f4481837606f40b681dd07e2034c0ce8c0b080629dc1e2858f09b60a8416f82810a0a30042408c168a531f4c6164481838206fc0f181f503f6109c3668b5e833b06ec0de816d0a52067438880d30c8a18dc1ff83f90c7e0fc439b8c39187e1d2c38583c1185a1be45228b3887831b04353419d87f218fc39b863707e206743a58480833b1c44294863707e21d2c34785ff037606f40b68c39168e19141ff87390e160b9c0dd81b1037e0f041bb83750e26239c4b28b430c020244391819c87830b9c0dd81b1037e25044658ab51566180404883c1033a1c94391c35b187517fe0dd81bd02da30e432283ff0e761c542ff870f089a24fc1e18091033a1e6440287470e162122388c5290c6e0fe431f83f10e9a120439b8711037606f40b68c35187e1cf43918739889a1c4c51e4723837606f40b68c3507fe0fe420183f105662f144f789eb183d1c460dd81bd02da30d461f873d14621ed41598487178a27bc60f4529837606f40b683f90c7e20942408737233e14a43888c350e7a30fa388c3f90c7e209439b919f090214a438a87110c8a0ffc391870b166d1c8e34783f90c7e209439b919f037606f40b684810a521c540df871111ba0dd41bb8b4701a619ac0d8835b0e462ccc17a853523521faa391c1bb037a05b461c80d30d8230b437c8c3e8a530dd41bb81bb037a05b461c823d01a619141ff81b1037e30fc38587390e261c8c2eb88df16721be42c9835b185a14a434786c1166a0bd458c4529854208f45a381b108060fc461a82dd1246023c30585290ed11ce60dd81bd02da30fc5a380d30c8a18dc1ff81c103620fe420183f1037e2cec473892712ca2d0c2ec86010df2164c6168c270b72307c39c82dd00aa25743d98c168e7319ac34786c10e722d02432c50d093121260dd81bd02da30d45a380d30cd606c40df8aa71212232455885d90df2164c61687390d822ab2412c63707e21d2a3f5c2f50d751ce617a85350fd5173639e86f489af013c2628496890307041fc863f09021cdc0cc448183820fe431f8865110a1c4439b888281a706ec0de816d0b9a30c44eb8c0b01a609943738c0083330664389870f10d1066643387151115034e06989d707f2100c0cc40d389ae017c06985cd037a27940e08849109e20941dc86010bb20e4424044d7837606f40b685cd01a6275c20183f9053630c46058b8f04d60704424884f03820fe431f87390e262142069c5cd037606f40b689d71816279461880d309ae307c3b6804f00aa2e3c5e2826b13a91db624d849689af126c0e081bd07f2100c23e89d1011a0666373829681a706ec0de816d0b9a30c44eb8c0b13ca0704069825b04d62e3c4f3808481a717340dd81bd02da279461886490c7e25e44ec8c1f09ae017c24280d30c0219e4440876d017206624ecc1bb037a05b42e689d7181627645e2824313df01540e081bb0542031405f850d001e30d41578c0493b317340dd81bd02da275c60589e513ab024412149c58456075a4bcc5cd037606f40b689d713ca0fe42018979053627544e283f90c7e1ce438989d892f325e44f3c049009e2f140698c1e90bf217c573871515e5217e42f870f0e222a124ebc1bb037a05b42e689e7183e30c431b83ff07f218fc20183f10e721d2c61c872113ae2cec4f5c5b9184d275e0dd81bd02da1734618872113ce275c324863f13de1c544f58a8893df06ec0de816d0b9a30c439089e713ae192431f8ae713d7135c4a6804d14d5279e02d84970936163c12d81bb037a05b42e68c31129a30e24ebc1c1037a126c4e8808d2346275a4adc4eb0905175e2eb87130e22256a2ebc5d7127927960dd81bd02da173461889e5037618fc1fc87390c6e0fc44ac893f0e2a1d2c4b247b5854207040dd84db0f6927963908c388ec70fa43b181788f6b031404a8bc48b23) (ReplayFast.packedGroup 6 0x355415a8db6810b05fc0424a3d80b2016c7a2439d80120e72249c5390925281e02c8a068b3716542cd42a780120a9a440c0071101179602b8a3c8bc7179400785e28e4f004c3934a8581c200140214a8380b2016c7ac4a8182fe05a253fc09f0b520dcc0c8817094fb013c3f14a7b857a02d253ac307118929ce17f83b10535194600b85e300a61942537c45104161ea2535c49b0921299657c8065004d298e282843a910b08844424a6189b60fea3b2c04d0ec9164602a85070022164252ec5070bc1190e02a864294b3286c5174a538d821982517c427145e078a527c71f1497096c3454a498dee199a523c21703e1290e7eb8da9249241fa2a0c541148529163338a43860e1b42520c50d07f528fe1108236947b0a141c082569477096c5704a39860a03da51ac6170e9128ce39d83c094631b043324a2f83ea49ba513c2ad1e5528961ec874c944701140208a1f860a08ca50dc6af0d351c1638286c113ed284e12d8688941f07d40f24a0b850e0e62504c2b3048d281e27c8503019e130c2e18496918f1c7c34546fd8e26495a35dc37b2339164621b8591087509f613e8b1a892718ec319853f0b96124a153c6fd054d16462c885070d76231a3e8c2a106e60f123cfc2a103c509fe13f81da854f1e7c15382150fa207c40ec82f7079e24c405a4a018a262472435d231042e076443581d693f724c401547658eca09fc48849f78a260b4c3544651858a19424f7c43d1439220619f888093d70ad404f49e781d602d24f2c2650485144625189e289ff144427f80ce93c72bf4208475983fa1d624bcc0e1010d1136226874e8e0b26c428982d30f3a22244f189790e09278e4d8851305a61e744448705007610da4efc3cf05ad190e2c8864293b3126424a84890f560d543c74643918e141c3d586bb0f1d0ade367864306120c1c02141d583aa0ada4ebc2cd141927561358244919b136c46649d183fa4a424e0c3af04ad26be18282f0934300fc2da8044927724ec3f7498ba07a09cc71f498186f60362151c49b0546109a3acc1c90eb21f4a4bcc30512bd2596390925692bf07bc0f9835f04751ce6105873892bb1114213458d8b1a01024abc4491aad250657c894108212556317863b0a2d253e0fe820b1b3d252e17d80b4928b0a848b849418ce2196a49fc2c703e524f62b6878e927304dc53887bd0249212621e84db0f55113600b891d04424a3c0f8844d10911e2621e856d0f1124d606d865a925707f40fd8d5e924f05fc08449198932125430685e90b9502160428b210115166e000859b0b2e04240388040922306f40e08084921314243a54907892a183c2e548ed87520e842c748e7809a462246fc3c7016923761e383c924f1232e00981370272046c0f881f305f208ea3d3c4450f4d23264e48f348c6b12644d386348f07004c19f878303e1222e1e481f2910b00240f848838012220610e81f090df3acc75d84e51d6121b62728f1e90bf06fc0de8106909310b4424885e90cf0bec07b485f885a19a429d86a30da1212617e8668904b0b1c3c0480584b60dcc2c747f1887a1e220c5c10d020e062c2b547eb86e6295a3f2cb5503951f8e28284990fc612523ecc0fb1d511f5615787d28f8f0dec8a647b5888a104a3d9c2af1de1119600a84650af610e23c2c2f705bd1da62f385ef092d1d9e07d8ebe8ebb0a84506475b83f6451c0f1875984b61f623abd1891acd1d3e005846708711d1e00a84388e73072c36d865c8e5f15b44e4472584b61fea391d1cf04e91c4620a86e50ce60732380c4a308291bfe15087d28db3110c20946cd8b72458a35dc35509311a8626d92968d3f16a43b6468381f63ac21cec215073905ee0bd8252830f012c0c3467f83721f5233ec4590eb919463a792788c8f1fc424a40db85ea036a315c35f122118a625f89808c4726ec31446018eb649e211bc00f138108d611b83fd046917fe14087c68bcb1d643ce45e380a61b622efc26b0485175e0dd86468ba30e244d045cf80161cba2c9c053135d164602a895e8a630f644c544f38dfa21b2245c0570dfd12061b7848a889b16641b143798a9214c210fc013043d0d6e315865c86af126c24a42f18a7a03d2173c05b092d064e360866281b714d406d88f30fd505ee12a8053029d054e2e8862f0b9d054600982bf03e5053e000813714e21344092414d8bd61cda0a5c2f705ad05161d3873681af3c4479984e51e39034e17c83cf03d20b5a03fc0d700fe055403f80d70296035c03f81bb037a0544476407f837a01fc48380d70376053a03fc0d70ca20534069837900fd034e0e081bb01ae19440a2883b01a606f43ab87530bfe256433e867f129602340318b44829b07040dd80d70ca2051441d863707e20b9c17a89350bfe0534350874c829b07040dd80d70ca2051441d82f50bfe034c0de82ed029a19fc2eb848080ff035c32889df00fe164c1ab844c80ff06ec06b8651028a277c03f834d06b624e44f1844c80ff07040dd80d70ca2051441d839113be034c3358645036206f4324877723c20fa44ba91ad0fca16444a2817b05e21a0c03f87bb0bca178c2ef819310de254433e8019082e17fc23d864d0c0101fe06b8651028a06ec4958945038220ec069866b0c92100c31181530d7617fc32f86d300fe12042eb869f0d421e144a7407f838206ec06b8651028a)))) (q (q (ReplayFast.packedGroup 6 0xf4401b807d075606c41ae80b500f203940598157231102ce0d7862f031d01e603c802d075606dc0dc80ef06160f440d8835d016a02cc17c8007007d02ce0ae819480fb01e401680ef036e06e403e800703a60e941d9829d032a02cc001429d853a0ece0e983a507ee01f40038079006e00b41e880ef047a06dc0dc83b301a6065407a863300060f4e0ab81ae876701e401b89a0853b001c01680a10005074e016800700f200dc579815700050656406880b047e203a03ec079006e00b41e880ef047a06c41d7807d02bb001c40e407d87fa18ac14a4079822600b201bc02d0226001c8aa803700e2462201bc007005a0f44077823d036e06c40dc88d9007e202c1af80d3101a08fc4078159032a21740d78003060e184c30e8079009e206c35588191026204434a847f1a1500b6077823d036e06c40dc81b3006e04dc404815d030a01f407080eb11520a7400489df115608fc45788df005a06cc0db88ad1152229c0e985f6853b0574907803682bb06e40d981b7026e202401b80ef047a0ecc0e1862b02ba22a41d78453060219ac0ca86fb036e06cc09b83b30c5606e4404815d11520c040d883af016a0f4c0af88ab006e00b401d822b1162489409388b705e226ac31288bd116a22fc34a864f1a3d05760dc81b3036e04dc404803701de08f41f2802d02ba22bc1f3829c87cb096c1d980ef0c5606e40d981b7026e202401b81b103a60eac0af88ab047e0f9445743b3806e06041d943e7805a1a3406943b381de00dc09b81b3036e08f41f38671115217e40dc880903621c0c0ca88df02ba0d7c456802f114e07141d988b08e0703bc01b8137036606dc11e83e70ce222a42fc81b9101206c4457823f1156057c1ae835f115a229c0e286fb876622c401785b50d1b028c90843b3836606dc45381b91012006421e83b3008a22f400288b68ce30ebc14a43e7837206cc0db8137101203bc18082fb115222ac11f88af006e0f96003815c87670f9c1f286530e0624ec107415f879e252a051c15f000500de01b9157076500de1d980ef036e06c40dc81b3009200dc09b880901ca028c455823f115e0e9446f88d48bf309941358b92806f0ecc02480ef037206cc01b8831075e19c201bc3b3009203bc11e81b70366039434683af052a2a2c0c7862b0bf2065401b88bb11821c4c4574037806e03fc0ec468d836606dc09b88a8876704dc1d94671847a06e40d989bd031e20ec2fc883d0e2620cc1e3838a876706dc0dc81b3101219c41d7807d076618ec0c74671837206cc0db880901de08f40d888a90ce222bc11f88ab01a60f3c17d82d7114e0cec05a83ab115a0714597837b17fd19c60d981b7115206e440480ef047a0f1c18588ad11aa01c4075800314ce00b416b88a703a622ac2fbc1c517920ab462243b380fa1bea14ec23f115503be0db81b9036603bc09b91890002016c02b804d00a6236c40f8809053a14f4178928307ee063c3178519085a049a14ec1b3036e06e440488b7117a000445a829d250618ec2a1818f11660ebc1d988a90d1a19c45f98d0709ce10dc678429d836606dc0dc8809116e22f401d85b5053a0fdc45489bd031e22ec2fb85f911661a3423f86711a0d207e46d80ef2312014c0268057026e06dc0dc83d1035e18bc31986132502063c93f83f7076603d440f88190e26203a46dc0ef2312014c026805700b604dc0db81b5037206cc446880707a221740d788b7114a18bc31986130c3a228c07a92831142227434882fb0d562fdc68584e708fe33d444d845f09a9236601f835f1039235693f810c916f152455f481d875e02d417f8b0e8b9f0bfc93e40ef999632e407785550ab6329409b810d02120d741d591a11982173c66748158602075a2e7c137036e06e40d987090df222fc40e8121231223640388a8b0a96236a077c007197206dc0da81b103660cf41a18ccf102a03bc09b8329016a0c14022843d0b9e048445b81051119173e0db81b50b9e32b42bb889f020a23522e7c5cf0826329240ac137199e001c65c81b7036a06e40d98041100e202440a859d024217cc2b58817152615dc65640ef86860cf46658007197206c409b810d020e279c2f98b15016a063c0778305008a1cdc2ce8363019e06944ba4b1583022c4e07d8c0896230c0418281d293cf06244f34b0f860200fa584c04f23112c1609b810692eb06dc0d991c31159161608b800285df0bbc3d1897504ea0abc2c248df86ba237a362c6c50cdd0b461688870960700a4209812f15fb15540864afb800e04dc14e4af3820e04342f9818e95df3ad42df8f1a94f70b2c53d4aeb95d616f42df90e095d73e0c2dc8f8095d31df43534ae795ce3d342dc8f4a95cf16fc2de9008939b273428f4ae580b60e0c161825895c7419c82384b31c892b7656e8f610b7e418a56ec5bd0b723d7a56dc53b0d4649ea56cc05b04a92b5600a87e29383015c4e0816895a7054c2e585e90f152b3e1c68ace95a30df41894acf86a21ec2128c38900ae0942566c05723112afe18480f495770e0c3a54ab98b461c1a055c0870a7a02ac1f94ab78d822ad6344868515670ec42b14ab18bce165430680ce8e2f16e438b4797883a106c2ca8796955b118491986609557130420d4aa9a12e0ad48194aa7855a0acc8394aa58542297a54dc22b23352a6615781e6952f013c02c8e109513) (q (ReplayFast.packedGroup 6 0x1a0433241c189e20acc4df8243037f1abc50941a980a206a493641bd800201020ddc4e513b5051e0a286868247098c121409180aa221a03fc2731299019e131880280c30dcc4f640218d461a2200dc01b0042122c1f08061087a1bea010c7270036122c03380211809019e00d848b0042048c3228637037606fc920896c8043018400d848b0c6e07040dd81bd0c7e06fc033801f0042201c40481470b962062033c4030e4e0ffc00c80670dce08c2033c061037606f40df8067003a223c0a188a680cf07040dd81bd09110186393801b09160ffc0e081bb037a100c0df806100fe0064373823100ce0134084808702b6005460b8c81189e2a340fd869080cf100c39383ff00fe0064373823100c207040dd81bd00ce02441fc8bad1902313c06681fb0913208c0a1882e87f301fc0dd81bf002a049419880910dce1c9c2c686ab07e307ec0f2409180fe019c37387270036122c6028b8f180203340fd802680cf006c245806701222f12033c0670123233c00d407f80c2191431b81bb037e01fc5b780070afe049a03fc1bf03760054092801b091618dc31f922d0b92024403f43e196be03ec5bc4061837e191431b81bb00c20f843938c8d07e20f840f281fb10250fc61f084210c8a18dc0dd81bf0afe1c0c5bc43e188421c9c00d848b0c8a18dc0dd81bf0afe25b40938331000e03ec6028b5f02460792185c1fb0395048e373880e817f00540ad406781f62fa200dc0670002006c03f83f107f206ec0de851680f7099433d4067803601fc0dd81bf0622049200dc1c10376100c1f88727102a006c006805502ee134c060401b8e4e06ec0df801b0ada049c00a8067191a32842bb8c8080cf06fc0dd801b0ada04a41988067037e06ec2b68127000204a40de807b02d20246185885e80f706fc0dd856d024e005440d857701f6305a033ccbb185e2fa2031c263228d006e3228637037606fc00d8061866225b200dc40307e21c9c16b88150c8a18dc0e081bb037a19240df896d0036013c1f080870006462403d8489002a048c6538c7b17ba2dac23986b5055a02fc00e885a8037100c1fc801b0dce0a5200dc1bf0c8a18dc0dd896d08060fc439382d7102a07040de801b17a22e5c0308489091e000c8c4812316c60334415884d00ce21ca030c727038206ec030848d000646240918b63103a033441c8876803706fc3228637037625b420183f10e4e0b5c40a801b249e000c246848f00c62fa407d8bc480c701845da80fb171d01860e081bb037a018c3c68091136a018447c4091812202544a4401b88060fc439382d7102a07040dd81bd000e048c00d8bd7173a2d9c40e80cd107220ac426887700ce1224439401b838230bc5c58b5d103a006c426823f04c6218c3038bca803706fc40f88c30036079240fc1bd047e098c0308bcb0c0e241240ec1c1037a23f442d80611371206e07d8c3e902b18dc31f85c690271b9c62e407b838206f4488807b010d1bee0e081bf0df5204625f841a901f07ec600480d88ba1072381c007024d025e255809384d62532031c1c103761c0c031809300ce20c404b8846812707040dd81bd104e025c4104063837606f4032809300c623aa381c80d00c61c0a406c1c1037a212c0338828901713ac3bac2b312451c0e0dd81bd11f6024447746fb800e0102355c0fb19191a46494814311e9163607d8c5c8a2f05ac1c540bf838206ec05f44d38a1a0b62149c2ad03c501ee373807a817f24cc05f8855012e20d205fc1c103761dd203dc07b017e126c1fc8403052e13143408690817f102c324863f08fa135403d91d30c7e1924205847d09aa01ec2698681050e0a4c24d83f1017e145c0a58aa10d51145e31f8649081611f426a807b038206ec47b896a817f11f431b81c10376192420183f105b2163405f80c50022145a2c6c25b0df6163435546fb98da256c5e546ab8d56256c5c1914719311aae5ae914717a11a462c68691236e2dcc3c38ce48b1b07040df80070b191a465b983ff080608c4208843d08a21994681468d9fbe19c607d8f448c9f159c2b480ce8c4b0bfc11c45f9879a0e2a2fbc163071516d62cf8b1e886b0a740f983d50169088e1118815008d0f9e112881487cb168409443b383b21cfc0ed43ab90ae011a1aec5a306c50a760f882f903e5085e009926283a7085c0ec41b1860a03e20cacedd1dca139476d418f87a204aa0aec00d025503be003812481d703ac7c785bd21f903ae2dc85bf1f2101f6211845480f3108c27b407385f60b7201bc2fb0d5500b609b802d006e06d40db81b3111a048444f83d10372201c003800300f22244180807301ea0bc42da86330a86227421a8899035e226c211805902ca338c23f88a080f3001c0db81b5005a06cc44680ef006e000c0dc880700f200ec2a3888f00fa22dc07a88a305f6224c11f8897150e187c30e830b114a1aac44e889516221a440e28c6a80fb06d40db81b9005a201c03c803b000e06cc44680ef006e000c1e8823d01d618f403a804f035e226c309861d1142227423f8be500fa224c1a282d680fb0a841569191190d01e600381b7036a00b40d9888d01de00dc090889f000606e4403823d1132011418280d3112608fc44b8a870c66184c30e80f51142227421a8075009e108c44d847f19c500de0da81b7005a06e440381b3111a02848c4402d805a) (ReplayFast.packedGroup 6 0x4542be8015036e06d40dc80030aca055c3278101100d045600a81b7037206cc4048987240a03cc080c4590a86106a051cb13002a24cc65280a3022a2f3c0898115036a04ec09c924f000632cc0ab81650b7223fc48a8ccf0e1a1bac48d40a3802a0404623832b0145040600a8933194a483c0da81b9036604dc051920516ca040c07f880d10423304415820b11d1028e4998ca5036604dc9279205196616e40b381010302060c051873712b2254449b86dd1995059e90781b5037206cc087882111e215a407981670c66222a499c0fb181224cc6568015241e2e6c4a4924f196525260da81b9094a01aa499c94912662d924a4c0fb181200b40038137024a493c0d08cb317aa24ee273851a926706dc0dc8932831b063405a4933888a0092058c53d016124a62f9856a92231e4414d49059ae6128c6bc48fd8656248247dc4c50d150f461e383d102d123e643583d502d10cbe19780b491eb16d438348f3888648d2477c5430d1123ae02491de919b1484466897090bb03ec7b74323864600aa3e5c6410f9502f6309885d0b96054c02a80bd0bd2125242ec61324e91d3619e83250625067e02a819e8df70c943a6434d887626b430785e71202033a098c34d02610f661ec885c8c0f0f2430343a187421bea29bc60f0a6e033a2d1c5a30e1517be3a791a10efe24742ca85ef0c2a1e5c06748e1878e076c0ec835f0c0d237e26791be91b70fac1fb82d691b312cc135867a91ab139c21348d3979e452c22e861c90cf12cc3c340b18162219a461c2f904620fb416b48c185f20b5c1f68238917f141428b48bd89d627d23b2c64715a21d940ec88b506d62bca45dc34307060c4a45ac27d03b2076c17f80b490570c14078456582ae159222dc967240e116c41548b386d608e220bc0cd09564882111c41b083a14dc32740e7882e04dc54982230a8601d407a864f0afa003409b87c3008206ac073864e90c3136443048b18662283a41dc17710760322457c007171922b625984148f5b096c3d648a78526380a1c3c26304890e0602b825704aa0e1c1c088a69157128c313434f884e0d3c20842a38546189a454c20b14c9229e15c80b4914b4a0408448a393c6189c7c848a183c60254013489f82fe02aa44ed1b11e01226e00084c1092d078618981e104ad224e255894c911f0f5430c889281ef12542488059111d00be2a3802f01ed01e62928078905b0fac1fb82dc8e6b1cd41d8882c87af0f5c3a548998d0a26a4344489787de1d2a3eec597019d0e9e1d380b48be318442e342f58be223cc17a46098c1214943ee4309860e197c3d24037861200da44ac46b0839224e31e81ae912300348aa488f8c2606ba446c8131c223d141358f50911705a40b680590b8d13fe06784ff0b4f15f421d453f8bde14d629f80ce87f3150c1fc436f8b4e0dbc38540798c0601e217ac53505e9221e4458887214609cc72a488ba00238bc1358fda910f09941318e7890ef3b7c553903890e707cc1ea8125025a0cac465486b87420f2405a486583b60764189888b0c0d218e00b81ef100207640eb83cf0035217e4988345065210d4092485b8d821a9242bc1cb08260c5457e48558a6626cc0f58810909b09ac55e884b8e260912217c42f0a7211e2423c001092a07ac24b483d8982123a41dc53d036120e627882b5013920d638e82470e760a843564833a0f6082c7e9483183420492417c599025520ae2be80ce905318642bf48278c3203ba411c4db084d13f627e80ce903f05fc2d4816e81b70ab415780da831f063c0d744f581f63d4223fc52308fe13d240ec2631c95206e09c80b4903306840b448159f7609947bd4813902609cc1318f76902738841328e1485eb0bd406e45d7858e178c2eb825904aa07bc43887830c0d203e307843a80ef04dc0838077075e2bca3fbc00d0342049a3a6c389078a00ac4c743d98c3e0f642f1874c8fd30e044e047e38d621a623e1c137024d087610c821d01691e5e29b871188d2106a30ec615083614dc393451988ce002c02140c787ea0d9457940af8b2a15fa038c4db0c3a02bc29e885d035e49d41f683ef07a20f2c07b80f514e2001c09b879700e2013402781070212031c28c851d062a1554327842d24f201140fa91b304660f043e187e31f423e947c087111e951f8e3f1851b1f551f8e5658aeb090d1f0e3f180fb0fd21fdc1bd87c28fef072c56590168fd3402487091210e2244923f1c0fb2156424438090b88f872bac50180fb23d51e5e29e918901ed1e367b7874381f6427a39fc0fb1fbd006e00d89fa82bf006c0af472d803629ea393c01b0f2d193e00d864e8c6b006c31a470380362ac237dc01b11bd1b9e00d8ad48767006c1d946b58036273221ac01b08691aae00d886a8d23006c50346818036276227fc01b09fd19f600d8a7c8c93006c3f1464780361cb2322c01b11a518fe00d88e08bff006c2ff42bb80360aea1aac01b06a918de00d87428c0f006c39f424180360902300c01b0f85172600d87f68b1b006c33e451780361fa2269c01b0c01123e00d86468067006c019402b803600aa0f5c01b03d5122e00d920083c3006c0f040cf8036033a05ac01b016910ce00d848d229610cc000848a891b116425c841a89172ac424c4489897e000429991db0835100e25f841e87ff015443243f9810226ea1f0c1d70836))) (q (ReplayFast.packedGroup 6 0x163424a8491000210dc53185970c1a1f2431d85ed0bce2d4c5a08b5988062d5e8cb847a96a714142c68491092a0004531860d0f92179c02c804f0f16107c5ab458d8a0a481c5a98505002a259c373867d117e163402c8b57a12243bc7348f8304d617725a9c5050986481c2bd85348c2f2d4c3f9458d966e163430b860496a70f5c3a586a907de49525a8c6f90d72195c39d86af0d492d3e2618534969b09ac1319028969707ec2ed4b498402196a5a3ce3b0ab638b249bc9371bfa21b4761453592ce481c2be8534968b090c5a1c26b04ca38b25a0c50507f6216c3608b3d87ae14144d6861114c6000424c4b3788ba2cdc20e4b3b89362c2a4c4c4db13112ce68f6829b06061aa259bc50508652cce1568b88879f0bd433c43c7879e0f1c12c4839819a20e2598d2590f1228da384c3690e112cbe7308e3b04ca3a7a417c70b06de20ba1f2c59507c92cae1b2836b02152c9e1c180b49643015404883ff0a1a17a429080c90356172a58fc5770ff92c6e2dc904896332a5c71841c784ca071a58ac2b906fa02d2589c73d0fc52c464b78b0f887a22ba39cc4510e722492586c1fd05252bf62dc8ae9890e136c00a843b0ada2842516c03901690f4e0f3835389b60d4a022c137000e04fc0228305014208cc1f6836507a6041a297c10d020e2404494435385421482177c1f523350bb6228820b03c6009c0149147145a196c3e082ed0a5e0d4c1ca82ef07761dda56ac8af027e287e19e8a1e958b0e242c945a58b4a1ffc21d476d8b521db48f1475591b647b22aec55d0882104a3a9c7530eaa1b7a55fc2a102452ac626287fa874f0f241d340c9801a0322554c283009a095a040c0812445182e305819a954f0d9c01541e986be07a2079c54301e523de1fd88f706b12a3610e928e8ea31d449074a8180962a023d4c4510f512a2e9328051009637ea543c6f90de129f600b84370c3a10e22f8c53102d205c42f685f094f7269c24b84c3019d29961bd8a08948b08041f14a25898202424afc509019d0d861b58360899b20b44af4419899a1062509c3ed047516ee2dd8760940f0ad48ee45418cce15043304a038402285a4fdca450cc126ae4fd89ab1db127ee55482ad0566413a4f3c1371341247e37c891f146d0d6e224820106b5277e363866291f338141318eca83d30be40f48230913f082c0e5483b801a20ea42fc3ef11f113fe00884fe866f0ed419b40f58c8203d2415c1c310551d9619587648ea3012c44f46098ea21822421c01310bd06a631981a88157000405546b38d66076a080c45f02011c1600787048b0f210c29b41318b0e04c22ffc5ff24591f0e00387c293b30ae457445eb8a26178229bc5e90a6d14fe2ce853e828b17ac0a2461f8c3e28922a3c2b9007100ee2a3803b1471273600983450255270605d80030082013c94149bf8a8e03ca4dec273228d26ee16d82fb080a0b7a4dcc23b046a0d7c93c49b587aa0f3c0924937926e098c1328e089327185430b86ac90db098c1398ef48d7f21b479c45018a02264c35f49ad8c2a185c35248ef84e6098c86445498a9223ba4d5cf07055e3baa35fc0c10a2a1afa23fc5fd08fd26a60fd83e28b073c7c78284a51c1101f62c1807c88ff11fc2ea8c068a7314e424a49938a921a9235fc501019d149e29386be92eb0f24015496b86061b4a4acc5e90c1a033a4a8c5db1b8607f46cc477589e21dd24a5c013240925260c0837f02d124de6fc826b1d9d24ce25f91e91021246e25f85330c5214e2324c0550022192248ac4ab24e51ad635886748a73107c20d85390c9d12264b4805b091212344d986290a66100c45f85e70d690a8e22182a291ff11242134471899a033c23888f18b3e22521fcc2cd00a609541fc80c28c0b18cc30248e987120c4a46bc4432375222e00b81ee90e70d1414e887301691aae00986aa87c308ac23783e090af05fc8eb446d88ba19842cf880c884b00a409788568433140c27c864f0446163420f41c1897e07020dec7150d3904fe09b81bc81eb00242368425027e03d410c804490f701bc20a8173132521ae1398b0c908718c431c8842803b2b1446b801d10f51f26248849500b2172a302c5090fe5176e6c28ff104023f1a0c7c18f024d0f0e3a883c30c0a1eea0bec5db0b121f5c3e4817c90cb07ec0fe8db290673b140fd8d56905720844198da4904307ec0fe8dee902f3f7c7f3855b1fb1202672b8e8504ca38c21aac3550c1a132439345998b2e166452945658972033a183c307046113f62488703087506e614e81f3126221aa08fc17f020d028e278842a813704dc077402d9972047c0168007231203ec04d8c0914e204dc2b281248137028c6568933194a03ec604922517aa026c26d84e71966016424c85c5092a12e432741b7913e125208fc0a3195a13f44998ca5036e06e40d980fb181248945ea893b1966493c02c809b09b612642e285c303a2125425c80cf01e604ec404811f102d026e0dc81b30135201e5388137104e243420e470da36a004c1a2832b10c913f60518cad0aee333a0b3c3cb07650596027883c82af143c27e41018016265c30e8436814700544998ca5014604045e7812b19820cc40168b65145a0d1463a41158ad20432080c0a312663294080802d01de2c4c00a80031526117c0d0920f2506150c3bf4101814624cc65280fb1812) (q (ReplayFast.packedGroup 6 0x87c1a2870b11ae15043038fa091af01c47ce822f1f4e3d2c3b28f8f002615dc1a281f103ea000c21584db246a10f42048a511c363e8c2788eb300a64a447b8476580e217d600b88d2845f3e047a580711f4e08bc7d288d71f1e005c3b281f50bea3e8c1a286068ecb235c3b28f8e91af3e742ad807116d21b646b98f9f118b0d144424765918a01c2303c071127e093c7b845f59f3a01c40e4897b04ca386c7b885f51f1e15dc1e588d7014635cc7cf8a3f1d6517d6038801702b508be7a5822f1f4a17d43038d728e8b08842338a308c0f3e742ad8071082610f40e58315068a01022facf9d1f4a156c7d08b69124a3e3c7cf85f51f4601c400b91b90d820b4410f80d1068a02d440083a786520c4c30383a70d0d17d60388f9d1f4a156c209843d043e11943d5870b01a2136c33082a1143511de445880105420cc449185cd09b624f21e5c57715fd0d76518835d032508be7ce8fa50ab607d4209843d045e22bc6b9422f9f4a07d40388f9d04162da47cf8f8f043e199c232870a845b07d4445880105420cc423b414f929a1c8424d925e81cf1dfc8b480e7231101c6038814f05e24622038cf5f1e9608b47cf81fd00e2053c7d38f9d231208bc7c781cb062a48d421e8ad5008108be22f822e860f01d409f422d829e01c42f7846f045a3d7a0a7cfa7060e3e940a7832b03b2076c17f823907da0fd41af874d0eca0e2a0a7c3cb029e3e3a2a7c32b117622d20a7cf9d0aee01c419581db04b6053c7d083cd88522a744a6414f8656076c8cd822903ea3d7c31f814f06863dc418983e30c0e0f341e08fa2879716bc03843079ae63d2c7af81fb1f3a3e9c1838f9f046a10e41e58f8e887315dc5b043cb80e200547d28fa71f3e1be47ce8153079615b42a88439157226921e5c0151f4a3e9c7cf86f91f3a1dc47d19151079610e455c899e879721e42be89a50c9e153c4cc43079e963d7c6b981fb24823e9c6b98f4b00e216bc7c785f5062a3e742bb8f5f06260c1c086810724fe224475980a31f462dac09483cb035e2d943a24b6b815e264c5b2c2a116e10c1e1b78139060e287e21e9234860f199c18386608beb0c2c7af45af802a234a038cfa70b5e3e047ce807115363e7c2fa88f31f1d17d6005800305e30cac5b240719f4a3e047ce8f4b00e23e7c4b782f108863e3a178cf9d1f0225bc21e85af145608be09f88af143e28ac538809b0afa0112038cf811f3a3e947af85af00e225bc21e822d814a0cc450788ae814b001c09b8a710136209c41480af0c7222942cd800280e316bc48e8467145622bc09b8071027e07d4117822d068602940e580b505e20c540c440719456026c038813e8b5f35cc7af8fa71f0216bc7a58f9d1f4a2da47c785f50b5e3d2c17781e48beb0cc400a8b6a89ab1a1c2fa84d496d70cac00181db0626096c1268373048a3dc22d7c1fb1f3a3e945b48f8f0b5e07925b4c44512dd16be7ce8c1d1842156c0fd81e3082610f4227844b228e0c2c3a382e3063215b42a985ab0b5e304a5b3c6130f852586214896103c90da61b783690219089e196822696cb01dc0ed4a5194a6216c37b8a5096c715dc51b44638016033c0ab8463086d2d7e26d8ad696bb15b40c881328dcf39143738e5096b311242288e6481af035c5ac912b09ce44525acc4f109d643fa3eec60d0fb92d5e27289f496372c6c82347498c361d225a9c42302fa154a5a5c26316d92d0617d83c905b12ce62ad86e292bf367c6f181fd1b1513ee24884fb12bd2cde2a288108763460c4d983b10d112c66344868507630ec40a647b38d1e1eca367c8110d9d1ece43b82b50f652b0e097802294eb013c42a4a638f1607ac17343df801a0f7a50ec7211e5927ee1bd8f9091e323c4381495992a23a3c131901692a309ac59e8e3291b30bfc56148bf84b62c2a1b4c369178d225e00589c08e0711744fd4565897a1592261c059098618d602c86910929130e26184bb12b218d207cc0f903620de41fe91a4885b100c25f848d0e06124421688109083183430a84908dcf391c2dc867d0aa615b42bb851b1c86136c903467d8aaa192620f8505893604d20a7c28103b50286278842680830c4c09b91890136001c0a780a1008113f602c85c3093111ee23d80fb0a0a005433e88bf09fa259c46c865f240e15f42a2889716721b9c02c888d123a192423d88b7166e254414c843d08fa23144208f5116be2c62420c8411c26451c69a484196be3ae46bc8f65019a07ec42049518532247407d8d6f1e8e3abc70b888d019a21040fd8f5b118b0d144004897918a225c3f944fd8a0a481c2bd857d12ce23642a280cf002a2d04261849109fa17b45ac45db81f63db22c6c9510bb62d2c105904a88f71634282847b0932000421b843d143a124223dc58d08161414373800100b210dc531860d0b2e172c31d85ed0bce11ec5a08b5688f711ec37380010a0a10dc02d804f11b22ce432fc65f14e92ce60eb8791167111ee37380590b1a00042828437087a016c027847b16a62d7485c8b5f1cb12d765ae826316be17747d54b5396a610425afc4b308212d767478e1d167a177223dc6e700b216340008a630c1a172c31d840b0a0a10dc2cb8b4108f6179c2f6919696a7405c2598e32967b09cc1328e588c0b18443024ad797122b5c5a448d98a0a1aa459e86a48f931c8446c458d8a0a) (ReplayFast.packedGroup 6 0x7f40e588f5934a0c5447a4b7392fe1bb430e8019046a07ec0a9807110f316e41f8833110f2072a376c61d12fe018403885af0dda16e42828b6b1ae1141628291be8ddb07ec1f881cb062a0cc42dc831306e61c74376867d0aa50db620e8a531462159c1b64661893646fa30ec97f00c219847d48faf03fa496421e861d1f22079422483311aea462430cc09b14e21864022461d8e8e18744b34ae988de22ba330c0710b5e3ebc7c88ae91f561c845b98d7508de46848df855509361b7c33a86f70d5e1982574cb731aea11bc46f91f9115e387475a81f525222ba25b9cc29184a07ec5b883f1228e072c1dd833305c60e545b7c0fd0f612ba65348f72814b0294242497f80c201c47a6815312fe16e45748f4916d715dc91a8b870aa52ba67a78f550b721be47a781011ad208d41008709934a1c1c38485b492ff01c42dc84850936106c8fa843d246a3d22236c97f230a11b41b64a338022234a425c4e50a351c8e2aa8b2c894f28c48f98a5280c301c40308f8d1e8e3d6c39184a71f0a07f44258f7f246a0d6c43a843d1ade241619881cb11af0c54020484b83fa005458e843d24b23e2a253c5b91f1a3034608864d109635bc5428f7f0a3615dc91a84db09c613742728553087a3e242c48a51026a115c7c384a723e1212e0fd83f103c6072c19882a1062a0c4c7c5837313da27f438e8f8914663e1a391c0611f050296132884a80c301c405280611eae1c8c7cd86cd0b7248346208c3d090e12147e184e309ba2d4c4b747238b723dac3918fb9241a389c8b38ebf161a3df402687588e473dac2dc8c41187a2a149068d7f1c4e07ec1f8830b228e078c1a48fc30632459c1dd82e31d7e478436682ad0e450186052807100c22b744a98f5d1ed228444b7856d087a1d1a35bc15b11ae462203ec6c110b60fec90389ad07ad018635b80a502a601c4030807d133616e47c981fd23020c544828d71026e04342aa8413087a07943ffc331008101f6038899b00fa1ffa4cdc5b912a715dc91a8553081a04d203ec5b90c9a254c03e851b0aee48d426d84e5142210f45288fbe80fb306460a8f99090a121c508896f093a12842ba856f23e201f24a9c5b910a6254a030c6b7014a054c03880610b724834482899b00162c7421e896f15d2056c7124ae980162c7421e896f0b7248345748f7b1c4a2c348b38ebc963b29b421b4ae995d23eda4cdcd771a6a459c6a78b0d002a056c6b64905803207ec1f8830b046a0cc443cc31506260dcc38e86e98dd21bb44d288791335205625289e280c301c403080710b722a1458e890510292c768b18d78920b16e4906875b22c60134710481580e216e440a8905090920561f8830b228e0cc418a8815062628441b986ed0e392a1648e8a6d89b6146a030c5b9241a29b428d813500c2136c24d891d06b2254c1438d3480c316e4906851b026a136c24d891d12a634d46bd806114ad29b653685b90a3604d426d849b123a0fec1ac89530542096c1218d6c94db16e4906851b026a136c24d891d12a634d46b68d7b1016459c6a7495387e20c2c8a38331062a096c1898373118e1c6a46bc137250604fa35bc0a502a601c457389ef11ae3d2428d893b0aee13742728ea90d6e458c7a846b79ea6136c326866b0d820fec42d82a1059a14c41eb8f45135a091c58e895306ee1adc1c9860a93df2bf47aa48a389b6104c387c43d12cd02960528fb08de31394176c2af048e06f424340a5814a3d820dfca3113de0d62052c1bf00e202941988f4d11460fc46ba82ed1f2207940fa86f11f56128c59484111d6a10f45428e1d13ea121413984230cf61c3c37a46f183ce0a843788a0d1f5a2d5c70e40a5814a3d347d481fd230228fe18a8faf0e7249646ba843d0081244e2518b28880b21d46bb40a5837e01c47a682ed1f2210147d584a30f0e02946ba44059f22244c75a84e7165227d424d84049227014c3ad91891ae90bb651f801505da278c24d84a5080b38741438a0d06b2101434486cb05bd0bb6029875b1aea24748ac84db13ea38720bdc25b02f506fe03881bf05da3d82451c8751f510bb61768f4d1ee63ea45368faa85db19ac7a68f73184a30a47d481fd161a4a4475a8e1d23020724176825b001a35d4489849b11452d962528626837f01c40df8f6116ca0cc47b98a990de23eb20dfc1bf1ec1077e150825b11ed06fe03881bf03be2d965b28f4c83bf3d347b98f9114363eb436086f103be2a8e1218247140b096c1b9866f06251bc60f381e5054207d41e081930e761bdc37841df8542077c55188f6837f3d345b28f4d1ee606fc6178eb50022278c25291551c3906fe00a89e3093606fc7d6835904b6281412141bf8e7a0abc3f081bf0d312d967b98fab1573128c13291631097212c33d4a3f9f5600542884a1b855e26e62728922933f00042884961a4d225824ccc43d127b07d445748d79e8e3d3c4798f488fff3e547cc87018ab61c02303c1f50c0d1ef616387268ecb0b1c00b81010b4a222c4ec89b88e4f0f043ff83fa8c0f10f4518422f824a1ef40954071845e1c34038422f845e3e747d38fa50c0e3e7c3b28f8f16c610e41988d73026e29c404d88271052243432087268ecb3e9c7a58fa50c0e3e7c37c822f00e204046b9820b0cba10f453e46079e963e747d3822f00e21d947c79235087a106c20e85670026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a3a2c5bf06f627b2226c7450899036e1008451245e2e2406d8b4897eb3a348ac8de297e739645f8d1591b612fb672d91591b652fa6028915697cf10f45bc4be5862a26125f1ca81014e215a5f0c331119925c62b6833112e125e6028817f12f11546243855108552f764488e9c97b322446a446c78d8e0a7a5ebca71013616644144bd5893610161fd840506b122c62b6843d11610fce20484cf07e52f4e49592911a650fce23483f292fb10f44be810c97a3015c5154bcf83462a024d7ca2b123a119c09f89af115d22c645788b114e12f2e27386c1055a28ba5e3c0d306b92f1688490ed0202378a5e1c23313412f060fe9258860f46fc237830694b343748df8dd28a3b0d0c05a417d8a5605f228cc4f1056a2962076c91d0e9e146430a80ed0a392efe15a8b70977b07740fd895e9253041c494810c977701648c44bb980b228aa5dac63d1b6107ae0f58aaa97673dbc23d8f7887f300341fc4bb18d1210f49214bad800e11bc09b91bf097227021fcc50d07f202425d4d1891b0d2e96763847b1da11ea610087a897433f6c23d8fe4973b11141a74b979612362a406c26b16d9086610c880c9707013c8ad4b0fa312370257bc05522b52b7e8ab8d4281b7036c0134a0789e2281a556c13f23112a8e1328b6c949707ec4ae8445114110ce79389d11c09086610c8432833b13040e8819d03d6106a4fbc43d24b1274e02a891a92a7002c578493580b628aa465c1f5252122ae8c48dcc84ab014c166825483ab0754567417b82f607223cecd750f3a3ad206ac73b01a9210e1058449160e009c2b0929111aa24d23dec2b512451e768ac8e1c8c93098c3f040338c9200cc0308a1500260d140f989f703e11d9600b8765127d1d761b0823a8c93018401982d38026087c1a287bd03e50b162729216814b1bdc19886f280670294162807100660184009834503e60b4c009834503e60a8412383730626210c0818648881f1b0434342d39ede24ec4258ead05a63de2162c0a500e200cc0308f4d1ee63e44009834503e647e41508eb50246224470e40a58066018400b88d30202005c1a28801053a08ec1f683f507161d32041c6f904161972019c03300c2020c05282c500e20d14575914912763e243ce8eae858b018403882c510963f04009834503e61e747e1822f0ab604dc3da8d7e858b10849338b1f00260d140f981f1054207d40e5831506260dcc12382c5127e274c75d42cf858e2bda162c5b90eb90296041803300e23d1c7ab8ae712a5020e019806100e202940418f7f059e16e445585b9241a3864506840f058a3e5c3b08eb09157458c7ca42cf8f0e3dba041c03300c201c41678f8d119622ac7c280170a36136c3d5878f087a15b40418f8a91972e647b642cf8066018403882cf0a36136c3d5878f087a104c46585551086043251fc2c701a127de14e822f06c2222609b823a8ddb13ac28d42cf8066018416788ab0dda01c232fc0170bd627dc32f88888ddb0d1406886ed13df2e5440042cf80c20b3c455c017043e0d1406887bd853a0b0c398cb15016a0e9e1948312859f01c403082cf002e087c1a280d110020a7427f86c105a20e9c05a44ff868a0344400927703ea237427642cf802e278c24d8017043e11941a280d10e16200414e82cf155a07d405a84ff03921cc4525440584b62b7a052c0331e8e3d244f780708067018403880a51f623e0c7a68fa900663eac45586511f2100ce7d48f83080a3e4422188d51d6a00cc7b987878026178e1a28505972e07ca202cfa91f060d1440081f5147e072a0dec2b314121d8427581bc8067004c162805310e21e040194237905a10d404d40a580c201c47a684051f623e0c7c885051f56128c052878716523dcc6ba8eb50bc608da282cf9115463dcc3de8fad0a0a178c5c14aa39f222c3c7d686c115452e6e26d843d14a12a8e009834503e60a84551486f83be091211bc2210ede08dc150886f12463aea3dec4e5124627d44ae82a10ede283469a44059e9a018403880171f0610142888faa8ca3005c28844059f62005c5cd86511d6a1ef47d684eb124627d42024b9b9ee62e6600b834501a22e5e0f88b95854207d45c64b8f86b20e6429ac1570a692e361238b8b86e613b25c2c31506252e0e5948eb4970307d40df4b0f89ca25744628d748f7b1ef449f49e1866217324d2c37313f925fe267841e91eb2adc20f48798b72108a3aecf6f08463dea380c54d08511bb67bb87011ef5108e4b7848708462842282c49b094a0d641438e1c880b1d7470e406180e201842028f6b0a0a3d8c7b0815315ba3da43768b751eba18645b146ed9ec63dac7b486f91e8635ac11a820b11ea227a282c4051ed601847b08add0b5e2dac7ae440580e210147ab8c41187a01847e185051f723ec435c8d7f16ea1ba630c88748d732e2444f83f1228e0eec35c450580e23ec437485051afd1ba66208c3d03f60fc45b883bb0396072435cc319062e0b8c4f0461da4b210f458e44058c3a054c4bf80710dda269443c85b9080a1ae40f286198662165e8c4809b14e218642cb88288d7307d40fe8f930aee2c3c2144405846a35c46be84051aee15dc0fe86e90d712de68c4861995aa186243cc01903f608d443c4b7386e60c4a4d2c97f0dda01c4030861d02a62dcc2dc89a516eb117c0058b1c934b08d46be8d770df2) (q (ReplayFast.packedGroup 6 0xec47eb8fcf0aee48d45b0843d16f2360205cc3b101720e3c1da8ecd1fe201548ab8b9d1b190ed61da8ec500aa455c4c643b588860d3c02c80550fb10e3e05c838f0aee48d421e83b51fe22bfc5bc8d8c876b48d421e835b11e62de46c2438f9ff240941c786711fd10e3e1568c2f0c322a62107c4c509ae0a1c0a2c1450d1502e605c820f0aee2bdc7668ed306b628dc30c8d50841f2bdc76a40b98dde02e47f08b5f204902e66318c65055a2db48ce86bb052630bc175838f076a0d2c81287770f6248d44f8879b0172083c305801f01311bbe377890f16bf016c2bb923513e210f426d8a07893216a45bf8552921f016c5038b128ddf243c5b6919d16660a4c61786ef00b2013c39d9235087a03ec408888c8e770dec7ab46ef811e21545898577246a27c48cc843d09b61bbc20d873b09721fca589d1891b29243e48780fb1479243e4878fe8940f112410088a1084d243e1ad91891b050ec680a83b11f9919c602d82a2876319c47ef83b11e9a0dec8ce872f95ee3b2a338c321189d189e5af84268763016480e835b188d03be6218c4b01de3fec80783b10a6703ec03843b1a0160ec47ee80570a6646246c445339fba08043cf8a5e8763402c5228d8903d62fa476441eb96f210f405040ef989603bc57680ef189607ac119c0fb1ea507ae0778c4b239a03bc6218c4b03d608f411983b1017631621d8c0bb140e0ec427ac1c10fb10ec602782af047a091c3f0837b111908ce1f182010f8e35a20f5cc4301de312c0f582330176305402d82a323a908ce1d88055046613d426d878b0936189c8ea44f5a2f2109c2248d848763305402d83b11406243c6c243b185463b120f5c1eb064219c20f5c3b103d6112410091bb09ea136c47f44f580aa14cc27a43b183d6280c3ec41eb81f635a2077cc43189601640778fff20420ec47f881eb1fc2409452f82a11246408c2788b69188a3b320f5cfff2042016439781eb22ae3b32397cfff07623fc46c684450826156c81143b1a04201643978fe1131e409452f825b05ee0a84367892320460ec426d901f092a1f8e24d894c8e5f40840f592251d9907ae27882af12464092077c0ef200601640f58fe514be0a845c4872e83d701640f5872fa31236420f5c20117120a841568ed117c20792077c05901de07ac7f5872f1fb6297c1508b8917511cbe5228d870e5e02ec763472fa2fe467419883730626401c5f2900483d701640f58fdb131e401c52f82f70e7a0a8436787e3076240020f5c2af148a361c05d885520022c4c80340ef80b207ac077872f14be0a848ab8a99931a110c91a81e3040236524c6cd8506b63fe2397c0ef03d601648ab80590466309c4e48971153111d693583de84670a8c7ec40ef83d6016462c8389131e297c17b82df07da1f3c41b83d5046623a40b480ff01de11d44c681290e5e361262ccc1518b23b144798ed498b313c48bc8c538eea3fe260acfd9121e3b0a0f5c05903d602ec60a8c53131e297c17b82a10d9e0ec40f182011b2a2c4c6c74c15817629146ca8d930aee3052629c0bb00b2360c22482012376246c7f141eb80b2281c629898f14be0bdc16f86cf07d60f541d889cb0ba207ac0e84a07a3120abc5038b891aa1281e1578b89140e246c6c74c539d86281c42a8fe2989f362c2248201203a496480d4c4ba0123ff4621901915ee3b2c624c2b509e2248c80e4c47a312362a622d1571b1910be0008533126610bc408498d889208044c68c4506b640ba622ca030e7a3b52621cfcb1f923f4c6208059000601647e7800d1d82028422491891b0131067a180fb1f992b0e0668ac2987f015c0194c3da41e37fa61dd20f187303ec0194c37a41e00ca61ac00111a530ce80b8a0d1c65135636084d506b130c627589da985b015c9144a7f82b63812382c0510e0914d629a835890771d8427582b314fe2822382c1a11075197e382865e827f04dc005813f086e14f49414c2b895604d2614c4a502692afe1318cb085034a440fa828087570cc404d4281957e222a02ec92103b60a0402e40ed8e9e119c48e844d110a08843b7811b01da0eaa613c58d1fea0f8c7ec4c259c6a080469b4c238d5e1a62610c2650bb9307e1fd83d710b5307613587e0946b28d43a4843a8e571cf43954c1b91321a1e3368686983309ac48a4c17820a173a60ac6f90ee1118627c84610f5530462d489ec981f467c5984c0d89a6145c1508c0b89b6248a604c015249d2a4e2d1866294270a744008a1324ed18960ec862503b501d6005845f0efe2a4c001854300ea4a0a603c6c108d9301618a824a8b9f07642e781da93d70cb40ec428d89d627aa017c28d005d300e251894c899b0fdc2664a8d816a0afc5464723862a1c8a600c49b13212ffe18a8b2c97fb098c57c432f865e076a5fdc4a51093120c42484109663005c0f981ef066207d45984bf9952212ac2ef809524411fc626d8834845b1be439e8771045a15b43f8925897ef136c4ed4523894a264223fc52308fd2ef60e18bbc912f117c44b4a6394c6106a4acc23d12b1254611e895091e319044784b15897e2ad21d8c4bf07610216025808490bf0fb442f40c786d6031a439c2c316291b3e3d286ce866f0d2419b480f8c1a203a403c4bf0d15140632085008ec7004c43944c9868a201a0dac1b50ec511c62648470969311b438191cb07fa) (ReplayFast.packedGroup 6 0xa84068463780122bc223ac0110a0e067c4078ad2885b3f74718826b20190cfe00b83610af60cfc09543f38c1e171a1b4c017229612348b78465085a2d220f5c4750a410416082902f020a40641b4900f133607aa1b4c0ef00b6041480c81eb23122dfa082c0ef020a0da480484e5203a2f94272852914bd0da6082872f01dd0aee8c4895d1b150416077810501f600cc15d8551057627c480942bb8712015c26d8aed034214843a68949057504160f583f301f613c4077810522f218da082c3f301f6023c077805b08fa108405c88710712263c52f91890e9a0bdc11882df0f9e0f5445d85d102d204142e280ff025224341b486668c6f2f8c5f386371e9d21c67a1879b1ead0fce077805b03d621c48c483f290e303bc0f580fb00b61dbc8ab89b88c6f248c29bc2a105b513d62ad88ac87b30a1c2628a0d13761d7a16dc21f00b621c431b919083d70b6c80c83d9201e2f840f543d985b64064077805b1fea305407d8f53123614da16dc3d901de13d476284f105b60a8452f8a4489eb0f64077876f14890f6627a8b7901de10845f082e11d960f646248fcc87b34024272901d0e7a474c02b8ae702a631e4580856d07b204ca5bcc0ef09ea1cbe5108fcd203a1cbc3cd8eca8e5f03bc02d915a89eb312c5bc80ef09ea014c39744f589ea404c2dc8c4f232a3b52627d225187113d68ad84f498972de40778c45a3a6310e02b8c3896f32de433880ee96f303ec60a8b7901de14dc7ab4b7981de016c29b8f430f362de229bca5f131e14dc3b783eb1395309e52f89cb131d305651080ee97cf3d5c5f1cae5068a297c4c78013003623a25f0c8cf01dd0fae02d83eb07ee0b7c3c0480593fa20144a64aed89ca13c4764476f801a4862397c4f51096404a27ac4f524ce1e6c7e5453797761d4227ac84b1d91101e3c58a770b8a15920dec37306f6096c5f18d6881df06f40778407203240bc4cd8ff4880f13d400381bd2032403c07d924f1ea50d1e02c8a66837b0d1c7ef81bd1e9a1cbc0dd9008837b0d1c7ef80ef1fde13d429b81bd080e3b2c31e868d917a38ca203c4e515d906f61a28885202a110c0de8ecb080e319a29bc34709ea001c9279008868f212c29b4073826e001c44282210ede0d1c039803e8a6f13d407785371fda30e45f08fcb20261e6c76481a101360cc43464be1868a221480988f3201514de07784f517c203ec29b8bbb1eae3d0c05d879b1d5114de1a2888517763d3c221853697c3001c07d924f1e8d0d4e1a9851a89eb13d480c80ef1fea2dfe6c88b69205913d627a8fdf01de3f646c18445246a3fa25afc7fb24562a52576c4870b521af41b98247055e16e47e64a45a3aa3fba27ac4f501de2912050c445014129165228fef1b163d3457687c71f992bb622284290ada27340978029042f07d410b4a4581f63d1c4dccd6916d23d5229bd2351ead13d6077922509ea14dc4ae8d510eea365229bc4f107e513d66298ec487e73b2c6a883cb1da90b6e4918ff881eb150c29b83de81df03d480c84f5201e0b6c0778be903d50b6e07a823301ea3f9427a900f07e63f4c16d88911da2139c156809d013e032c0c8885710b348ac54042db81ea13d480783f31fa636447f284211c7248941708ed105b6139c156885887e7252c0f5c93b1da103d607a8fdf01ea13d44258fdc81eb2dfc27a83f301ea07ac0dd803289931084057c345026e13245388827015d07ae5f48ecb056626e480e40f581ea30e4912926703d63b5207acc3914ce0024210920f00a20d1407a809b105229c21f9cb7f09ea2f8457681bb00662dfc6c58fcd148a405415784e509ea1084912901b05c23b2c16d8b5f013a012c0bf80cb07e6215c04390170fc7096c3f14aed89ca2bb45f2cae7090d2bb64a58aec97c3212c5bfc4f5201213d45bf8533084202e427a8fcb244a14647644b7f8026000c299901300a21dd476441eba3a219840f54b5f9d96362c7198859819a216407989bf08352636027891a8d1b15dc2e646278e4219da27ac62709ea17043468b7f04662d7c4c64b7fa0323d345328eca89eb189c346872f04662dfc27a891a96ff26345bf80550eea013c5f04b7f98821e6c07d8b79a2b63aa24c6cf5720621cec2de89fd2056274c4c6472fa0323d34532872e8c4f016400180130c4d2bb680c8b792039189e3138ba100b2246c5768b7f1fa6409c71c826b16da456c7684b7f95da2dfc3ba915b17c33b0449b87e096ff3f5c5bf902a974309dc3a84b7f983a38f25bcc7751d952bb67e28fe51fd21e6c8ad8ec28c4f11f4210862701711ef61c283128f3713c43de46279366189c4d985c115da08cc3cd8aec96bb13c44f8479b8f362d745afc7750fb12d767ab8a651da91e6e3cd8fe895db40647ef8ecb153313c4159842b145b2d7404f49b380b2474a3a8c4c10ea2074227ac05509e926360e08ed4921f004c578479b9fca3f7c2bb80a31d862d8405d8d828ed3182c8e646ef8712295a107c20f14ad19c602d891a8c53016c52f898f0596272c37d8949023a23a2313caed2029186619888e88c170e2452f85e50e9a1cb21dac72d14590ec625f89b30c52172c3b4841e81df08cc80c40b981de02e47fd8fc91ffa3ffc34791cd00b248948c48ec71b0e2ccc5c48aa5174102e607780b92012404c7e5900b06b648d45f38d88871f112431340b98172))) (q (ReplayFast.packedGroup 6 0x192c248881101ee47943ee813284a30b1c52f8251000230e41d8c2c704b20e0c3b9882514be243c1d8829f0efa2764484897684a30b1c52f85d71871063612884d30436063430e909108f643842268dc1002e0d142328ae1049e21ac12d90ef171e39a2435d09104c621ac57090ef0e4f2f1c393418d84360944269818d17324242441c34513dd134e10d888309a522de194831306fe30e2441c017237211ec1a282d1043e03ec05a8033074f0dfc1d3461d802e452c06886a308d9134e128821b09a6063400b80d1068a0a8440081f5171a424c84d861d21311d7611d86a19262240c189439b8b7204d4243849b09b61e3c2b6839b0aa5134e128821b08f6005c0c6908f01a20d1415085e30b6230dc733433f848e08ec1b9874c822b005c8a880d1068a0afc400810104760cfc1b08931022a31720c6c01722a203441a282d1057e2004080823b067e0d843c18c5d045e06940c64251947e086e10d84d304a21a8410d82510eba43748528013068a093c0f9829d15c2446416e8263136a0f2473d8313020625fa3aec21b09a60944376878721390946169825089db0acc658892304c6099426d8e75252e442a269c4d300260d140f9829d03e20b740fa83c909d9134e12882db80b62b94009834505b6087c43981f087030e2454a425184a2086c1c084d30d43443487e909f10164442269c4d3214a004c1a285e3187639ea2f1c26315c1134e376909d05662afc2d88e730fbe00ca1c0c25104360e0488690fd222213ac3b08923154a03aa1c0c2510702002490c8c388703086c1288381067716e43768b49067644521c0d0ff1b960cee57c889f01f6096c18a803311d20cec1c041e18b5203ac2e8838900ae004c1a281a303c207c2128c21b04a2437486b90df09a642341598abf196209944918e650d42436a269cbe3167d0946128911d144242a455f8cb104ca39fc53a911a84a328841288009249e134c886909f14ca3e42269c009249e134c53a821701f638641318f6e89a7085c31b8886842f085c0e442519442094453a8643068a134c88a8e7b1ba62ff485244d38e3e12fc39e871906e60c4c468841e84a322dc128890f110d094657c911519622be4850421b8436134c2fa82510bc643c487090f3101642422f1c21b09a617d412880170bc61bb484b8c8901f6098c92380328bc7178c84744d3846e086c15c825189a643c487090f308ee13ac3b081f512462bac0e482a104b609422a3c01b1871134e4dd8c388037005c1c480570bca297c12b85470586006c05a833b11d10ae600b80d113760d1415c822f100204043ae421b91060da400b8c7309a6086c84d8c85868a2b8448782631ce1086e5cc90970e7a11dc068821b054220b448782951846306a639c369002e134c6398c851591322600b8ac8990b005c132826315e239b2639c0172136425484b847703ea2bc463944d395ca016c2698345043e3212441cc87046f005c40780d1068a220c11b4c87802e2b9402d89bb09a6145c2819275068a1e0c642c80110e721cc0f04c8181f6435a321d183166e190a630c22118c131f67438b5d1d1531ee85890b516ba42aa63bce5901f6385263ac5bf0e350eb687082d1110204dc5468181232e041c2aa83a9075a1b5c3454a9189ce2a42639c1c912f6099472945d780b6175a638c26310112cf659e8959217131be26788f498db4a4409181f505420d740f64c6b86ee46aa634c05910a921fe066887e844711ac1114c679e4e212c7994c659aba2e7478045378fbe004c3b58d42884b111421240a189e2028421390e121e61124491853721d92e6e2bb89f1173648d23bccd45054634f22bcc01315e239a22afc4450852257420985810af21de4270855f0f71020e224808298c7139c4ed4c618e4e07ca5bfd1fb09a922de5bf8dac836f013c0db48a984e612cc0364467887a22a2110c6c11131011e3a78221110a119c08d80470cca2c2445b4941841611444a04c5d82ae116a62cc22106ba2212629c2b30ec2256c12385a9094a0dcc54a8e2e9897129486d4b7f9ba62dfc6e84c49894a128c71b4c159c5a2fe47f94bf7911a2be47da4be783ea27da5bfc26519611f3e00b87ce96f3031c11d4b498ec2374a012c555021e04340b9812f00d610340124b3587ee2bca52dc4a510f525ae26d8a5a900f16fc5bc47eda2ae35b20c6c64f022a0424498818c8d2b098c74b465f84c63a42321c80712d6460a2e0c265048908b6007894b166a1704448865f0c861fb450a80330d2a42ec8558e59217e42f44c884a5212208b446990b68d2b28d40a9837b17ce0a0474886951d291fb64a58b350c8600cc0a985c10cbe003c80c9009142a28d480e86951fbd190e32185c1942a2dfc4a58b350b8200cc3f68b49213e42ec0dd90aa9693003c8aa837b16920dec5f3838703763a425f3c3871d012f9610b929097c3375c0dd8de696ff2cd43f6895496f32fdc41a4b49870e39d259ac94b0b8230e24f0c9e10a092bb6809873d201d25560828ffc87e725541f9488b8c1e06a234ac5bf06f61cf44ed824709b61a5415087ab166a0c244454ad3910a447a01fc0e1007d2a4e13185dc948b085c5144a1381f63e6a2e5ca930cc9142e2e580550c66142c93648a39146248a4ddc05707120d14068880113730b0c0f04871902a38ca407c017068a1f3e50980d08e5f) (q (ReplayFast.packedGroup 6 0x3ec05280f712de10f43d584db0e5e248a07bc017249e005c16d8bb2814b029407b873d00b20344150869d09b61a0216dc0d1068a08bc02d8ae510020d8443940f7802e30347bd40a5a19e26ec7df40a181ee029405082db1e020b7487084e700260d1416781f1212207d44ed92911452120c57080331cd243bc24d825b0c7a0d6434942dd81ee029416d8f010142108417090f321e24384273839b04360b721cdd0f121e61cf48708aeb02a6187a16dc0a1014a03dc16d8eff10960e6c78342db81ee02840528c3905b610bc009834503e607c415081f512762e34847442f858e297a16dc0f7014a028416d893b21d50b6e5ae893b21cd028605280f705b63c0405090f1059e424400983450bc615e2050d0f301420b763ba9090814313c4879847d00b62b9449182a1014246443c0821d1b810b6e05280f705b63c2c16e839b80260d1416781f303e22e5477542dd8aee3c1c2e682dd01f60cc4009839b1dd50b7607d8be31d5d0b6e05280f705b60b3c16e85d700b20d1c2bb842f0d421816009834505a2087c30246a1884248d4009834515e2178c3bc8b591cd510be6d5834505a205445b09093043e10ba16ec0fb1eda004c1a28af10bc6385a16dc0a501ee0b6c16e8b5d0baf426c0098c8485bb425c009834515e2178c73742db85b60b7400483470c6e48b407d8f6d1f122afc70b42dd8bae43dc6e482dd21f5175e5ae90f50872371a264c3730b81029607b84c901ee02942eb82cf08421ca412886a11e36357477888431e4e31bc6368e048d430b3c21082510d411d9e1318e948d431d9c3498c6f00260d146308ae10936098c5948e808d27004c1a2815103e207cc11d82a10d41094612886928efb11e459b8ab48e5302942eb82cf0e523bc45228f288e5303dc05285d7059e1ca43b38013068a2b8413291f922411d9e8fc90aa8e530b3c39445d7814a03dc2eb87670f0e3bc23b3c787217613c43b2d0bf00260d143a2c52903e51ca6009834515e22cf421881f087272bc41c9461f98f22c042b6861f0265175e10d82d30026056c1c9c34500260a745bc81f0814b029426480f683df48d43b340a581ee175c0f780a507261e1c365ceef0d7f3bec30bc5b916d50e4e07b85d703de1e1c1c94217842e36ba1c9c0a5072603ec009834505a2087c0198605a37210be1d380b4872710bc49d90b4842f42d421c90ac814b02941c98251042d13f677d8ef91dea0f362bb83cc8727108434982168683355477d84391de502961c9819d04a20d0407d80a5148a26cc7de40a58aee48d421e89f109b60294302805909fa126424a85a90b8a12e42a980cf0aaa2252302ce21102618146bc40a584ca170451481cd06e607d418a8313014a199a1a0c0fb068215dc91a843d13e2136c30b8059140d185e6b68c771026181659d841a872710841c986930c2e016430284db13e229146f988ff2289185e07d8a451f6635e421c8fbc872703ec1c9805918d2181426d89f1218e23fc6dd46058932125430284b90c2d09460ce885500020942349c4bf083e106c4998729162913361898159020d0e4e7be8f75087235b20f7c5d701ee07bc1c984cd1e7e212c79244cd899a24ec07d803300260d1490781f111963a2a266d0d1216a13c42a84393872613342bb9235087a10742aa85530b723c8400989e0899b3bdc4258eee87270e4c26685770ffa48d421e840900260d142f18c7c8a8324ec8594393872615042bb842b148a1afa2a0cef724ce3bba1c9c5410999066e1c9819a8a8315dc3fe80a3148a44ba266c5770ffa31ea217c5770ffa48d46d78449215907be2eb80f703de10bc77d821714ea2f94707442f81f60d0454c89b31f810d064d98f7c85bb13c447f41ef8bae03dc2bb81ef01f6085c42a8c6900023ab44f08eba842f004c5788937042d07be2eb80f7085e133425f88550002106c20f8b1506121b2c0f881ef06820b72266c42f246a10f40098345043e20bc2a0841a885f10bc07d8744885f10bc25f8643099a1a4a3a2cb5d0026243c9278bf71af51a0e2bb893b0c97028c6ee45d794423112127c24f0872134e6b1884b1ab5093e6338f1c84370e2402b8013068a07c44dc81f281db35646e986ed1b95011e02380ec81ef03dc10d824f09231e1c776424f9e1e093c1638a5f0d050ec602d83b0849f3c5478c824f1dda004c1a285e31c022bc49078f0d0e8a3ac2127cf151e323c3c5108f0d0b7227b41b98013068a0c4c18a87e4843703dc10d824f1e02005c1678eeb068a03ec1cdcae11d5e098c61e424f8c3a093c3b282819de20a0470280d10fbe0a8415fc5b11d69093e30e876501a20d1415f8801049e040411d424f868a005c498831306e60344150847b048e0e6c777421b81ee0634780821b17323baa10dc0fb13763aba0c6c5f5057208da07bc21b031a03dc86b849100260d14167909f15c2093c12d826322160d642678e748923004c8889109068a0b3c0f8909f03ea178c8879259145239d421e8409221503de0c6821b01ee004c1a282cf03e607c45ca908c81ef03dc009834505a2087c16791b9016a22dc0f881f5033a094444381c884a312fc63040f784a2004c1a282d103e607c415081f501ee2e34854909d2142429c09a844d953a496207bc013068a07c40fa81f315e203dc4438ae11caa25ec85140f780262bc425f8899166e) (ReplayFast.packedGroup 6 0x194440a8ae122823a5412d89e30502126c34486c30d46259c21d88b909b215f4447803d12d9023601080730036449c00b80a122860d14275829d011a42fc11b881515c2276c0238e9504b60214019408d843630c4019401b80e6008405080a50036004c1a2808d221a0b3c0f9909f15c2098c1638e74811b202c3b081e1213d006e00d80170142008403980a5059e0d1406882d102a203dc19d8651102a2b8412d89e30936028c10f91fb05a602d49428e8f030a0232051c0730142005c1a280d10676278c24d8ae104b62054328840b06c2028c344863d0d861a8c45c4361930e3a3a19dc345100207d485e833b0c0a42da19dcbfb24b239642288bb481ef03441508021006616fc2d8834502a20b4400b80d1045e0d8405a880100e6028428890b911120ca490683131cb20e8c140401b802e02840108073014a006c07b881510163a4406882c785420b0e90781ed8b6200ca07bc0f72175006e00b80a1004201cc052851103da006c00b834501a20a74161822f06c21cc20f6d13d01ef03442758528814b43f400b834501a2200415081f5224a029416790ab15c2096c13182651d024484140911f1716303a052d1231246228c26d878f039615b436d87708147005c050881500e600842058e93014647ec3938a3b09a9028e00b8e8d16621be4424849b11321abc35191d90cad01ce0518073014202944cd85b908463d02052c0a300e602840108013068a3c946228eef0bc603ec7018033079618f46ad40a380e6028c07b849081471e1c01080730142005c05180fb0066086c9078c291bf9028e78680d11e4a0a84791855b0146034416388831ddd028e4518f2080e7028c49d878700e6008462290b48147028401080730146029400980fb185200cc9078e7e814b005c40a80fb006616e4052896f0f122842052d20f1d4d028e03980210146441c00b834515c2098c61d8e8a814701cc01081ed059e42d2039c0a5163e1e1c03980a501ee028401080fb006615044b784430c0a42b2039c0a50aee03dc01080a1014648d44e48445225601cc32542d38e4e28ec1ac40a58f0e0292140c39908ca14d2052c0a1004203dc052909d002616e49068c3b1ca9029601080f7014a0a0407d8033002e0284169834501a220040fa8605241e16e43668485241a126c72e8e5b11321be4357865885a7005c9078bfb1cc10a06050802101ee029461c90b30ab6005c302920f215a24944b78daf087a04fc8c440a58f0e02920f6c0a50042028407b90a9002e42d407d80330b72483c24284a51cc5029605288c5004207b407bc0211889029601080a505a613fc07b40a5804202940f6c23701ef427437690a4814b028401080a501ee03b419d90ff08a2082c92c910481ef00842a340a58042028405280ed067644044a090fe814b008400b834510020a7411d893111d230e2010c0a503da008400984ec804300840f680f7014a0284140843118b2002431b876b1d1a3a4c2219259068a2d52218c0090c6e08f459e8ac88503028405280f703da008411e828108e61c9c239823d0816004c10f882f121e10c2239c0130ed647dc6f28e8f009e2e72140c0f708f6004c1a2815103e207cc11d878306c224c44e6822f062620a40ac8595165500860f680f7014a11ec009834515c207cc12d826304ca39d48859297098a00820f6c0a501ee0a040f690be8503028405280f70502102c0f68013068a07c40fa90bd062242dc10f882f121e3964218897b217110c6442801308f6294c26c847309763182188c44324b107b602d82c70ee6096c188843103d90c46163831107890a0623d82cf213d03de052847705023c3c05080f71de2102c009876b1c0a013c31b8c648503029423b80f7050111de3c38477014a130c07b90ba898713c407b876488ef029423b9111014a130c00b84ed868a2b8448787668987321c85f4477814a11dc261910d002e0d14570890f0cbd130e0528477173213b223bc0a508ee443464390ba88ef03dc052909f08ee034439e81f5054220b417c890f03921a6414a8b3d0d5e306a1cdcde7110a44da052c0a1014a0e6c26187870ae625bc5b48443068a0b3c77988851aa915ce1678ef889871e1c1cd80a50142130c4b78b6908860b3c07d857300b235b44628f748ae7299c6b686051b65130e07d82cf1ef60d1c16780fb1ef636e4302890f218a29bc730439b8f0e0e6a1dcc31516e50e6e052847b01420b3c853855b01f63dbc3028347214224946d640a58f0e02920cdc2b309e2028c34d8573013a027c4f28a8f0772066a052c0a501420e6c07d84c31df63ab491a805914ce11146aa44c397c6016c205834f14ce49121cdc0a501420e6c07d84c31ef2016453385799b6e2da486744c381f6016c5338be31af62da47df439b8142029427880fb0736130c02c80a30aee109c53384451b75130e5ae8f7c87372f8c02d80a30aee299c5ce8d7e86af0c5447442dd81f63de2052c0a505ba004c1a2835715c2098c4878e7e86af42a410d8a1285bb1e1c05282dd214a086c8b942dd814203ec1a2801303e60a8407b90a71ede248c2ad805905b7136c1ab841481ef086c1a2801303e607c4117836100b62b9443940a5814a03dc11e801701f603441a28237105a2b8410f846515e210d413182650266389c2618ea081ef03ec00b8c87249e3df2052cb990142)))) (q (q (ReplayFast.packedGroup 6 0x2e42148b69087a362425386310f96307a010c105173601ca009c1051fde4024273848322f2129405780131c65007e0048105003e02347e28fcd1faa3f5c49d80211f9606740508e291fa209ac1e6408d803e00240828421011a11f405c819d014203fc0c2902b1fd2203471e4185820a02842bb9235087a27c426d80fb083a15542a985a9093205b602c8a3d111a2db20a8c4b9097a051e3278895019d03fe80b8fdf12a22db2046c01f01fe0454051808d0aee2c7c62b8fdd201a0ab43908247185e48d45b680fb06e60dd41bb8331066610f4216826b04be00cc18987e70836107454a817f06aa234448b40ff81fe045680e81039276404a07fc105003e002404680210e4e1b0449d8fdd01ef0ab41218a052339028e05190108043108458f80b8803f04142108009003e3f3449d8fcb0172016c0ce80a101f6000c3148f42803f04140048421003e11f402d80b9033a0284010901d01f63d5c3148002804304140048421003e11f405c80a1033a016c0018a63093603dc31480ff01f627c47a884db004103fe07d8f5481ef406c80b894d100a096c2d48ad914ee0a8426d8adb145d034626d898f0fc61e2a040c3310625007e8fc90092026034407d9235006610f45b580570712297c8c4841b0e6a17c412b82a11b1202040cc801f03c5034608280fb0c1600ca057c93b2029028e49d901a814312fc47a404787f60f0428488370e9500f65ce8d94804329dc2d4880480271b0452b82871416051a004c03d0012006c0238ffd0042034416782a11fbe004c2d88f4c8027004c23d90091fde483c438404780360414004801305a20b3c1a28fdf02a207cc150824706e60c4c49883290169002600d80090fb2006c00480211d8a2f3476a8bc90d1e3b4c2ad80470aee10ac2ae841508fe2842023c01b00123b1401080130d1e2e9476485b9241a483c6fc400980360024050801b004200240238ff9015e404c02c82a3014502be27391790147181481240478142401c7fc847b2026005c2dc920d241e38f2004c0090042006c0238c390c0a01ce58f92351fda110c80540478042006c02380731fd6004c168834501a207c415080a3068a004c14e81f1085e3f64302833e81470e9c10e407380e610bc0518d83102e24943028fe081471814009834503e60a840f8829d0eb901ce168834511020e9c54640479872002601e8021003600240238347003615dc8ea80fb13920d144428f4e808f15dc023805900e627245ce86051b1901ce6c284390c0a3fc2023d1d501f60f2c6b44009804211ec01e801b1fd6011c004834503e222140fa8fff200a496437c843d11ae2ce2023c01b007a008423d8feb1b0e40142ad80fb124a3d243028ffe807b008400d80471d963b54039803d1d8e03ec01980a3015e3542051c01b087218147664047803600f40238ffd00e602368fc900880e7006c023803d00420ec47ef8013068a2bc40f98e330542091c1bd85df1e9a405c5dd8250808f00f401080470c0a02bc009834502a207c411d836506d613343c1404798720084023801b00260d141688151043e000c0f980b505420ca4189837301f6091c51e4047807a02bc0108013068a05440f881f304760dac117403d8042187408a4021803604140108ec71d96005c01e8ec500e63b24023920f17f637e2039c01b020a3b1c051804780361f6201ec01b004204140c68ec68043006c0828021007a011c7fe90031fd601cc7a483471ff6086c6298fda80e7006c0468009003648b45328fda808f00f403980471456015c11b4073807a00241a2893901a100f600d8105007a3ff480180fb00e63d2201ec0210036005c01e80f701fe40647f79009241e1a3207fc0f7007a005c010801b01fe3fd480785b9241e483471c40ff803600f407b8017241e086c1a280d1101e0a74150882d24ee087c14a843511ba26d4099831301fe15f40b685a9029a1e543458761085a090c7ee40f7807a028e02c91b6807b006c01e80a320324024052cae70ec1028e61c803d802e008400d8345190e243c0688237100249dc1178461146a28e446e8313020600f480c8f4d203a38cc7ef8d8b019a1cf41bd8868807b028401e8232814303ec7ab403d81f63d1c6b48e111eaa033439e855b10f900860108101015d008601e801b020a00847fe900300e726cc3768ffa804317d4010403d803600f40828072807b00f411e85f5046d00f600d8105007a00240808ffd1e92400c7ed922d011b16ec7fd403d8036041401e8073a39a3ff201ec03d0066006c39f85f5057100f600b8369072500861a282b90f9d006e010807300363c6c0098345007a0234795893f03e207cc5ca8ef0811b3cbc1a2801309ca1d1201ec01b00e63c3c039802100363c6c00980a117323bc440a8a7e803701cc01080a10036023401e912709ce004c1a282cf217e244c57091792282096c89d835909362ca2046c01b00e60084050803d011a139c009834503e60a8451687fc811b102c67f8cfd00260d1416781f103e642ac0fa82a1224a28a4123912106f600cc2af83ad0a6d00f600d80730042028401e84e7011a004c1a280a312ba45e41cd40a38a0a1d92046c01b01420084039803d09ce086c4ed8032807b448c1a284f112ba45e45698dd6803701cc00d911100e6006c01080a1011a449c00b840b068a03441678801217e) (q (ReplayFast.packedGroup 6 0x11e023801300c216e40688feb22c630a407d90011c5e3d24377809c81a3011c030851b09d6136c09a85b901a2040c0f0847d01f600cc903856d0aa62d1c25284ab0c163fca081c0bf01a3011c03085b901a2066428d84eb03c2136c081813483c33fd46148e3883333f649068e2a8207126c00482ad16da091c61781e304b60dcc19881f5020610140cc800b06261b144f34199984a12942c6410398923052068c47d0309018602380d100c2040c28d813509d6126c7f2877f1b222ccc8fa90208207011c0818060830b03ec0f0416d899615a420f41038a3604d424d84db002a481c8a8857d0c9e107a068c04700c211f4057408d8a3604d426d849b083e106c2b4845908b5018602380130b7201847ed808d0ec2400a046d005011a40041568c4d18a2401c0688c6f0812133c7ff843d083e1be492c855516da091c61786e305d60c6a068d007189a314471782ad0b72146c09a81e316da30bc27484df09520bac1338c130cfa15bc2a9408d8b7212144fe917716da126c1bd8e2f04b61fec7a440618026011c03086ed2005018600980470b72401423e808d009a018480089fd06e6034455482a10e5a079c1928080811b16e471791770ed24002023c01300120234023809d020640447ee8fed055a156c5b6824703c6096c1b981f5185e007c8098331062625bc20a8315087a126c45189850ff6403c8058a310309040e009809d02da48ec23d8fe7205a0ad48bf8b6d048e040c198825b06e60c4c0cc903082db004c0b6923b013907c612d8b6c82db004c04e847b02da07c42ad81f301f611ec02c8a3d1ea60ab44518f5683e7156c2098415087a126c10d849683e300247fa8fd913561f84504917f04b60dcc19883131ff20666337873d184505b623d81f101f605b42ad8a2b03323f8c81382ad03e506662ad87530e4213d40cc92571c562e4c69b83e3141245fc0ff831a83e300247168ff31fb226ac2ef409da00a3f6c7f582ad0ab6091c1b99007185e0cc418983151672495c37587130aa5011e0468013008e3fec8088fed0ab602740268a2b1b1203ec019838914ae403420989250e4210f480592570dbe0c5437b88e90cce07a452f409d9fda156c718841301f610f4019801500ae297c5158437054226246c44047811a004c02d8047041e48a48028feb20021c8407d92571e920c5452f8a5511d1011e04680130012027402340ff802a263c52f851704f60b7c348813b136902760f880ff08f6016c8168e3b056a28ac6c980cd013a005403940ff80b603ec51580ff043a3d1c00a84650d22145a07fc47b01fe08764b7855b087a105424d82e7043716a4508856d0e8d07c623d81f1204e40a47f982b50ab607ce451902a83e3016c0f88e3b1fee12cc07d8a2b1eaa364c45f898e83e311ec00483eb0e4203ec0cc917f066207c427a925706ae38420f8cc271e8d066671c84f51fe903fe7f88ff514063612039c4db0a2d011e02d90051fd602e4717855b115a40040239003200e0ad416d8922808f38bc02d804700e60a8426d809d019a2ea2046c013011a03fc7fd8fdd03320ab4123837b03c3261c01941999fba0ab471881850cd6066480782ad18aa315c5b6824703c645fc175826706ee0d2c08089f320262bb46c487ef12461a641008526833304046038d891712402a0c2cfdd085a2db207fc08d01fe48ec0c2818d88f6100c25f8b1523ea1b3c32183f70ac5061607d816d2451040e8168fe71c762d343f040ff811a002405c819d00263f6c15680ff2006040c63485b11e91040e7ed88870fc103fe7ed80a1110e2db2046c013011a02bc7fd40d194be096457389a4815f03ec6168032811b023400a922c811b016c0098009033a03ec7a48a5f131e246c00189cb0c520faa030c04d099e295c143841f01161a2c2f983a50e6d00f600386b6803f03ec03040138012007c009808d01a202bc07f8fd71ff240c48158fe9007a156c45682ad0b622a5a07fc0090aee27c426d80ff022a040c7ea4115942216a453591e282073f9c8148103055a03ec2ef8a9681ff00244f884db020a3f1c7f98fd9055a2db45a291d5048e096c1b98b091502215c0428531006d02be210847d01721934082868f1f9a3fbc62d901b203a405c7ef80ff0e4230bc5b6804f015e0ccc19a825f04d2136c27091ab092a126c33a40d1811a0024210801308fa02e4082801f0e4e03447eb8ff91fd20ab4123802100b21cea068c1050d822e6c051cfcd01ee3f7a046c0090842004c23e80b9003e016c04680a301a200f67fc90312056156c456803d161238f2068c05b0aee0344081842b09b629dc2d48a10820748d422291891b2503467fb8ff301f63d1c06889f081473fbc80d9017014638cc05784db14ee1e2c2d4849b100902be4ae8b968147405c7f7805b10ce311a046c05b020a01cc26d808d1ff22574589408d93e20aec7f7407394ee307c308885a8043078c303834e8027007c0048013022a028c01080730aee2c7c91a89f11f963fb462b8c551fba4034220843f09de2db45088c2f04be09a48f185d51825008601081051f9a3fbc8048fdf09ce2f2c8bc80ae8027007c0048013011a3fe480989132055023603980a30aee2c7c7f6900d0ab603ec50888ad00c216a41c08e3080e73fbc8048913202d004e00f80130206007c00481050842028c2bb893b1fda) (ReplayFast.packedGroup 6 0x8bc4e99017200204141ff809102a203ec2e28f50845f00d411780131466489401981e901f625520f4c00d02da1b041b6846908de11ac06789ad0a2a06ac354812d03d20d72117c013189e405a01ac03504be0b4c0ee829d045e172413e84c10c8e0cac176922d03b200c457942ed8c8e0bae19582cf859e0762169c229045f0a7457b829d05a608bc79642db91b205ba169c66b053a08bc19581db2336059407d85cf11b23af4083831305a301642c242cf818e189214ec29d058f191c19581d904fe031c2a7429d853a19ac195919b03b607d412d82b91de23c6c796894d043e224c24d85a915de2d7c7024233865608cc8c481db00ee012c128429d853a19ac195919b03b607d415c832b03b6096c8cd81f50cd649041898373048a13f4776419986560e140cc42bb84562ba215cc89111b2045a10ec1e5043a091214ec66b046f07742d78236853712ac4c8425f80262bdc00988cf04bd0a56912807084d303ec134803284bf097c0098c4f2011097e009825f1fbe406c3908abd112238ca12fc5b900262244912825f00650a06912803284d34894009425f890a12ac4c08e2a806b023c00980350477191c19581d904fe07d406388b50706045e9208312806b045c11d808f006a004a116c04f15561d448c684930ace11e201ac66b03ba0cac11981d9045a0944555803515e1094619585cf160908b619581d903ea494411691f9213e429c2dc821e8477045c047801303ba08ec323832b03b209fc06381010c4908ee0ee866b011e004c08b8237820208ce19581db03b2189417f835f06d60fb41fa829b0626047c1c5422588f642ea08bc08f002608a404785af044a49441168117045e42f208bd2510cd608942d7822d04660cac8cd816503b6173c46c8107062603ec08b924f1ef508ce928808f0b5e0894116822f8cd60cac8cd81db03ea096c0f2894d0662126c189841b11b2211c578422da16a427485590b30aee10a421e832b08361f8c0ed4225844a08a6030854e844b16bc928822523f2427a112d25108fa16bc1128541214d08962dc832b233607d410fc1e513fa08761988b72843707640eb831504b6053a100c1d7044a02120ffc1f103b507ce023895e81eb190407a41ed891a225a0f0c0091185066603083b282970e7400440f3944a067201fc005007d02960829002811b011c7e64061845227aa00dc1c30035011e1168008803f14ac5a9401d8c761402009c0131d96004c769801f1d92018400e8ec5008e016c0098b692312354200ec01300c20414023801f1d92016c769891b1d9e1cd439080032312354404685a909320b9c44d89a709b6142407984270856193c2b2843d0a9604ec00e408d900a126c5314061808e004c00f8ec900b63b4c76380611d8a156c5158d51082a03ec492849b1d523b343c582e70a0613e42e18465019d01860098ba51d8e3b4c24482191d9e3b3439086b50d62126c3d68676803f004c76985b900c23b1400f84231d8d007e009801f00c3004c0468060813b16e43f8851a808f004c04e8ec5008e3b1c76980fb1d5221e476480592312004c7628b9d1aa1027600980471d8e041404e8ec91da6002405c80a1033a3b3c49b83cd1da9028e1fd840111b6052c60d409d8026011c030cec7026a126c20d843d246a3b52023c013008e3b0c0098ec5084200247608bcd17923b4c2ad80611d922e943e38ea91772354449283e31d9a07fc15781e707c607d42ad8413087a453418d8a4916710186009801f9d8a11f42dc920d1bf200244c3801e808f004c76180091d82011c76882af00c23b240c68ecf0f8e177c7548df917721d42030c00900263b040238ed11da616bc76a8ecd0df20bb43b884db0ada481a023c01308f6023476440138012011c7e6801300c240247fe847b20320ad404e8fdf1ffa11ec80c8015203a01ce0398922813b11ec80c8a1722fe0d2c62d8c5f233a2db435d837506ee0bac5b74061808e004c0308fef00123f3404e80a3203213ac05288bd090e015c1c4881f1c65028e7fe847d014600cc05f85231c65028e02b838914be095c15082cb03ce0cc4474874d0055027602380611fde11f40098ffd00123f347ef82ad0206406404e8d8b00160b0c438409d808e00247e68fdf055a11f4051809d03d9028e02380091f9a3f7c1568b89202a38cc20b90170d821c9c05140d1a2c646bc12340618012011c7e680131ffa0184804847b2032406c0c690170e42285c10c901504021ad49298d8a80c3011c030901901a2029623e80a481a3011c0688013185a3ff2030c04700263ff403081011b15018600980471ffa406c068847d00123f3400c806102a62b9c0cc9017180e407480a823504021be43844199817e45dc7194061808e406c0098ffd00123f3402b8a5f07120a8412b8061013a096c4498e3281a3011c0098ffd0202362c02380091f9a3f7c0689019020713ac17640d1808e004c7fe847d00123f347ef82ad00c2105c719809d0d7600ca030d017180e018204ec013008e261c7fe406197124052023c047001201847e58009008e004c7e480fb18123d0a030c047001216e403087611fa5018602380090b72004c7e480611f8e483471480fb130e3d0a030c0130012011c7e485b901f63d0c00a898722a238a428d917709b63f440b6845a805f483c20484cf02fe012c043802f0ff5))) (q (ReplayFast.packedGroup 6 0x353c313894d029e2e8429683191a6619246358386806f00dc042802d025208bc0ee81cf2182331485c90a3219621d419881c70b2e36d20e7c037010a04a411781cf213e42dc0fe897b041a2fcc182420d86b642fa0e7c22f006e021409481cf003208340ee86e8841b428485685b922ee46545f68ef2839f0cfc0e782172139073e2dc820d232a22441a041c788721ae2042c085006e04a411781c7039e44d40fe9291161a3a3c8ac8f28839f08bc0948037010a071c0e7912913a22c3474291591e3d073e1178129006e02140e381dd0dd2444c28d84e723123cc402880fb1f65071e0e3826500322a8c06a81fd22723c9c17a889317e9071e1328aa301aa07f40fb81f9038e0bd44f285c10fc20aac0e742f59e3a17745f48070839f09942ee851b06ea04d426e84ab039e45645f48e1e839f3cd45f791ab0c4d071e88b90ff1e22224c8ac8e76810b00dc094822f010a071c89a8de52216210c89041c7977a28a206ac1e50b820cc41dc81c6810b021406a81cf2252376c89880832265073e28d84e7039e37b46b089d11122351a0e7c8431e6222441aa40d5a2260b1458688911e250216132914701aa3764264808481ab09948a389e50b821f841508373010a37c46f786270e42146c35780d50e2d021643a81cf06622e1201bc129045e00dc04282f508de46fc8d083db0ad2051c1a5c54315590bd61b282f5069642e217ac365189e0bd2183c887228e36b217ac30505ea0c1a1b2cdaf215e26f472b42f585ea47e477a4307a1460bd484e4085810a0c1c8c44085912208bc01b8129060a02148578ef523f2428a182d09f215647e4778408585ea36bc77781fb228e03ec50b81cb04b600cc858831502fe215c0428107060a0dbc4ef42f5841a47e435f420da14e36b42dc81fb093e087a01bc20d237e126c117803717d200cc07d8c211322448201bc20d237e46842b4803707b6051c2a185c7093608bc17a8b3d16da0d9479442f5a37e126c14c82f5026a3c7c6388b6c85eb46fc24d80190c9a099455185c100f61f8433c82f50e26213a106c037045e08346278b3d06d237940318e8e86d30da40fd8a2886d3350c6f488931bad0d560fd83f1228e03ec0f1833110260b8615088cc858b221c8a38dd0841b04a411782e1006e04a4117820d058a0d546ed8b7d1e3d0d5609a849b083610f48fc92351e790b164438b6d1e250836094820d045d00de094822f006e45648df849b06aa0b141b2caa3143a01ea1aac0fb05d318f40194037806e2244170c20d058b448479491f9221500de4488037041a0b147898f1f10963ce2162c2ad03c607ec6e886831be508361328aa3041a451c1578d59058a356a01bc68f041a30e401b8f131e3e185c79e403780960ab45b6919d03c6096c1b981f50ff6021442b8a950be211c43078036841b19341328aa3228e35945ad8627129a053c4f2852d05d20c6418b820c825304a423d85910b5e08bc1708355059e21940f1836112f607244368a1721910d8672f82b51bf90d5691d812885c304a42c885af045e48ec10e82cf8b2201d2094c5af045e04a417082cf217242ac1a5d0bd1cb22cf444942cf859e00b403a886503c607941dd833f218233148578ef51b6a397428d8135019a0aa48a3889f09d2137c45084a9004609bc1a489dc867f21944bd8e5b1cae34ec730889f0b720c5410f42e1825208bc2d782e1167a0cfc22f83470bd61f8489b89d11d210d1e5b68432867f2ef40e442e185c201d419dcbe9187101d609b807485c304a411785af043a0b3e00892051871087610e824112564a44704424196da2c3434a421d84ca2a8c8a38bd2825308bc2d79167043a061485b8ef103fa285c09490ba835706ac515421da2ce16bc1178185043a3ca45869134843b08bc4c38c21006506ae22f800b22a210dc4cb850f0b36193c20c846282530c6c2b48b16823306ac32740a98152268c0b681dd0656076c0ec828b05221cdc08c821d059e18944608c69067a04e43a6810d020e05642b3812912da264c31986d30d0a126c0a9824105c236bc85a90ad087242aa170d1d116523bda120d09d214a256c77641538656054a10ec32b044e462403b863f06861ef20d8c25b02cf18943d0874c82a707640fa81db04b6087208cc1db22b6489403b82ce81530c2405483e100c2268c0b6832b233606b40ed81b102a60a4431f8af3068604ec18980cf0792059c2fc83c10232003406282410259046602e82e1000604643104309898e1c420d6c061065606640ed8313068618fa054c061097e274c40880a10572107c3598ab5108e210431f8309035a02a40ec422d961208b215cc1510836107c234864e846708cc57b8233065607640ed819d11b20c4c1988a0f03b108ce0ee82b904650b4e07d8f7685730b4c19581d903ea0ae40ed42d3846e0b4c85190b9215e24ec77a42d3865607fc19581d903ea3ca407d8eb90332045a11bc23713460b4a175c0fb1ee90b4e0ee85af01ce0b4c91282ea85a707742d780e724520054169431b802a454462e890113050b4e19581d90c4a0dac19e874d024a1344095425f8026233c117422382da0fec1e085150f2e088c245422f80260774117825f08fa164405c425f802600d49128ae700264894019825f04d240247ef837b1322126c2ee829d949e1c6a12fc0fb202d08be00980351466) (q (ReplayFast.packedGroup 6 0x462094c035005e028c042822f0252313c0fe819b026a126c0e481e984b6033a0cdd0b1142e3bba094d0ad218616e43b080fb03363bca051c035010a00bc117816d014642dc85590bd217e07f492c843d0836126c18d8991060a48947b940a3806a0214017822f014607a40fe81c904b604a406741e981f6066e9128f74814700d41178085005e05b40ee80a303fa072412d831b019e126c09a90b3216a427492c8217087a462456a8596819f2ec420d40a3a15a431c7798b1f06364282017c085006a05b40178037897e204420f8ab5006e190c3d283f70e6d00de25f816d1266107c55a8b37019e2104408818d08f22d9c27d402f810a08bc01780a3006e09dc0f4820d00322fa404789d10f3a1f1c7484037806e07bc0fe89d10faa066c75189f71d4907be0ee81ef0c924a441c3882b06f62fa47da41ef9d063a644d4884b026a35149298e76806f00dc4e88b0d0faa382a01bc0371e66192470340a3805e021401a822f03ba028c0f481ef084208344e888751d020cc442185971a8508367468263252217745de8be91f5107be0b681ef13a20c6c73a41ef81aa44220f4c34704c623e45868e8c814700d40178085045e313c051419b883604a624d813501f60a5206ac16d0635028e0b680a306360354094849b083610f491a8e0f13a23cda094c12913a204d47014129826a3c72051cb0d006f2db401b826323f23a0a01bcb0d055a2db40f1826303f639dc03a8d44805f021401a822f0252028c017803703363cac3e38eb483372c348ce837b1f51028e4bf8567099e10240518545156900de01b8034829f03ec6a74129806a25fc2b38409087a133c042822f156a1b0c051802f0252053c0cd8f27038f3cb45e08f2e83372c348fc911e829f07bc91a8b0d23f244b2094c085006a08bc204897f0ace133c55a86c3014600bc357840b006e04a400c845f178a2c347874129887a2ef432d80330d763c9a051d16722b211e2042c035010a12fc4e9898d18d220440c680a1237e10f4051878d025242ec72c8ef1107236c2094c2dd0a3207ba051c035010a12fc408843d237e02840c689d318d2263411780a3038e04a40e081ee825308b491a81fb1be9028e8df840b025229643e38d70810b00d404280a3029e066c85590bb09ca2a7a0cdc035010a028c0a7819b216203ec01992250a323bba0cdc84b23f203ec1408ef6829f10840f483050d962e6c8fc90b48147021411780a3029e427c85d8a330bde3bc45df8db0829f053c0cd85af2139066e62785b9026a1d8424d91f51dd9053e2d790a4814700d4042814f03ba301c0f4909f213a29b4051414f845e00d420488df18de10f422e814f033642ac2b090ba8337102421e8c6f0336109c07d84e509e200cc9128eee833742c444891f91ded053e6d690a5177e22447764085810a00d4117814f041a066c1388277237e2fa424d803304822644891427784ee19241578b711a8509de6f380631d2109c60e391bf093608cc120c64923a23a02119d12323f23caa0cdc19b08de0cec49e822c83371934627822d03f608cc32482af229a34cc2d8819a846737748fc8d62845b0f8c94882931c15021601a822f029e08340428409087a109c4488409087a237c017803317c207ec45083e31e5508360ee8c6f03d20db421e882301471b04051414f845e00d40a7820d08de237c2f7836d1cea1924886420d806a08bc106822d1b9a018c73a422d9466301c0e3c22d03f6071a116c3e31e562d2c748420d881231bc22e910d135237320a7c035061202140a7846f231204dc556833b2505053e01a822f010a16bc0a7820d1a7e19246e9420d83f6073e1f192911cf5053e0f481291a7e2d2c6ac412983f64a440f182ad1c0102164488037805e30e201ac037038600d41194037829e02140e790c10252428c85c8037041a36d45dd82d2841b10e486641cf825202140a790a3006e08bc0e78e5d198a00b45d68af71b6a3bd40fd8b7107e2451c06682a903960eec1ca802700460d242238946829f053c042822f045a083485b8b3d13850836116822f025200dc042814f04820834138897b03fa2eec1754271977631da116c0370252053c1164241a14207f44bd822d1ca9053e042822f006e053c12090bd039e396459e89bd129a19846d84241839e2eb4106caf7005a083413989bd1b72253424d8dbb043b287c20d420d9a7639846fe8b9f03f62dc41f891470e42072c1dd82a9066209c418a83491cc60fa4189821f246a27c41b985ab088e182438c41cf809e1304001918d155611a4327889b0c1e12520a7c085045e00dc094909f214e1c840a78307110e0e7c8df414f9742217206acf1113a23802042c085006e08bc06a814f01762c241208e0913a23cc20a7c22f025200dc042822d15ee087206ac14f0176099455180d503fa17745dd8eb6829f2a8c06a8af71255021601b8129045e02140a781cf1bca02ec13b8f29167a2db20e7d14713522cf4079913c829f073c23791bf0936053a0e7c2651546451c6f48d5d0bba25346ba849b174202440e3cd430c92379a042cbad010a071c0e78af71ac22db40ce82631a8d073e0fd929105260f8c0e78bdd01e60d520e7c19d1c11071e6e882c501e626a488c4085975a02120a7c2650cf2035435781f50cc9021606a81f703f22bdc13285dd228e2a8c3268b5b1aca) (ReplayFast.packedGroup 6 0x5667788a170109054e02e80f30656033c02e8af702b207fc78781531ab90566067909f1b62054e222832b233607d458140cf80ba033c2c8847b06560054927815301f63ab47bc824b142d033e0a980ce822f0cac0ec862507da0fd41b5835f0e9a0e2c4948107021a05641f240cf80ba2bdc02e80cf01e70cac03b81da819f0cac067868f01e6429c6d6855b124a03ec8508bb3233606640fa811681e705ec07d81a700b22e740798dba83d3136c08a41a796d235b20bdcdb90796434a067c17b1dda033c852417b8af2033c6aa8b691df1033e1778a16810b089484f4077a312016403b4061888a36ca02ec153019e017419581db1242096c03090ab217a300c85c406180ba0cac49080610b72021486590d31646266c7bd8987214d02168b1842301f6428c4c38f7680c300bc02e832b124242cc85a90af0ab61c8436f80fb0df201c48568a9b033201845e78084819f054c067802f212216e484c805d02f627f447e909482f70dcc19581d903b60c4c144828f06be1472067c05d005e423c47e802f21d2077487292511dfe0cac0ec81db04b625342ee849b00e2047c030828912f222ca030c7f5023e05fc02480610c8a069c09d856b0bce05aa02ec15300ba0cac0ed825b019e396452d90aa819f033c02e816398523984731855b1336104c72a843d024f005458e40cf80ba395c859855b115a42bc859855b005e033c6d78925215a06b429940cf8656033c128405d82a600bc0ee908f2122394c09381e9211a05ec1958015019e000c02e81ad0c4a18ac3a6813902c604920f4c02f212224ec77580fb244a3db20cdc4db080905ee1ee85da82a31af4028800d034220640c185c70c1a1f0c4454127a11e42446159094823b423c2729096823328c42d1819281e715dc4ca811481db438423d90f081af1ff445888d4819f089c003813703b62484083810d052218fc57985f30ad616540d1812681673cbc8938913228102be882910109ea39ca051c06105aa0b0431f832e810b0184322820080ff159c4c14037855e289a01acafb03ad00be01b802f006a09f40ee86470656076413f8af303ea0bb40189175022d00de0178229006b00bc4678037006a00bc02d891b04be0674531849b010a1d6c6f48de500fe350a042c02f064200d201bc035005e016c8c48037005e00d402d891b04be2bdc02d81dd07d60674531849b184e03ec3ad8d7d1af201fc69a4037805e00d402d9189006a00bc12f8037010a028c07d805b0eb235da051d22d00b6246c3a88628810b016c3ad4037a45a0fe402d891b01e6298c314849b097a05442848a770b52184435682a1006e155445281390b0a1cb41948ad0806f00dc5b880850aee154a042c0fb1afd00de5b8847b1baa20146e84035810a097c01788cf014600d48918f1b056a285c5b881fd1bae00dc88f4035814600bc042825f023a00d2054c5550ada465c05987c2806b233c01a8ddd1ab6285c0fe8dd90b5e14646e540a3810a02a401788cf04be0774051803701ad028e05181fd015e379c50b8d5c815f07f45c491470542096c52f825300660dcc2df899113b61c7438d849b0d2e19cc067913c8147028c6f18d5d0b5e47e46e640a383f6028c7938a17226d028e0fd85af015e08cc0f184e50542276c05140afa21a285c78740a98152193401788cf03ba02bc06bc8e7231204dc003807500ae165c19e8bc307ee0c3457940af8152097c326802f119e021401a80af01da24ec1278d66815302a401788cf010a097c08c807501ae146a08cc5b9006a37bc3b08d5e815300bc12f8085119e00dc05491f9006a134a054c0370b5e233c2dc803516923562042c1190152021488f825f005e07740bd90fd03361ba46eb419ba24a020c893417b919e3c6c88f81fd224a077400a80bf224e04048a88e810df208d46eb8623019a2114383859f1305051e02b8532823b03ec56680708153051c08e80a9023200bc12f8a69033607f443a87d306620a840bd419ba3f23c9a0a3c25f02320474054802f177a078c1508a5f028e1d64029838f23f235720a3cde31f521d6c63180531e4d02a6054811904be04740178101221207f40a38f911322126c4738e75053607240f4910a8153097c08c811d177a00bc0cd9109221e37340548f91222211344c8419b81aa00bc12f8119017e2ef40e583150336051c01989db09b6005490388bb22a215f43a587f2833744d46f189bd1d1901160228ad50135051e37f8a5e823b00bc08e80fb0066015c52f85e505420b2c1da81e7064a186208ec119005e03ec09a851b0936136c019841b00ae297c1c482bd0be21b543524119805e00dc12f8085023200bc6eb81fb023a44840b68309028e1e7c094c3fb0c360f0208ec9bd1d0201343ad4119805e00dc4678119010a097c08e860b0066300447a411da3f23ca46ae89bd0eb601347024119810a00bc12f85af006e443c6e681fb16e20a840e58a5f062a00cc075821f13b629848854085810a00ba054c0570712095c12d91468147297c019408581f600cc02b921914be0e2416582bd04ae1d3401580b5007b23a408e87e8806f233c23791bf069600f201acc430eb500be01a802f046e02a2017c03502da021401b8085006a00bc11780a3025242dc85e90bb03fa285c77890bf0df21cf492c8771150e10f42b6833108361074006812d098e))))) (q (q (q (ReplayFast.packedGroup 6 0x224405940c183f61092059c08f016e017406e80fb006601448ab80c10165037604780ef016f098c94889f5094a01b4037920d070e451c0e681f709ba03740a485d9072e02dc0bc40ef80ba1bc4748822f006601440608ade81a31b6422181fd13a2460432e86db1d2502ce43c8d4a8137026c05986cd127621e479d40b381662ae4794913f0ffa007c46a8b29185e1bac20686e28137224404d86cd185221e474f409b80ba25640e6831514b62ae474740499aba378c5e58de6807f00fc02e801d03ba012405c805d2012041400980fb006606840d380d90f863622024c01d007e0174068809b0092266c43c9030809301740098049203a455c02e81051b1611144ae835b0822136c5ea901481a3004c61487c5241a11145738be91b15026e71d88791c6500fe02e801d007e4024806805d0026404427a88911c6100fe02e803f202e21e4814403f80ba1b343d38d8b1596136c251916300262b9c12f894501a1007e1568b6d038a078a00ec05d003a004c00f802f013603bc86b82ad01f63dfc02c9189007d03be00e801f005e026c02e8013161a03bc08c80f702a61464913812c82a72db428c825b04c62ac473740f780ba004c0778b0d023208f4360872701ed04b6879879b21e10466156805d03ba43b407d8f8500b246242c681e281df2a8c15690ef01f63e1c02c8b712312371204dc05d002608f40ee8efd1e02026c78280ef1e063c2c08c89ab1e0e248c26d92970c9237fa08ccf0b0aee03ec757899502ed03be04d8f0500ba004c4e88dff252e136c2138b0912ad026e02e801304ca451c2ee8d5717763aba044c2ad16da078c13181fb0a32352200fc01d005e0174009801f21aa3bfc1568b0d1546438c87281e3048e14640fa837321ce1d3408c401f80ba004c00f808921ae022458690d90b722a8c86d8487026a136c5ea815281132c345518089127643ba044c93b21da43cc5e5877521e1007e02e80131dfa2f7c5ed8f010b7203ec75780891e0a3c2c2bb884b0a3648d409a8f0709b6138c21e8a51003e2744781408980ba004c1158a291bfe18f4419401d805e007404d403f96e236f200ecaf7003a08f40ee800d007e437415787c7048e3dfc1b9805103421af440c83f30bda0f7c29085c705f6183409682d8807f007486b90d5007e16e4243813509b6126c04490db080a43643e982a10a422cfa044c2650b8202248a383731efe093c6de403f803a435c86a8e6513a200fc86c40d98d8203ba01fc5b9026a121c24d819b0495007657b803f22b2007406c8dbf01f6030403840ef8b3226b42bf40c183f60fc412981e2807f036400e80fb00e200fc06090e7055e079c072c1a10755030600280fb00e2014411e813702a220c41bf8385067a02d4072827c807f007473380631b7d007606c823d03ba003400e815f01de0124070851b09b645c4060813707aa0b6417c803e82fb2664948415fa2b201740af851b01f6136c0d485210542146c27185770b7204d491a817d0aa506a602e803282fb2d140918ba7174605f20afce7113a243dc28d81350456136c24d840521f1007606c801d112203be11e81dd0a36212c07d84db1f120f7c2908b4102a1007606c8891003903a670b8e6d03de39aa00ec05d001a146c07d84db006601440d08521035207ac1eb801c81b3438406c90f301d2286c87840e9a2b237040748b71047e451a074cdc103f628a4877884321da21bc5b840d99cd2098c91285dd1f05026e448805d005e3fbc11e80d903ba026c23e850d012202e424d8ff701f63d1c0bb80ef1fe5026e02e8fed1fde146c26d80e9013603ec0a88f46813703ec7a381a107be14841bf809b067a057a074cfef1fda146c26d800d01f63d1c02881a1035205441c283df03d625240748641016a15fc09c87f684fb0e2c05a82c1164909de02e8c3884e3003405e425fa036405c4ac894c84a70cc417040ef9686253206cc0ef1fd502262df837b01b2264201dc04f09822aac01d808884a30a8447b8036834f069c4b88afe81930684064424f81c21af44b583de849712ac625424183b6076431283f524b908ee1c487da846f37a44a68de482df0e2402b816e846b12fc321841f15661aca07ac3e701e102f607a83ff01222c842f480bd0a1508ce6f387c71ae908be1bd8806845b076c46c81d882b312149068158845712ac4268484825b0d0c09642298e421b92113c25b0d65010e0038042844b08ac48889c480870f8411589c508de1e442298042843f35c49128d5881eb143404883ff01ea07aa10bc4bf12660284408877d083d083628683ff1482216c30883d6840311ec2c88d6283ff119431a8691169d07be0d48c1e82f701640bd849482ef01640bb8498834f0f4c4ae41998a1a02440bdc4bb03d505de2e28c1e80c3110c0304159894639e20a9c4e709d6437208bcd5d173a3c3a02ec23b00b9031e19680c703b1032602980c902ee14f431140cf82722bca02ec05d019e045c2c8847b005e07744d58a192335045e067832b00ba00bc08b909103fe2bdc780411780ba03cc067832b00ba00bc57b8117211a07fc77e411780ba033c01781dd022e056457b832b03fe00bc8cd81f5065603ec0f281531d5d0566017909b1b5610e4849919b03ea00bc19580fb03ca3db40a9c33103320c4a067c05d02a6164423d8421019e0bbc0ac803703c5) (q (ReplayFast.packedGroup 6 0x23e474081031d21007e00f80ef001601743478079055a2c345b681e304b6098c4ac81f5013501e670288151e35007e02e830b228e007c47c4049803a00448aa801d004200fc024807901760124044c05d067501e600e8021007e012405d8021007e0074024801100f227443248815223e28048914079803a008401f804900223a04044825b00f2278a044c7e103923a440fe8a011d1901e67408ab91d1e012402e849b0d161c7c5f48079006501262c8804900c703ec02e83dd00650126008808f00c6350c02486490401018e0fd89a907e20c2c94881e31d220cc418a82a11362144c4c986ad0ff20c4a024cd43102a375a01fc021003a00fc02480630016483c578827680c700bc44880fb00c607ec4c38d6e80c708f40ee81e3039226ac156823f08f6027477f4049807e008400e8063009200bc04482630c9227445b68f071e0611ec5428efe811301240178dff161a26bc7354063803a008401f804901f616445f481a8809300bc024808904c6018c5b68d56811334f45be8dfe809300bc02481fb01124a444d48e6e811300bc02481fb252217ac21e8513005e01240fd801101f628a456b80e8809334f4131824506f648946b7403f803a008401f804900160224907802f21e21f1c7c14089807e00bc87886491cd1012600e8021007e00bc87889a91b8100fe024803f22ce017423d800b241e00cc01786bb1e01012601f81dd009202240488dc123d62dc2048c09103f628a40f182ad1e5231bc79340918b5e378a044c049005e2c347804049a2ce00fe01f802f1cd22d2c780403f8bd600fc500845f1cd22744876403f805e39a40318dc080430074010805d0b22004a010c02100ba09a2010c01d00ba40240178fef002622447198011102900760248021003a00fc05280fb012202cc00f830b161202246b840b396122e0c0448eb0812303ec05981cf03f602445b682631c322eec69f4091812219247cb8f151ba601648ab40b3847a017405982ad16da2c340f1825b04c6221c5c08e76816708f402e80b3003207ec8a39291110e38040cc8e1881671a3c048826313a24a441c381cd03ea0dcc18a8313015e02cc1ae8f1301763742059cf110176373a057c4b3079e22a2052c021009202946758ce92222224405b8f0e814b39d4131838716da451c4fd8f0f17d23732048ce01017634fa01fc01d004200fc024407986f631d201fc079007e441487e80fb0ab601c420a804b02fe126c045825b16da451c78689791b9500fe03c803f221e03ec09a8f9909361fec12d8b6d228e3c5c4bc8dd4807f01e402e803f01f6156c20a849b0066029431e8090814b105424d8725228d02463fd81f1043d00fe55c910b222202446e691591e1e0ab45b68b0d1016078c12d803f2211024655c910b13521ce45b89147221a077c884407980f2098c4e892910c9202441c381cd03ea43f405790ff22060dcc18a835d062501e673e8e7517562ebc7398e7f026a146c4b785b9093612742508159142215d42b7890b0fae1efc3e680791cf626a43ea845480f3136c347840500f22c3473b409184c6271c3e2920d094a1054241806f23c616242e985250bfa33ac3dc91ad02c20912024c021003a01740098ffd0092015407d8f49001a462444880bd1c5e029460e82af200205ec6059006809301747fd805d002603ec7a481a10b721214906849b1c5e21643fd403f83ea06fc8864021803a00fc0248021016603440608b09009e0a8c06b82ad16da2a8c00f825b012203ec6be8d7924ae1c7c47d4091846602446f140d7829e045a068c23d01ae034406e80fb01ee2db4149825b04c6204c0fa8e1f037e146471140f79d7a37dc0be896e81bb03745b682630d76387206ece0515263ad2068c6d91392153406840d7818203bc07d8d4f169634d2059c89100aa455c0108b9d016609c406b864901f635ea010c05900424624044c17f15e206dc24d84150aaa04243fa8111061e2a02010c0dd00b20a8c5ce834f087a03dc8c4802104c64a443248b6d03ea358c6af8d65146213d46b040219a6635141568aa3011200846a340f7a31203be6ae8b4b1a850376448805922ae2e741a7843d016609c406b82632522192412181f510420a8433283791649035e6a58bd91a9a0abc2bb81e9124502ce6a1864904e2379a048c0211bc9012602e803f08fa00740ee8013020a02e402a83ff0a1a02442d4849b22ae01245ce929715e2364c6c7894d037a27f2024c05d020a004c02a8b9d1b2634dc10687c91b1d00fe00e803f009202cc06b80c101f601c402591891bc2377c44885771ab6284400f86fd2339035e05980c119fa33fc6eb912722b23c6c05bcb6d185e1aec130825d06660cd45b740b3816603ec038840b016e098c4e892910c920e1c5b69147039a07d41b9831501ae21ec2598be91e3a2bec79081bf0b05035e0a88d5a816f3a244b78b69087a350445781f5244a229a059ccfd19fe3a041319291070e17740e681f706ee03f45674049803a012401f409b9d2206fc746404980ba026c05980b70182012407d893b0066012c4cd8756809302dc06080dd0092035c378805d1e5608bc17440498de2012206ecb0d0886071a05bc0b712760ab45b684e7232a1ff446a809f16520a4c617812304c209742fd8441087e06cc1de84a103f22edc3dd40b7816e381443c8e0c8167) (ReplayFast.packedGroup 6 0x60c36b8ab70d0a043c25b91c1032501ee8338ae30e4201ea0d8d0630362096c07d814f00e218f47228263047640da0d8c1c903ea073418a81b1026e25f445741b1a0c6053e6ce8445246a41b2078d06320da03c40d890670202053a0d8d06d01e2005407d8071243206c20a7d06b20da053c83280f11b3a05b418d81a71f9608fc1058af91c8a4a4412d9037047614ca0a7d06d0b5e03c683190550aee41ac0788d9d044a39140a7903704a6419451b833104a2165a129c2bb08de3f2c49e929081e3418c82a857720d62d848329235087a03ec215841b00e2126c912807504660db483380f1129a05f481b4225a0c6415491a843d0812419c0a781b181e240da0a7cacd029d046e8238ae3082a156c83540f181e23f2c132906b029e41b4831811b130e0f3482a411b81e23f2c835814f0e4219ac11e8299023641541ee80751c8a099433581011b3a01ec066849b0836107c4df85690e66214208dc0f11f960994835906d079a418a078d06b029e41b439090630cd608f4195824f03b6076411685cf1c8a29cc17f8313020e069c2d78151044a03c408d905500ea36742bb887e834f41940d381b120d6039c8368251a0aa418c5b1833114e204dc1958041104e24320d3d06b20c6411c832855b034e0c54596906c834f411c2ad906503b207d483681a7124a496400a8d9d087a1ffc48f41b1858e0cac81b81b103b5093e025817f0656076408f81db06d619141c283d1062508fe8348fcb20ca082c11f9067081210f492c906c847f1ac47e5820b24e241b210fc21f20c508ce119905509d64172119c4f109ce41a2115c1051f91087e2519070842f412482b844320dd07ae8b38e46824f0edc1728962812729f45f3886280eb01d476c80931dba3b7c004821f10f23b6a03ac0750011024e76f80931db2049c771821703d637ec004855b04520c5410acaf10fea047c2d0856b0c5e18ec2e181878222061a0f5cedf09ea0022093cedf024e01640f5412781263b640938edb04563ba2093c0931db23b7c5158d53024e3b8407d8214824f3b7c492855b0011024e119800880eb024c00485af1dc23ba437c8093046601d476e8d53047e197421e81271dbd08fe0fa820b2336004a119c0931dd211ec77282191dc21be403a8d53046610f492c865704161ac400982351dc508ce4088ee30d6249c40fa820b0026107439181d881273ba476f8edb143e107420d85670936024c76e81351dbd024e76f857710222aac7718dfb01f610ac75584db080e024c76b422b9dbe0f2c8c48d52843f3b7c6148dfb130e085e0f58ede842b07fc75541eb81f63aaa057c273015d00260f58215001200bc77341eb80ba07ac773421584023c5c00a82011e2e3c2410a8ef902b6383440a922d1e4508560f582168403080477c8215042f0074773421580123cb47a085771e122bfc6b284f3119108067a08f2d1e1248d44cd84451e460c846b241f9842a07620f8c5b506e107be07d90aa83d71c3400441e981f642420efc20b1ec500e602d83c500722c9a0e7c5030b4d033e19283f5019d063e7ad80fb209104ee09d857b031d071e76c80cd1c8106f63a680bc81930b3406441b3864e0c4a0d3d065208e41b4479905483471c340234099813204f60c887e882570fb4003833d027a04ac3db8124817b02f40cdc25704b20a14396414f829e01c20ccc3211b3d06160178dc082fb096c11d417781f635aa0afd1891b3d05667b4815381f641d20a7c0fb20c5053609b8007155a22bc4e08549238201da0a4c02f1b5504b63938bd6825311ec10b4119854e011a024cf6500b2012208bc1f5062a2cd44d0410981f640e2081ca150011030e02880c281fb011c7e240f7881e19b41ac40ef82521d2c1e040e988da1c0c36883fd11e21c2a070c0fb01bb3da44a68f6481b7142402c85c50931035e07d8f58815b02b40ec40d1803a426a05ec37d07060ed205bc2cd164102ce560905681632cb45c39258814b417465890348137241c24b4091919e067203cc1a305bd01268c48da2807f283426292970ebe0f6407080b0804346246cc401f87f61b1c354401d804200fc00e8049003e01e404882ad15462c345b680fb16e2098c91d847b013602945dc8e271c4a156c45140a5935e3a6204dcd451a6a07fc6a3409180f211ec04d809103f626a48a38a291e7203ec12d84c50ff63aea048c95308f6358c3e389530121026e03c847b014a026c07d80b30c922ee475d40b3977237da052c1fb13524a44705409b9a6619246b1407980ba01e41568b0d16da03ec5b882630066261c04d80a5135e3a0a052ca8515fa3a6a04dcd4115fa352a048c9871a9d01e603c805d030901e604d80790122274461489af1e39026e0fd92910123383457e8e0280f3356c01bcc291a65007e0248021003a007c23d803700f22a8c5868b6d185e46745b8825b04c60cc41b983130122254c6f284c509ae23ec497814c8123037474781ff1d1901e623d8f2b135219246ae89531c09007e0248021007e007400f805d00f200dc0488b710136375c6f3880b1bd5024601b8f2b057e26a40258a2b1ab901e600f805d00f20ab45518b0d16da078c5b8825b03ea024404dc00b058502466f181bf1bc901e600f805f00ba3c6c55c8f29045e00cc0258a2b1aba451c06d8b7104b60944793401f80ba007c01b824304c6))) (q (ReplayFast.packedGroup 6 0x26443958e470fd6087a08fc40b12d2047a09dc1411c8e09cc838825b0276148c038413ba0ee005402d847b12d2163c0e7907302760dcc6088a7a823f4124038804b00ae391c07190571456367c0be84a5102a2c2c8ff40ab8156038e82480b9817201c40718e4700963d844c881bb18c6087c83989d700e9038e2528523165247447b08075158a41ca05cc05b173a057a055c8cf00ea02ac8fc80710172031616380128173070c01e8083810641da055c8cf00ea012c0ad88e71ec20134631807103a2130444d80ab0bda026a053c2430bba1dec093404b80960e240a98a81131e0f1413c828307aa021e3a680b4809705643ef804b010e022c0c18087098a2bc458481b6811700bc48d8070810f012c043920f01160ca44a481110311021e0c18215017200741278af102fe012c18a80e3018a029c8eb808704b6126c0e68817082a3f62071c315017200741278af10096004c1878a8101c6047c84a82290aaa055a08fc1cd04b61fec088849b124e155420a40e3a3120c2c6dc40b98172064c54040c595020e14025817f02d6252419280b5030e23ac071858712ea031205cc21515e202e442b80a7034e249c3fd824f002615543ef803d062a126c0e6819904ca105482640b9834e249c3ef8329062a0564127825b052e047c0c382ff0606170c309856b0a7e167c33481cd0172459c00941a782222bc20ccc2292079047e54a837f04b6022c1b9804b02fe05ac3ef811f062a00f41229039207a2594819411f95e2044408f4193861e0852045c1590fbe093c0bf804b005e01c4260808a82b3064c08f847d241e05641bf8199070a206a0ccc193241e047c0bf804b033216a4088816a8333214c0c3419388fa0c3c0ac920e8117022c14b818782fe012c04383010ff5060e9078159061e1fd408f85a10ad618bc31d85e7030d056654a8a810c26171c2f381578222249a0a9c17f00960e240b78a810c26171c2f385e9124e1fd43fd8367065209e405a885f14bd031e25280c6829f03ec7ac8c09023616bc819411b80e2040625281352071035681c80c7877e00f2050c585062501fe37986f50db61c542a9407b819a0a9415881b500d100f683a80fb1ed201fc7ea807b007a41441278c291c9d01ee03880c7210e11ec82f9075007a414403f8fd501e6422c1e58da6807b054c7b480a1210600f4080905f1776489431e807100ea2a44727403da0ea054c7b480a100fe3f5401e80d520be4894127832b00ea090411685cf020e0c4c49d82d100f503560a98f69014201fc7ea803d130e16bc1958240814341d4050811b20bd028606380d5210d01fe06390870142053c82f801502ae414403f816d22a231720abc14f20be41d407d8f69002a483c72780c7210e11ec40a8070829f41d40a7905101f63da40ab807100b246245ce8da682af053c82880a1018e421c8458577246a15444e4843d09b6294483e414f814241d408dc0fb1ed248946348075127601c2050c0c7210e028482f847b00e2420c08d90510a22028400a905e8237028482f92292106028482f81011b4e00f48208c35160e41f2050d08b007a4104841826520ea0284038893b01f6090c03a83531ed1028683a80a1018e421c06d9075210600f4820826513ca27c42e082a109b60dcc35681cd0b162e12063c1531ed2031c7ea803d2082046c82f89871c9e098c0ab80f08237046c828814f1c9e18f46d38445211648d483a414f829e01d40abc051001a055c15089b7019600f482080c71faa098c122837300d205cc40c4157807a410406381231fa9053e01e90410eea422a08dc0c71faa00f4820922500ea0acc08d8071029e048c727414f80ea00f4820804b1075046e01e9041244a01d40638fd517762afc3a88e4e818f41d40a78071023601d40ab832b03b6076417f884b20be004408088d322ce0f74063823882af053c03885b9023601d4828884b20be459c9068e4e829f046c57b8074823700f4820907501f63da484586ed00e230243ba905e807b00f482f8153185a3da201ec1531ed20e2401e807120ea24ec03a80ff9122054201ec03d01fe3f5201ec03d00b6239c6d380bf20be2e74048905081d3224403a403da0ea03a433581c300b6000c01e8329023500f60ac803d184d03fe323815881d3420c83a820f1c9e016c338918920a2369c0748b9d20bd03a6074908308f625a407d80ff1ed103a6074905f08f619ac02f82c712d20fac08dcc27014103a622292352115028607d8f68810703a408d8c8b1c8e023482b8d9f010641bc0ab9073014241c41398721129a25ec0a781cd0cee12b410182070e820c648d541578e7a053c83886712072274c0e08074829f09cc390894d12f6073433b8719093607d418a86af06e6106c20f83130b3a0d8c33140e9823611ec246818d1c8e02346cf907101d209cc57c906e82370064723808d0236066481c411b870e0dec5dd8f60821f262c132881c815b155420e843d062a1b6c056407180e241aa078ccb100e901c68318071021e415203dc0f1208e2a6c0a7407181f601ec038410f81e2411c0d88fcb029e2a6c0d3407b81e2411c2ad83dd130e005408792191b3a01ec7e581a7035a046a03dd0371c8a0f7403a826300f632c4834410f802a41b483589af026e41945ff852e80f740dc00a904720d62494832846500f62dfc03e86c102ae) (q (ReplayFast.packedGroup 6 0x58c0d78e530b7204d428d91770936136c84a80451b562a14846811d04420fea022c1dd16e20a841fd8521135501060258041008a30a472d4045809601146148e60808b012c02e81dd0ab60efc4b78973124a129421e8e551a7628ac09b8ad502d60112020c05d03ba06bc84c8e53212607f409a851b0396136c18a81c900ca03546d580d103ba01740d7909303fa496421e813700820cf40038a2281ab077402e81af03fa32a401686b90872009c387908c81830304066c1a320650306012807d0096030402380cc8183012c19580c103a603360808e3e81830cac06084a51c7e396c73081f90ab6249469d40c18e1a0352012c07d212242ac0258e59094a009481c8047065607e40e98db10f8242da012d091215601f4060804b1cb2129465e802d13ea121420a84110bfa16b429285890fae1f34012909f088a139c6d88be91de1009602e8fdf13ea12942088525090a17f420a8421102a13dc0058db10616033418a80248183012c72c84a516ae22f44fa8411213e3bc426d843d0bc101f603e81a30182083c10a9091215642ec4ed852309d639644488ef0842b068c07d80c0841f068c107407d834601f4107c0c101f607a60179038818306a47ac407d80fa030407e81e903df1c3481c41e981fa03ec3868f588183070c0238109006501f602e803300fa07a40f780fb0a46396203ec05d006603043a180fb215600544ed84db00fa424428890b880fb481c2b68967087a42fc03e90bd16a242da060c05d006603ec8558fdf2122318c0608bf11de1078604d8f5a8333454c82640ad815a1b7a00dc01b00e9060e36081830332172a0e8c1fd0621071e0948234836f004c5f48d80835f3f1c00e8fd8832b20241318273215d05163ab9157112235320a1ce6511ce36f209ec3c10d8e1a9a09dc02f0041047e3ad8020820746246de40f9809600ca048c02103ba0fac12482df01220bf434340e384b60a840f3833106ae0732064c05b004223b41be878114aa0c4a05cc273096622b40e686dd0cf5022e1d088e08043022c38680208117040c010c0b901924124045802100e2233c070d1f900e9032620580b901c6022a05cc0c901720b1c55740c981720384323805f01161084115801317d20322070c04b0172191c71440dd8096393205ec04b1a7102e60e1808b004201c4055c5b9232a03ec14080748137012c720408b8116005401082c7243200cc07d82c70116023404d80ab093602e483b877f11a6106c837843d129e496401e40b9802a022a055c08b002a0084038921913223d8204dc08b002a022c11e8021017a01c40ad88151c8d022e010807102fe390c04584ab20b602cc02b838914be03fc3a6819b0542418482e81951245022e0108071026a415a01fce4900963d8a010c021144200fc72380ab017e415a01fc021144200fc838808b0966412424d85c881170084510803f20e20b1c046827300b602ac82b8a2b12d2367c5858074807f0084510803f08f602ac82b403f80b60084510803d0ce24124839803f1ec2083c72385ff011a02e482b8a2b20ee367c23a813b0e7a1ce403a81cd20de033418a809b08ca005445d81b700d203e451a81af028620fa01fc021144217fc83b808b20ae11ec046823d00b6063403c811f00ea00fc72381ff20de29bc0af408b8042288402d847d02be022c5ce9048813712ec3648b19134d0246173805b028a095a010ca2101220e2402d8021013603ec23d8f6706e63dac3b689ec8137016c0108091071203ec04ccf5d23122e746b540918122008401e855b00b6163c12d80e103a2104c20a80fb087a126c04d81c90e9a462431c81f51ad61c2c22886671ec50246010803d0ab603840e8876f00ea1dbc2c783c505ee0a8412d8415039a126c18a878b11760c4c26d82df067a027c09e872c804303840e8805b01222e4411d838914be096c15082f7039a1dbc18a80750042012c3a688bb038e026405a409180b603840e8847d011600f407d81e106e60e247b280911c2609cc4fe869f01b9078623e805b0116163c1e282f7030e20f414f418787520ebc050810681c303840c386471721061e0f081870c8e02ca0c3c05b030e2e7407d8647153635aa0c3c21500b62e740c342158886104c103c55b0079038602d860104b6123c24d891b0c8e03820f0c1c30189074600980b7018a08aa0e7c04b1c8d070654d821682f74a5c0bd4195846606520dbc015039d06c602e8070833f023c0094189808e165a0a5c14b178503164fc80c482a316440624079a09240cc05e847b02a216a40cf85a90b7a3d6c11d8a5f0ba20bdc03c4151a0a611ec82780150a2e136c49187d113d902f681981b100e2412407d8f5b00ae0e240c481510e9a02f403a86ed209d06c605f9032834f011c7e440a38146088a0d2cffd00ba415a0c9c19312a9066611881e107de03ba0c9c0b700250626826804b249604d20c3c3211b41060e1f683fd05ae03ba033c26300ce296a0bfd057019703ec0258f5c8187377c40a8d4a80db136c03682430196025415080c300e905c682c925920c105ae00a81a5024905a60008170822305a4088905a82d300f42ad80f3035a366c4929058822301640018111062a259401e41118096390c335823d13aa173c1b981690222041a0acc49b044d055e0388153803a427208fd073023e3d842c880710a46) (ReplayFast.packedGroup 6 0x2c15b89cf122a0724038865503da12044f440b3804201ee81c80fb130e3d6201fc07b004200fc71f80d7207100fe1328a29016601ec01e85dd03ea156c390862712de1b7c3578653087a1bdc334803e816701ec0e78c211ec102968ac8d9e8113008408d407b817200f2021c04b158d00d600c8055173a001200cc0b30032011c03d9045008600d482b80c70166006402380d11b3602240d3807b208a010c01a80cb206a098c6418c7f20ae0734948838d06a2080c0918127076e46f43d789f3066e418418f896f077e01fc225844f096215d431640898032011c0218035019602cc81a8387034d01ee00c80470166415c0d38043006a032c81a826318fe00f4122837306f6037c7ae8163062a0c4c912801b014a01ec5fc808920b61c9c82c407b816600640d38047008600d4065903504c609141bd8f5d01be489400d831702460dd464180d100e2366c634807b161612d482d40b3803a02cc065909f008600d40178c29211902ce06580d52139010e075801d0032011c0bf40358196395400c8047003a390a00cc01901fe01743868e4280331c3400c80d900ba01c40639056803303e406c805d0e1a01c401e80190656076c12d889320b602cc0d6816680330174386904501fe032c00c804300ba416482b80d9006a01c207fc1a300ba05fa07cc0cb00ba1c3481a40d981f203647c8805d1366415a07cc0f908fa034402e80cb01fe1c3481a832b0222012c82281c7048103fe35580f900b2032c195804b233606b407f81db0b9e171416d40ff80ba032c81a81110572411207cc0d900ba1c347ae40d981f601740d1905681ab007406880d9019601747ed8dad01d639544de90a301aa032c776805d1fb636b40fd81dd142e060c85240eb8196427c07d804b1edd036644880d100ba032c7ed8dad213e0fc40fd81e3077600b472a914704da072c1a48caf04de1ec447283e90f3226f485180d5041a4294150808f01f63dbc19c81970e7a068429087050e9224b206ac0cb1caa01747ed8dad03f632bc01690a110ea078c0e583490776451c137826d23c2472418f802f0e724232068c0d101b2007406580d481b30344065815281a3034408c807081a3046406840d5a13e03ec5dd8f6e81970084017802103ba03540d280cb009a047c4738dcc81ab032c010805d01f2032c44880cb009a008402e80d90025032e065802100ba03540758e2f01fe016c06cc10301b103fe06580d501d639cc2dc80ff1c0203ec3b08e1922c639ec02b8389037a39e207fc0eb004201747178053023e29a469f40eb81d603fc081c1030042263c071c0e314bd040e010805d0ede004a07fc02100ba03fc7fd84a5077e401207fc0eb00ae047c61491891b9503ae07f80eb241a14ca07fc02100ba473402d80d9823e03ec8c48d7081ab035487e805b004207740d2811f1155035673a80cb094a11f4010805d0a46121401985a902de05cc0be806e8197008402e8feb0196435402d811f0205032e86b802100ba3fac0ee8c811efe015c08f8dbd14d200d486c85b901963bf46de87610286146c86e80ff09b6036442d85310f85032e2dc847d241a03ec0d480570712012c70087610e9a458c73d819b1cf100d623e806d006a058c830805d002607f4065403588fa01b401a805d003a004c0fe80d51b5a032e0f182a10195035602e801310ea0cc402e864d0311032e52f8276806b19340368d9b01aa00f4065813d026a126c20d8035087a07d40b840d598fe008481a807500260354044d291070e048c06f820504120dcc18a838d06260cc401e851b026a01fc54384df095215bc1e1406d95ee01b4627800480db001400f870d00da455c5f482f0801f003c08c800f01124564002801f004205145f480431499051657b801f00e202240079159000a04f401e88791536412a09ece43018e4112044c00f15ee0cec002400f800a007c007804700d9003e002801f001e01b6006800300a205da007c005001e03ec4a58345148e35da002c01f15ee00140d18d9e800b45640028089023201c47239049094a04f404680212072098c03884a513ea0914242815500da00ca09ed04903821042044cbe922b2008404482a700e240e47238f61053626442ee815920e102260108047011a00cc81c8a931c8d007e57b801d0112007c6d880af21222fa410740af830242aa00fc08915ee007c5348184803f051402e801f1b9a456473a84a50a46121401985a91339007e0a2805d015e362c4aa9159003e38cc5b29014803f09542c982cd0746007c09e8515157502be02e808f14d205246a189f516ae2d9426d8de7015e378c16683fb1bc9052602580330b7e06ec8b18de713ae37920a2c05322ae375a07fc24b090903e607d80f881132bdc0a2808901cb017407d8033071203fa044c01d03ba02240a481af02ae15dc4e490ad042a03944b041af803a06062058044829300746d6899b1b5d022600e80890291051602e8af70676007457b808f1b763784029802f1b9230a40a2416ba2ae37020b1d061003a42a2090c0212075044e2dc80708217384c4908f6481d31d84074402b802a015c1c48a5f04761d34165872d005625240c088e90242044c0b7834d0215047671f80d78096035a080d04901f6078206ac0cb1c85034682b8bbb158101f62d79034808b0304012807d008301740ee804b0082)))) (q (q (ReplayFast.packedGroup 6 0x36ac61488ad013236ba052c1c3008e003c052802f007e0116022908e814b070c023800f0816451c0528045032902960e18047001e451c0fd81e30132104c3da843d003211ec52e8361126e285c47740998386011c00780670ab6432c6dc804b228e26f459740098386011c00780670132156c73080590386011c0078db900122e743d480a50031026620a849b00ce016424b85a90aa6029c00c847b01320292053c7b50aee36ea052c47b014a029c0ff90c2814f285c0ff8ef2814b07fc4324099924a2a243e9407f801e2eec033c07f01f6026475680671ada001c09b809d0102072c8c081f51eea22bc4d7843d003248d47be4081862a0714086810703ca49fc040409d839a045c0e4409980aa1fb4041c055173a00640088507123210ea03fc0fb161235b403388911d59019e0fd8a4b142e2eca01fc5db001e00fc00c847b00962ee47298dab137a2dc484a89ab0093141c0bd403f80b2003c02591891ca636ac0fd89bd07e22dc40e5909506620a8418a909b119a0c4c1ad89ab070a03bc849401b93363942007c00f00e2006c00c8067038602aa007c00f003600fc024804f00be006404c8b9d161202f2024c0fb00cd00fe007803f131a010e02f8100807f003c033803f0085003e01f800f00fe413400d801900ce421491a844501f60122007c07f003600640338021001e027404180df070e0c541b98313066200f4052896f12e610f4222814d1b4102968258b6320a5027603f800f003600640338021013a03ec8198f5b20a64a440918577246a07d4215843d1462136c0a6817b1355027600d801900ce02743808412813b006c00c8067004210f4222809d0aee05346d4409d80360064033842b09b6045401e400f803600640338e411ca20f2c2bb923511e6003c21580fb087a392403a84db1c2629445ae80dc81070084819812102122a0c151407f80ce006c00c803f0042020c81e8e4b021e00f41228373210a01fc06f40839236006c00c806700b2204407d843d246a3daa00dc08300ce006c01e809d031a008491d8e4112de10f40a68d390e7203ec72481ff1c25027601f80431c95020e01e809d013601c40418afd00cd0276038801b00ce00fc0e180fb0066012c1ee8e4b00ea044c0b6876106363932041c0670036070c041409b80e20084060408380e216e404d803306f6027472080e9209d01e6010814f0241006e01e8067003600840a78121007e40f403c8071018204d424d8b750836119c6cb40798042063403c855b124a03ec6cb8bb91eb1006e041807104c6019c0e18113003609141b980df04860c54150831306f600cc0ba80698a62162c2d2861102d1006e0338083022601a4091808300e2121c00d8011014a325c64d8263048a4a441db82e503aa037a052c4db010601c4033869701be00f421d87170ada1b742a9406980ce020c08980710246121c1598c9b054a0ac41318067012a0914948848501f612a403480df07220d440da4083a522020c2c8801a81070294053808308f6023c0fa826300ce00841218cb1135620ac588803c814f11ec131859100ea09141bd8cb103fe3d9a052c47b04c600fc0539080810711ec01f818d21024a4404180bb157e01d2041c03f1b46082c10c907880cf0294723806700e2020c010903904c611ec83980a78b2203c2052c06700e248ec041c0832092019c038803f20e200f405980a5014e391a052c019098a4a5c26b804f1632183c5ce853b014a147a059c0190106412401e803f20e2019c03880a71c8e131426b804f16320a8c360906e810700f40338071007e41c44c681c30105019e01e80b30032019c82480a71c8e224407040a7804240e41318c8b191e4a4412280df062e0c6405340b3a0ee019c824803d0b5e00fc8388021207241bc05984091c8e4a440fa88af129d02ce21e845f129e4962033c0212072019c723847d004240e40e181cf112200cc2d8822f10ed00fe06380b30cd600fc824826501a2006412283730332414c01e807f862a15dc03f831281a3034403880c7016600fc0c7803d012e026a068c0c7016600fc132802108f6090c2c889aa818f034403880d5018e035c00d915518561b9a06bc0c701a201c405981c301f600cc0258bf90dcd031e06a80d100e202cc063801904ca035c837800304862c1c6cf845f01b206ac2f5813e81b300848398877183207aa06bc0d5018e234c00c40d5818e005400c40d1818e006400a80d100ea031c00c847b0166099406a8cb120e5035606380190432034403a80c7003211ec059826501aa32c41678da481ab02cc514924f01f6077a068c0c70197164400c40c7818e224403a91f9033a01c2063c0b304ca00f44a6849b018e391c10e8e50818f02cc132803d0c4e30844a68721234e271c9488243070e2af406f84b506a20bcc1db838d00e206d44f980690fde2bdc03a8cb1012a29e4213407f866201fa059c0cb00e20084063903f01660064425903881970084063903f0166006481c8af720862d7403a40c7818e008401f90330cd62bdc03a80cb1eb22a0c06d8bbb1b2e012c0878e3f1616126c29c40cb80420422063c071004240e42dc9177023902ce063847b00e2008481c80b3185638fa063c021207202cc71f814f0242031c6cb820b12f5031e0109039016638fc0a78121207e1ac40e1866b0532043c01f903308be) (q (ReplayFast.packedGroup 6 0xa006c003027601b400180530032008402e800d016e047c082400d80da000c0298021000a0174006811f1fdd003603680030042006402e800d020a164c07d838903510036029811e801303ec003c00303520082002c0030012008402e8005002603140364005801a00140038019002203ec010805d187e28aa00fc1471455004600c800b02b6008402e89f9002200cc09589af026e052c1fb8af3062a072c0fe911f0a463a32008cbd10031001e002842100da00a401088e7000e04dc04e8081039607d445789a1087a0fbc1fb8413015210a2006c321000b009c6f5802d004e008402e801f006a00144b4800d002100d6013801f1bca008402e8d8b006a350c05c8de8806b009c010805d1b1600b46ba8d5d003e37945bb8b7b0816013405f8019122615c43cd8dd71bce0d3c064843f1bd21c8401a8ad9078a096c1b981cd046e07244fe871906320c5c25781f70b6e1d043dd403580420a8439681e3064a04e48b081f503e2062a00fc02100ba009c01a8287141a0a8405f8019003e078c6ae81f503e61e6c0df8de6806b009c0168d75004201746c58d430a46375c02d8037006a1d646f1838306fa010406780388083092407b8090806b11d401a403784ae1d3412d827b050a02d40e68315117500b6010805d004e362c1c4804b1a8637a405c8de50bca08ec12d827b039a0c5445d8086804f01040258027005a01040228037185216e401587611a9101160108027005a01040228d5b1bc2005401580c31bba156c15a88a28093015c01081dd11d20f1c11d878514bd01161c480570042017400981dd131e11ec1e2825b05ee073416f8315078e23a2020c02d004e03ec010805d1a9e35fc00a8033004211ec6bd82b500e500b6010805d004e004c07d80291afe0064010805d0aee27c426d8033022a35f2014c02101c608ea013c021004625a400f402381ca0082008c0331322375a006cde50946375a004c0030042002400c805d004e004c008800d071208ec52f82a10592079c1988313154e20c2006c023004209dc00640278046003401282770041009602b811e80470084004801900ba016c4b48017823e004a006c00d002e016c08f4017804200340fd80090032102c00b811f039600040268053062a14bc7408ac31e35005e00b80090032008400681fb08160fc408f81cb066200040268053133e0c5418988151c0a09347478a1716fe3a4200bc00d0012006408f8001009a205474987391d1900360048019004201740098011112238cc006881520110036004815100310026010805d08421114004800d0326004c0829009059a104425284a3186500364ae8445004200243da841103f610a45258029004e07942b685810c0604bc198800d0cfe27fc098400d82ba2faa004c4450826111438040038012017401180170032000c0068061088a1aac6cb400d802e0064006800312de48d486940098046005c00c8003081600246c18445102e104a011c0030012008c00980bb03023f72011c05d054e0034001840b01f63d645dd809a802f068c00b805d001a000c01e855b004638fc044807909ea104c492903d087a05346cb4023802e017403d4017801a002407e80130b22018a006c0091fbe01740f740038006005c00690b6802f000c0048fdf00ba1aac81c400d800600247ef805d207242fc84890bd001a36c437c8093003211245b0865d0ada07d4099919103ae07641ea8322801b000c0048fdf00ba0a9c81c40038012000c7ec805d0199000e00680030032005c02e8023004a01d401691f900e100b600b805d004a010403a40258e1a005a011c1a30059005e0048024800700240128017002a000c073864d0656076431283ed07ea0cf41b583130bee049200bc64d10c6005c1098023068a1d8c189401790c6084c108801711ba022c0dc83b2801b00340048fe100ba1c340904023868a06ca006c00900460034819805d1fb10036011800c805b00bc016400d801a00240cf805d008a01c449d807c808b0034020c009033e017401e808f01f63d645418c69207a086c01fc32b0096076c116818724b900b607d92251eb10036004800d004b00bc07e400d80ba01d40068003240a015410740238d56011a004c0090386011c0f4909100463bc457b80ae80470094848808f005a006400a81c3008e003c84880231cb2205485580850f662dc43e98db1135e42da016d0bf0386011c007808f00463964210879b149642ec6d890bd017242e409681d1216d00960e18047005e003a011c1c3008e008c00481e88047017c0e18047001e00b40048cbd212242fc011804f161236c41f8914706162dc4198833506660e5417183150eee0c4c3d190bd06e609d43908719173a1cf40424023804a00260e180fb008e003c0048033005e02940168041008a32d472b90b3077e156c209843d004636bc45781f5120a0792011c1c3008e003c0fd83f116e2451c185844f07760b8c1ca80650692258c4a180228013070c023803f00fe070c023800f007e019c05280990012020c0248018807f070c023800f005e00fa041c0a50132070c023800f005e020c004803e8107029404c81c3008e003c01780fb014e136c0bd8d6d01063db2053c1c3008e003c017803f0856153405340a581f6070c023800f005e012c7b68067006502660e18047001e029469d8db5005e) (ReplayFast.packedGroup 5 0xdcc7ad8059065602840868c17020d00360058009001a004602e8042801b0174826924b026a4122005c0090022002c0d88003001a0174195801b1ec2177412d81da80370cac02e81cf249e1554086805d03b6076412d81f5006221ec6cf840d1605003602e801b00b2104c0af8c090019006e001805d002f3d8491b85dc8023002400581b10022006400b80fb003601740798f6b079635aa00dc00900ba01642098415088a110c24d84970b520cac2a985771485005e004805d040d0046001805d08f6164403a803d0ab603ec6048f6b1ece0acc451400d888a0062005c05d0016323c645800d039e129490687c5082a120c2d685b30b12149431687930022058491b806e8023000c02e81cf0906136c0a08247048a0a84133817900d602542908074801b000c005847d00ba3d8456e899106f6177424d829d043d002e02e85b9026a458c252800b01f60cac085400b8006001428d84db026a12942dc805d0096002c00c83dd00ea1d84726883506e60cac18981d900d2034c356400b826a129402e801a8013011c003808d1f8e002400580710b72012c9068e288017004c0048051008e001c7e3800b08f600645ce81b68017011c0098591045500260238c41000f00740014005847a000e002800300420174003800908f603ec0158032800b000c010805d000e00244fc801308f61a3c008800501da3c040058dc103f600945758015090e136c8ec88a080170044001802100ba001c4fc80130016056c0028a2b135e015c87681fd0396072409b80808013000c006805300220024010805d000a3fbc08f816a801b000c00380110012008402e80051fde43c478082b5142e2dc40fe8dc121da24d448e874f21c2238c30a828d1862171c0c885d100650026001800700120044010896900ba004c02d800d023e03ec014400d80060084003800900ba25a4009802d131d002600480230005002600480030022001c002800d003e36fa006c0090022001c002800d1456355c3768dc6801b000c010805d18850026001802100ba310c001802100ba005a003c00d000600640028011001211f4013889d1e02318c8ca80070b5217440c88aa5013d009e0018021000a004400c800908fa01740068013004e24ec5ef8bdb0b723c2c2bb851b01f648d42a984dd09c6001c2ab85590fae015c3ac831d023e115a013c93b040100260028011004e43840048027000a00440068003004201740098057023e46246df40278006008402e800d00260014008805b023e009c01480fb161d009e010805d0026263c013802d84b6200c0244029800a46246b740278042297c15082cb0df6458447440118276))) (q (q (ReplayFast.packedGroup 4 0x2bd2005c0050016004691480188017126c0d181b11542002400280190936002c0008437087a10ec2b68c35093601740d1803d036212142dc907716a241ba005c1a300ba06c4005848500ea0f7456e400b834606c402e8483026a13ac839400580120044001805d034600f40028017039e002c8388015012e06c2005c1a3000a005c00581b100ba41dc01e8421065607640fa81ad20de47e492c8075089201b200bc00300ba068c00b40058006001402e81a3007a03ec00d8f6b065615dc0ec81db003a06c457b807700ea35ac3ba8b611ece3d8c094816501ea0ae47b2875514e6384c4c9872110fd007600181a300ba3dac2bb803d084224ec42580751ece01b48ad8b6115163d8c04b80a31ec9006e02e81a3244a006c03a4015800a005200dc005034624ec0d8801580160164195803f03b100460d18013001a023407d92251e85003601780088017274c634400980121c34004800b001a00441b9832b03b60c4c14582910c561472008c05d002201c458d80032092091409a871b04b6126c463401180ba004482480fb035a3d6a008c0f300ba41248258d99002200645b0857720a5004602e803d00ba412c82986f908f6413c39e8771150e15b4198801510c21d1a006c00b001200340d88003000a0174826904900223904135824501f6) (ReplayFast.packedGroup 2 0xe001805d034601d4658825b03b6075c01d831503ea002c83c80b12109002e001805d03461c8413592610d6a3922000c0090346001400c805d007a002c20d841f23ea10f42aa800100ba068c83b801720dd000620f80190836116400880010029005e5968c0524b100560d181b10b72006432784870afa)) (q (ReplayFast.packedGroup 1 0x3c00680030002004c00280ca800700040098c4f011900060028019001200040d1847b0432017401e8591031a000c83d908921021be439080ad0dc1) (ReplayFast.packedGroup 0 0x70346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42075 : (runProg 6 (evenMask 217) (s42075,get4 s42075 0) p42075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h61 h66 h74 h75 h89 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s42075 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3878,Z7534,(R u65 Z24 65)⟩,⟨Z999,Z5534,Z999,Z999⟩,⟨(R u96 Z1654 96),Z6294,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2405 48),Z6892,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z289,Z4893,Z7623,Z289⟩,⟨Z1128,Z5715,Z1128,Z1128⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6414,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨Z2776,(R Z7009 u105 105),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z498 74),Z5137,Z7771,(R u74 Z498 74)⟩,⟨(R u96 Z1241 96),Z5831,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2013,(R Z6604 u105 105),Z2013,Z2013⟩,⟨Z3075,(R Z7130 u105 105),Z3075,Z3075⟩⟩,⟨⟨(R u74 Z703 74),Z5372,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1500,Z6012,Z1500,Z1500⟩,⟨(R u48 Z2243 48),Z6793,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3434,Z7445,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z4751,Z7553,Z161⟩,⟨Z1025,Z5565,Z1025,Z1025⟩,⟨Z1765,Z6319,Z1765,Z1765⟩,⟨Z2453,Z6941,Z2453,Z2453⟩⟩,⟨⟨Z328,Z4916,Z7654,Z328⟩,⟨Z1148,Z5742,Z1148,Z1148⟩,⟨Z1929,(R Z6442 u123 123),Z1929,Z1929⟩,⟨Z2822,(R Z7029 u123 123),Z2822,Z2822⟩⟩,⟨⟨(R u75 Z557 75),Z5188,(R Z7798 u105 105),(R u75 Z557 75)⟩,⟨(R Z1333 u10 10),Z5855,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2029,Z6660,Z2029,Z2029⟩,⟨(R u61 Z3163 61),Z7148,(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨(R u75 Z761 75),Z5407,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1546 96),Z6056,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6812,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3528,Z7463,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4784,(R Z7575 u122 122),(R Z189 u66 66)⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z5607,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1820,(R Z6343 u123 123),Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z6961,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z348,Z4935,Z7673,Z348⟩,⟨Z1184,Z5765,Z1184,Z1184⟩,⟨Z1957,Z6469,Z1957,Z1957⟩,⟨Z2867,Z7082,Z2867,Z2867⟩⟩,⟨⟨Z618,Z5267,(R (R Z7825 u105 105) u123 123),Z618⟩,⟨(R u89 Z1397 89),Z5871,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2070 112),Z6723,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u61 Z3224 61),(R (R Z7170 u122 122) u123 123),(R u61 Z3224 61),(R u61 Z3224 61)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5452,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1580 32),(R Z6092 u122 122),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2317,(R Z6841 u105 105),Z2317,Z2317⟩,⟨Z3656,(R Z7484 u123 123),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z261,Z4850,(R Z7603 u123 123),Z261⟩,⟨Z1100,Z5671,Z1100,Z1100⟩,⟨Z1850,(R Z6376 u105 105),Z1850,Z1850⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6979 u122 122),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z380,Z5053,(R Z7741 u105 105),Z380⟩,⟨Z1200,Z5794,Z1200,Z1200⟩,⟨Z1984,(R Z6564 u123 123),Z1984,Z1984⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7101,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z654,Z5310,Z654,Z654⟩,⟨(R u96 Z1445 96),Z5972,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2158 u10 10),Z6743,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3331,(R Z7416 u105 105),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5487,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1634 32),Z6132,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2362 48),(R Z6861 u123 123),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3764,Z7506,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4734,(R Z7539 u105 105),(R u65 Z117 65)⟩,⟨Z1004,Z5541,Z1004,Z1004⟩,⟨(R u96 Z1658 96),Z6301,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),Z6896,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z296 u66 66),Z4902,(R Z7628 u123 123),(R Z296 u66 66)⟩,⟨Z1133,Z5723,Z1133,Z1133⟩,⟨Z1899,Z6420,Z1899,Z1899⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7013 u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5146,(R Z7776 u105 105),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1247 96),Z5836,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2017,Z6612,Z2017,Z2017⟩,⟨(R (R Z3100 u122 122) u123 123),(R Z7134 u122 122),(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R u74 Z714 74),Z5377,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u89 Z1509 89),(R Z6024 u123 123),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2253 48),Z6798,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3451,Z7449,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4760,(R Z7558 u122 122),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1030,Z5574,Z1030,Z1030⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6323 u105 105),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2462 48),Z6946,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z332,Z4922,(R Z7658 u123 123),Z332⟩,⟨Z1154,Z5746,Z1154,Z1154⟩,⟨Z1933,Z6455,Z1933,Z1933⟩,⟨(R (R Z2836 u115 115) u117 117),Z7068,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5198,Z7803,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5859,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2039 48),(R Z6680 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u61 Z3167 61),(R Z7153 u105 105),(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩,⟨⟨Z765,Z5411,Z765,Z765⟩,⟨(R u96 Z1556 96),Z6064,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2295,(R Z6816 u123 123),Z2295,Z2295⟩,⟨Z3564,(R Z7468 u105 105),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4802,(R Z7590 u105 105),(R u65 Z221 65)⟩,⟨Z1070,Z5624,Z1070,Z1070⟩,⟨Z1828,Z6356,Z1828,Z1828⟩,⟨(R u112 Z2485 112),Z6965,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z352,Z5010,Z7678,Z352⟩,⟨Z1188,Z5775,Z1188,Z1188⟩,⟨Z1963,Z6480,Z1963,Z1963⟩,⟨Z2878,Z7087,Z2878,Z2878⟩⟩,⟨⟨(R u9 Z624 9),Z5277,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1414 32),Z5906,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2076 112),Z6727,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3258 u123 123) u125 125),Z7402,(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5462,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1600 96),Z6113,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u105 105),(R Z6846 u123 123),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3675,Z7492,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4858,Z7608,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1104,Z5692,Z1104,Z1104⟩,⟨Z1856,Z6384,Z1856,Z1856⟩,⟨(R Z2680 u114 114),(R Z6994 u105 105),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z389,Z5057,(R Z7745 u122 122),Z389⟩,⟨(R u32 Z1210 32),Z5810,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,(R Z6573 u105 105),Z1992,Z1992⟩,⟨Z3006,(R Z7105 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z665 u73 73),Z5332,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1452 96),Z5984,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2180 74),Z6779,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3339,(R Z7420 u122 122),Z3339,Z3339⟩⟩,⟨⟨Z967,Z5503,Z967,Z967⟩,⟨(R u32 Z1642 32),(R Z6142 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2376 112),(R (R Z6866 u105 105) u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3829,(R Z7510 u123 123),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4742,(R Z7543 u122 122),(R u65 Z127 65)⟩,⟨Z1016,Z5550,Z1016,Z1016⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6311,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2430 112),Z6932,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z308,Z4906,(R Z7645 u105 105),Z308⟩,⟨Z1139,Z5728,Z1139,Z1139⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6424 u105 105),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2795,(R Z7018 u105 105),Z2795,Z2795⟩⟩,⟨⟨(R u75 Z543 75),Z5160,(R (R Z7780 u105 105) u123 123),(R u75 Z543 75)⟩,⟨(R u121 (R u89 Z1293 89) 121),Z5845,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨Z2021,(R Z6624 u123 123),Z2021,Z2021⟩,⟨(R u61 Z3109 61),Z7139,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z724,Z5389,Z724,Z724⟩,⟨(R u32 Z1522 32),Z6044,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6802,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3456,(R Z7454 u105 105),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z175,Z4769,(R (R Z7564 u122 122) u123 123),Z175⟩,⟨Z1036,Z5580,Z1036,Z1036⟩,⟨Z1800,Z6330,Z1800,Z1800⟩,⟨(R u112 Z2473 112),Z6951,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z336,Z4927,Z7663,Z336⟩,⟨Z1162,Z5750,Z1162,Z1162⟩,⟨Z1942,Z6460,Z1942,Z1942⟩,⟨Z2841,Z7073,Z2841,Z2841⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5217,(R Z7809 u122 122),(R (R Z588 u10 10) u11 11)⟩,⟨Z1360,Z5863,Z1360,Z1360⟩,⟨(R u48 Z2047 48),(R (R Z6704 u122 122) u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3204,Z7158,Z3204,Z3204⟩⟩,⟨⟨Z777,Z5416,Z777,Z777⟩,⟨(R u96 Z1560 96),Z6068,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2308,(R Z6822 u105 105),Z2308,Z2308⟩,⟨Z3614,(R (R Z7472 u105 105) u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4811,(R Z7594 u122 122),(R u65 Z231 65)⟩,⟨(R Z1089 u81 81),Z5649,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1834,Z6367,Z1834,Z1834⟩,⟨Z2646,(R Z6969 u123 123),Z2646,Z2646⟩⟩,⟨⟨Z357,Z5030,(R Z7683 u123 123),Z357⟩,⟨Z1192,Z5781,Z1192,Z1192⟩,⟨Z1970,(R Z6488 u123 123),Z1970,Z1970⟩,⟨Z2890,Z7091,Z2890,Z2890⟩⟩,⟨⟨(R u9 Z631 9),Z5293,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1424 32),Z5934,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u9 Z2096 9),Z6734,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7406,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z5470,Z920,Z920⟩,⟨(R u96 Z1604 96),Z6118,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6851,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3710,Z7496,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z275,Z4868,(R Z7613 u105 105),Z275⟩,⟨Z1113,Z5702,Z1113,Z1113⟩,⟨Z1865,(R Z6392 u122 122),Z1865,Z1865⟩,⟨Z2750,(R Z6999 u123 123),Z2750,Z2750⟩⟩,⟨⟨Z400,Z5068,(R Z7750 u105 105),Z400⟩,⟨(R u32 Z1218 32),Z5815,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,Z6581,Z1996,Z1996⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7111 u105 105),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z670 u73 73),Z5359,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1463,Z5996,Z1463,Z1463⟩,⟨Z2197,Z6784,Z2197,Z2197⟩,⟨Z3394,Z7426,Z3394,Z3394⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5507,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1646 96),Z6148,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2386 112),(R Z6871 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3859,Z7525,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4746,(R Z7548 u105 105),Z141⟩,⟨Z1021,Z5561,Z1021,Z1021⟩,⟨(R (R Z1760 u66 66) u97 97),Z6315,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2434 112),Z6937,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4911,(R Z7649 u122 122),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1144,Z5737,Z1144,Z1144⟩,⟨(R (R Z1923 u97 97) u117 117),Z6434,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7023,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z547 75),Z5183,Z7787,(R u75 Z547 75)⟩,⟨Z1325,Z5851,Z1325,Z1325⟩,⟨Z2025,(R (R Z6644 u105 105) u122 122),Z2025,Z2025⟩,⟨(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R Z7143 u123 123),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z746 u11 11),Z5400,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1532 32),Z6052,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6808,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3465,(R Z7458 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z185,Z4778,(R Z7571 u105 105),Z185⟩,⟨Z1040,Z5584,Z1040,Z1040⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6338 u122 122),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2477 112),Z6955,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z344,Z4931,(R Z7668 u105 105),Z344⟩,⟨Z1175,Z5758,Z1175,Z1175⟩,⟨Z1951,(R Z6465 u105 105),Z1951,Z1951⟩,⟨Z2862,Z7077,Z2862,Z2862⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5253,(R (R Z7820 u105 105) u122 122),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5867,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2061 112),Z6718,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3208 u125 125),Z7163,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5425,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1575 32),(R Z6076 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u61 Z2312 61),(R Z6826 u122 122),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3618,(R Z7477 u123 123),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4818,Z7599,(R u65 Z238 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5661,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1845,Z6372,Z1845,Z1845⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6975 u105 105),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z374,Z5044,Z7735,Z374⟩,⟨Z1196,Z5786,Z1196,Z1196⟩,⟨Z1976,Z6548,Z1976,Z1976⟩,⟨Z2959,Z7097,Z2959,Z2959⟩⟩,⟨⟨Z647,Z5305,Z647,Z647⟩,⟨(R u32 Z1431 32),Z5956,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2142,Z6739,Z2142,Z2142⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7411,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5479,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z6124,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2352 48),Z6857,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3760,Z7502,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z282,Z4882,Z7618,Z282⟩,⟨Z1124,Z5707,Z1124,Z1124⟩,⟨Z1869,Z6404,Z1869,Z1869⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),Z7004,(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z405,Z5106,(R Z7761 u123 123),Z405⟩,⟨(R u96 Z1232 96),Z5827,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,(R Z6592 u122 122),Z2004,Z2004⟩,⟨Z3054,(R Z7115 u122 122),Z3054,Z3054⟩⟩,⟨⟨(R Z694 u10 10),Z5368,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u61 Z1482 61),(R Z6002 u105 105),(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨Z2206,Z6788,Z2206,Z2206⟩,⟨Z3403,Z7430,Z3403,Z3403⟩⟩,⟨⟨Z991,Z5520,Z991,Z991⟩,⟨(R u96 Z1650 96),Z6156,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2390 112),Z6887,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3863,(R Z7529 u123 123),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3881,Z7535,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z1001,Z5537,Z1001,Z1001⟩,⟨(R u96 Z1655 96),Z6296,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2406 48),Z6893,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z293,Z4896,(R Z7624 u122 122),Z293⟩,⟨Z1129,Z5716,Z1129,Z1129⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6415,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2780,Z7010,Z2780,Z2780⟩⟩,⟨⟨(R u74 Z501 74),Z5139,Z7772,(R u74 Z501 74)⟩,⟨(R u96 Z1242 96),Z5832,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2014,Z6606,Z2014,Z2014⟩,⟨Z3077,Z7131,Z3077,Z3077⟩⟩,⟨⟨(R u74 Z704 74),Z5373,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u89 Z1503 89),Z6014,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2247 48),Z6794,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3436,(R Z7446 u105 105),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4752,(R Z7554 u122 122),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1027,Z5569,Z1027,Z1027⟩,⟨Z1770,Z6320,Z1770,Z1770⟩,⟨(R u48 Z2456 48),Z6942,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z329,Z4917,Z7655,Z329⟩,⟨Z1149,Z5743,Z1149,Z1149⟩,⟨Z1930,(R Z6444 u123 123),Z1930,Z1930⟩,⟨Z2823,(R Z7031 u122 122),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z558 75),Z5189,(R Z7799 u105 105),(R u75 Z558 75)⟩,⟨(R u89 Z1335 89),Z5856,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2032 48),(R Z6664 u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u61 Z3164 61),(R Z7149 u122 122),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩,⟨⟨(R u75 Z762 75),Z5408,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1547 96),Z6061,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6813,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3531,Z7464,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4785,(R Z7576 u123 123),(R Z190 u66 66)⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5608,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1821,(R Z6344 u123 123),Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z6962,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z349,Z4960,Z7674,Z349⟩,⟨Z1185,Z5767,Z1185,Z1185⟩,⟨Z1958,Z6472,Z1958,Z1958⟩,⟨Z2869,Z7083,Z2869,Z2869⟩⟩,⟨⟨(R u9 Z619 9),Z5269,(R (R Z7828 u105 105) u123 123),(R u9 Z619 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5872,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2071 112),(R Z6724 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u61 Z3225 61),Z7398,(R u61 Z3225 61),(R u61 Z3225 61)⟩⟩,⟨⟨Z883,Z5453,Z883,Z883⟩,⟨(R u32 Z1581 32),(R Z6096 u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2330,Z6842,Z2330,Z2330⟩,⟨Z3658,(R (R Z7486 u122 122) u123 123),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z262,Z4853,(R Z7605 u105 105),Z262⟩,⟨Z1101,Z5678,Z1101,Z1101⟩,⟨Z1851,Z6377,Z1851,Z1851⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6980 u123 123),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z382,Z5054,Z7742,Z382⟩,⟨(R u32 Z1203 32),Z5797,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1988,Z6569,Z1988,Z1988⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7102,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z658,Z5311,Z658,Z658⟩,⟨(R u96 Z1446 96),Z5978,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2159 u10 10),Z6744,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3333,Z7417,Z3333,Z3333⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5489,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1636 32),Z6136,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2363 48),(R Z6863 u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3826,Z7507,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4736,Z7540,(R u65 Z118 65)⟩,⟨Z1005,Z5543,Z1005,Z1005⟩,⟨Z1712,Z6302,Z1712,Z1712⟩,⟨(R u48 Z2410 48),Z6897,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z298 u66 66),Z4903,(R (R Z7630 u122 122) u123 123),(R Z298 u66 66)⟩,⟨Z1134,Z5724,Z1134,Z1134⟩,⟨Z1901,(R Z6421 u105 105),Z1901,Z1901⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7014 u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5147,(R Z7777 u105 105),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u89 Z1281 89),Z5837,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2018,Z6613,Z2018,Z2018⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7135 u123 123),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨(R u74 Z715 74),Z5378,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1516 u125 125),Z6030,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2254 48),(R Z6799 u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3452,(R Z7450 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z172,Z4762,(R Z7559 u123 123),Z172⟩,⟨Z1031,Z5576,Z1031,Z1031⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6324 u105 105),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2465 48),Z6947,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z333,Z4923,(R Z7660 u105 105),Z333⟩,⟨Z1159,Z5747,Z1159,Z1159⟩,⟨Z1934,Z6456,Z1934,Z1934⟩,⟨(R Z2838 u115 115),Z7069,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5203,Z7804,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5860,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2041 48),(R Z6684 u123 123),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3175,(R Z7154 u105 105),Z3175,Z3175⟩⟩,⟨⟨(R u75 Z768 75),Z5413,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1557 96),Z6065,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u61 Z2301 61),Z6819,(R u61 Z2301 61),(R u61 Z2301 61)⟩,⟨Z3566,(R Z7469 u105 105),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4805,Z7591,(R u65 Z225 65)⟩,⟨Z1071,Z5628,Z1071,Z1071⟩,⟨Z1831,Z6364,Z1831,Z1831⟩,⟨(R u112 Z2487 112),Z6966,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z353,Z5011,(R Z7679 u122 122),Z353⟩,⟨Z1189,Z5776,Z1189,Z1189⟩,⟨Z1967,(R Z6481 u122 122),Z1967,Z1967⟩,⟨Z2879,(R Z7088 u105 105),Z2879,Z2879⟩⟩,⟨⟨(R u9 Z625 9),Z5280,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1418 32),Z5914,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2084,(R Z6728 u122 122),Z2084,Z2084⟩,⟨(R (R Z3260 u123 123) u125 125),Z7403,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5463,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1601 96),Z6114,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6848,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3677,Z7493,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4860,(R Z7609 u122 122),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1105,Z5697,Z1105,Z1105⟩,⟨Z1858,Z6385,Z1858,Z1858⟩,⟨Z2734,Z6995,Z2734,Z2734⟩⟩,⟨⟨Z391,Z5058,(R Z7746 u123 123),Z391⟩,⟨(R u32 Z1212 32),Z5812,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1993,(R Z6575 u105 105),Z1993,Z1993⟩,⟨Z3009,Z7108,Z3009,Z3009⟩⟩,⟨⟨(R Z666 u73 73),Z5336,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1456 96),Z5990,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6780,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3341,(R Z7421 u123 123),Z3341,Z3341⟩⟩,⟨⟨Z968,Z5504,Z968,Z968⟩,⟨(R u96 Z1643 96),(R Z6143 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2377 112),(R (R Z6867 u105 105) u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3830,Z7522,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4743,(R Z7544 u123 123),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1017,Z5555,Z1017,Z1017⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z6312,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2431 112),Z6933,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z309,Z4907,Z7646,Z309⟩,⟨Z1140,Z5730,Z1140,Z1140⟩,⟨(R Z1919 u97 97),Z6428,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2796,(R (R Z7019 u105 105) u122 122),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z544 75),Z5164,Z7782,(R u75 Z544 75)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5846,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2022,(R Z6632 u105 105),Z2022,Z2022⟩,⟨(R u61 Z3115 61),Z7140,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z738,Z5393,Z738,Z738⟩,⟨(R u32 Z1523 32),Z6045,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),(R Z6803 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3458,Z7455,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z176,Z4773,Z7568,Z176⟩,⟨Z1037,Z5581,Z1037,Z1037⟩,⟨(R (R Z1812 u97 97) u115 115),Z6332,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2474 112),(R Z6952 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z340,Z4928,(R Z7664 u122 122),Z340⟩,⟨Z1164,Z5751,Z1164,Z1164⟩,⟨Z1943,Z6461,Z1943,Z1943⟩,⟨Z2843,Z7074,Z2843,Z2843⟩⟩,⟨⟨(R Z590 u11 11),Z5225,(R Z7810 u123 123),(R Z590 u11 11)⟩,⟨Z1369,Z5864,Z1369,Z1369⟩,⟨(R u48 Z2048 48),Z6713,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3205 u122 122) u125 125),Z7159,(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5417,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1561 96),Z6072,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u61 Z2309 61),Z6823,(R u61 Z2309 61),(R u61 Z2309 61)⟩,⟨Z3615,Z7474,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4812,(R Z7595 u123 123),(R u65 Z232 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5650,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1839,Z6368,Z1839,Z1839⟩,⟨Z2647,Z6972,Z2647,Z2647⟩⟩,⟨⟨Z359,Z5035,(R (R Z7685 u122 122) u123 123),Z359⟩,⟨Z1193,Z5782,Z1193,Z1193⟩,⟨Z1971,Z6536,Z1971,Z1971⟩,⟨Z2891,(R Z7092 u122 122),Z2891,Z2891⟩⟩,⟨⟨Z634,Z5298,Z634,Z634⟩,⟨(R u32 Z1425 32),Z5938,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),Z6735,(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7407,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5473,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1605 96),Z6120,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2349 48),Z6852,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3741,Z7497,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z276,Z4870,(R Z7614 u105 105),Z276⟩,⟨Z1114,Z5704,Z1114,Z1114⟩,⟨Z1866,(R Z6396 u123 123),Z1866,Z1866⟩,⟨Z2754,Z7001,Z2754,Z2754⟩⟩,⟨⟨Z401,Z5072,(R (R Z7752 u105 105) u123 123),Z401⟩,⟨(R u32 Z1219 32),Z5816,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,Z6584,Z1997,Z1997⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7112,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z671,Z5360,Z671,Z671⟩,⟨Z1466,Z5998,Z1466,Z1466⟩,⟨Z2200,Z6785,Z2200,Z2200⟩,⟨Z3395,(R Z7427 u105 105),Z3395,Z3395⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5508,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1647 96),Z6149,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2387 112),(R Z6876 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3860,Z7526,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4747,(R (R Z7549 u105 105) u122 122),Z158⟩,⟨Z1022,Z5562,Z1022,Z1022⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6316,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2435 112),Z6938,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4912,(R Z7650 u123 123),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1145,Z5738,Z1145,Z1145⟩,⟨Z1924,Z6435,Z1924,Z1924⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7024 u122 122),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z548 75),Z5184,(R Z7789 u123 123),(R u75 Z548 75)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5852,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2026,(R (R Z6648 u105 105) u123 123),Z2026,Z2026⟩,⟨(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R Z7145 u105 105),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z747 u11 11),Z5403,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1533 32),Z6053,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6809,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3512,(R Z7459 u123 123),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z186,Z4779,Z7572,Z186⟩,⟨Z1041,Z5585,Z1041,Z1041⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6340 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R Z6956 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z345,Z4932,(R Z7669 u105 105),Z345⟩,⟨Z1177,Z5759,Z1177,Z1177⟩,⟨Z1953,(R Z6466 u105 105),Z1953,Z1953⟩,⟨Z2864,Z7078,Z2864,Z2864⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5257,(R (R Z7821 u105 105) u123 123),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u89 Z1388 89),Z5868,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2064 112),Z6719,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3211,(R Z7164 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5427,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1577 32),Z6080,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2313,(R Z6827 u123 123),Z2313,Z2313⟩,⟨Z3619,(R Z7480 u122 122),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4820,Z7600,(R u65 Z239 65)⟩,⟨Z1095,Z5662,Z1095,Z1095⟩,⟨Z1846,(R Z6373 u105 105),Z1846,Z1846⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6976,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z377,Z5048,Z7736,Z377⟩,⟨Z1197,Z5787,Z1197,Z1197⟩,⟨Z1977,Z6552,Z1977,Z1977⟩,⟨Z2962,Z7098,Z2962,Z2962⟩⟩,⟨⟨Z648,Z5306,Z648,Z648⟩,⟨(R u32 Z1432 32),Z5957,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2144,Z6740,Z2144,Z2144⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7413,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5480,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1627 32),Z6129,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2359 48),Z6858,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3761,Z7503,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z283,Z4887,Z7619,Z283⟩,⟨Z1125,Z5712,Z1125,Z1125⟩,⟨Z1870,Z6410,Z1870,Z1870⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7005,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5107,(R Z7764 u123 123),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1235 96),Z5828,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2006,(R Z6596 u123 123),Z2006,Z2006⟩,⟨Z3055,(R Z7116 u123 123),Z3055,Z3055⟩⟩,⟨⟨Z695,Z5369,Z695,Z695⟩,⟨(R u61 Z1486 61),(R Z6003 u105 105),(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u75 Z2224 75),Z6789,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3405,(R Z7431 u122 122),Z3405,Z3405⟩⟩,⟨⟨Z992,Z5526,Z992,Z992⟩,⟨(R u96 Z1651 96),(R Z6160 u122 122),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2402 48),Z6888,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3874,Z7531,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3885,(R Z7536 u122 122),(R u65 Z115 65)⟩,⟨Z1002,Z5538,Z1002,Z1002⟩,⟨(R u96 Z1656 96),Z6298,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R Z6894 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z294 u66 66),Z4897,(R Z7625 u123 123),(R Z294 u66 66)⟩,⟨Z1130,Z5720,Z1130,Z1130⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6416,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2781 u114 114) u117 117),Z7011,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u74 Z504 74),Z5142,(R Z7773 u122 122),(R u74 Z504 74)⟩,⟨(R u96 Z1244 96),Z5833,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2015,Z6608,Z2015,Z2015⟩,⟨Z3078,Z7132,Z3078,Z3078⟩⟩,⟨⟨Z705,Z5374,Z705,Z705⟩,⟨(R u89 Z1504 89),Z6016,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2248 48),Z6796,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3437,Z7447,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4753,(R Z7555 u123 123),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1028,Z5570,Z1028,Z1028⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6321 u105 105),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2457 48),(R Z6943 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z330,Z4920,Z7656,Z330⟩,⟨Z1151,Z5744,Z1151,Z1151⟩,⟨Z1931,Z6453,Z1931,Z1931⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7032 u123 123),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5191,(R (R Z7800 u105 105) u122 122),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5857,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2035 48),(R Z6668 u123 123),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u61 Z3165 61),(R Z7150 u123 123),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨(R u75 Z763 75),Z5409,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1548 96),Z6062,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6814,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3533,(R Z7465 u122 122),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4796,Z7588,(R Z191 u66 66)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5612,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1822,Z6349,Z1822,Z1822⟩,⟨(R u112 Z2483 112),Z6963,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z350,Z5001,(R Z7675 u122 122),Z350⟩,⟨Z1186,Z5772,Z1186,Z1186⟩,⟨Z1960,Z6475,Z1960,Z1960⟩,⟨Z2870,Z7085,Z2870,Z2870⟩⟩,⟨⟨Z621,Z5272,(R Z7835 u123 123),Z621⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5879,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2073 112),Z6725,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u61 Z3226 61),Z7399,(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩,⟨⟨Z894,Z5455,Z894,Z894⟩,⟨(R u32 Z1582 32),Z6110,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2336,Z6843,Z2336,Z2336⟩,⟨Z3660,Z7489,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z263,Z4854,Z7606,Z263⟩,⟨Z1102,Z5679,Z1102,Z1102⟩,⟨Z1852,Z6379,Z1852,Z1852⟩,⟨(R (R Z2677 u114 114) u115 115),Z6992,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z385,Z5055,Z7743,Z385⟩,⟨(R u32 Z1206 32),Z5801,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1989,Z6570,Z1989,Z1989⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7103,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z659,Z5312,Z659,Z659⟩,⟨(R u96 Z1450 96),Z5981,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2162 u10 10),(R Z6745 u122 122),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5499,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1637 32),Z6137,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2364 48),(R Z6864 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3827,Z7508,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4737,Z7541,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1014,Z5547,Z1014,Z1014⟩,⟨Z1723,Z6309,Z1723,Z1723⟩,⟨(R u112 Z2428 112),(R Z6898 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z299 u66 66),Z4904,Z7643,(R Z299 u66 66)⟩,⟨Z1137,Z5726,Z1137,Z1137⟩,⟨Z1906,(R Z6422 u105 105),Z1906,Z1906⟩,⟨(R Z2786 u114 114),(R Z7016 u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5154,(R Z7778 u105 105),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u121 (R u89 Z1284 89) 121),Z5842,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨Z2019,Z6616,Z2019,Z2019⟩,⟨(R Z3103 u123 123),Z7137,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R u74 Z716 74),Z5381,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1520 32),Z6032,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),Z6800,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3454,(R Z7451 u123 123),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z173,Z4767,(R Z7561 u122 122),Z173⟩,⟨Z1034,Z5577,Z1034,Z1034⟩,⟨Z1796,Z6326,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6949,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z334,Z4924,Z7661,Z334⟩,⟨Z1160,Z5748,Z1160,Z1160⟩,⟨Z1940,Z6457,Z1940,Z1940⟩,⟨(R (R Z2839 u115 115) u117 117),Z7070,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5207,(R Z7806 u123 123),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u74 Z1347 74),Z5861,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2044 48),(R Z6692 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3176,(R (R Z7155 u105 105) u122 122),Z3176,Z3176⟩⟩,⟨⟨(R u75 Z769 75),Z5414,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1558 96),Z6066,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u61 Z2303 61),Z6820,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3572,(R Z7470 u105 105),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4807,Z7592,(R u65 Z226 65)⟩,⟨Z1076,Z5631,Z1076,Z1076⟩,⟨Z1832,Z6365,Z1832,Z1832⟩,⟨Z2628,Z6967,Z2628,Z2628⟩⟩,⟨⟨Z354,Z5020,(R Z7680 u123 123),Z354⟩,⟨Z1190,Z5779,Z1190,Z1190⟩,⟨Z1968,(R Z6484 u122 122),Z1968,Z1968⟩,⟨Z2887,Z7089,Z2887,Z2887⟩⟩,⟨⟨Z628,Z5284,Z628,Z628⟩,⟨(R u32 Z1419 32),Z5922,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2087 9),(R Z6729 u123 123),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3261 u125 125),(R Z7404 u105 105),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5464,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1602 96),Z6115,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2345 u125 125),(R Z6849 u105 105),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3684,(R Z7494 u105 105),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4865,(R Z7610 u123 123),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1107,Z5700,Z1107,Z1107⟩,⟨Z1859,Z6386,Z1859,Z1859⟩,⟨Z2748,Z6996,Z2748,Z2748⟩⟩,⟨⟨Z392,Z5062,(R Z7748 u105 105),Z392⟩,⟨(R u32 Z1215 32),Z5813,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1994,(R Z6576 u105 105),Z1994,Z1994⟩,⟨Z3018,Z7109,Z3018,Z3018⟩⟩,⟨⟨(R Z667 u73 73),Z5337,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1457 96),Z5992,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6781,Z2189,Z2189⟩,⟨Z3392,Z7424,Z3392,Z3392⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5505,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1644 96),(R Z6144 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2378 112),Z6869,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3831,Z7523,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4744,(R Z7546 u105 105),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1018,Z5557,Z1018,Z1018⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6313,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2432 112),Z6934,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z310,Z4908,Z7647,Z310⟩,⟨Z1142,Z5731,Z1142,Z1142⟩,⟨(R (R Z1920 u97 97) u117 117),Z6432,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2797,(R (R Z7020 u105 105) u123 123),Z2797,Z2797⟩⟩,⟨⟨(R u75 Z545 75),Z5178,Z7783,(R u75 Z545 75)⟩,⟨Z1307,Z5848,Z1307,Z1307⟩,⟨Z2023,(R Z6636 u105 105),Z2023,Z2023⟩,⟨(R u61 Z3121 61),Z7141,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z739,Z5394,Z739,Z739⟩,⟨(R u32 Z1530 32),Z6048,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6804 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3460,Z7456,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z177,Z4774,Z7569,Z177⟩,⟨Z1038,Z5582,Z1038,Z1038⟩,⟨(R Z1813 u97 97),Z6334,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2475 112),Z6953,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z341,Z4929,(R Z7665 u123 123),Z341⟩,⟨Z1167,Z5752,Z1167,Z1167⟩,⟨Z1944,Z6463,Z1944,Z1944⟩,⟨Z2844,(R Z7075 u105 105),Z2844,Z2844⟩⟩,⟨⟨(R Z591 u10 10),Z5230,(R Z7818 u105 105),(R Z591 u10 10)⟩,⟨Z1378,Z5865,Z1378,Z1378⟩,⟨(R u48 Z2050 48),Z6716,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7160 u122 122),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5422,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1573 32),(R Z6074 u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2310,Z6824,Z2310,Z2310⟩,⟨Z3616,Z7475,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4816,Z7597,(R u65 Z233 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5651,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1843,Z6369,Z1843,Z1843⟩,⟨Z2648,Z6973,Z2648,Z2648⟩⟩,⟨⟨Z360,Z5036,Z7733,Z360⟩,⟨Z1194,Z5784,Z1194,Z1194⟩,⟨Z1972,Z6540,Z1972,Z1972⟩,⟨Z2892,(R Z7093 u123 123),Z2892,Z2892⟩⟩,⟨⟨(R u9 Z637 9),Z5303,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1426 32),(R Z5942 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2136,Z6736,Z2136,Z2136⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7408 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5476,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1606 96),Z6121,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2350 48),(R Z6853 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3758,(R Z7498 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z277,Z4875,(R (R Z7615 u105 105) u122 122),Z277⟩,⟨Z1119,Z5705,Z1119,Z1119⟩,⟨Z1867,Z6401,Z1867,Z1867⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7002 u105 105),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z403,Z5078,Z7755,Z403⟩,⟨(R u32 Z1221 32),Z5823,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2001,Z6585,Z2001,Z2001⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7113,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z680,Z5362,Z680,Z680⟩,⟨(R u61 Z1475 61),Z6000,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨Z2201,(R Z6786 u105 105),Z2201,Z2201⟩,⟨Z3397,Z7428,Z3397,Z3397⟩⟩,⟨⟨Z989,Z5514,Z989,Z989⟩,⟨(R u96 Z1648 96),Z6152,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2388 112),(R Z6879 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3861,Z7527,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4748,(R (R Z7550 u105 105) u123 123),Z159⟩,⟨Z1023,Z5563,Z1023,Z1023⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6317,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2436 112),(R Z6939 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4913,Z7652,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1146,Z5740,Z1146,Z1146⟩,⟨Z1925,Z6436,Z1925,Z1925⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7027,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u75 Z555 75),Z5185,(R Z7792 u123 123),(R u75 Z555 75)⟩,⟨(R Z1329 u25 25),Z5853,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2027,Z6656,Z2027,Z2027⟩,⟨(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),Z7146,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z748,Z5404,Z748,Z748⟩,⟨(R u32 Z1534 32),Z6054,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6810,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3514,(R Z7461 u105 105),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z187,Z4782,Z7573,Z187⟩,⟨Z1042,Z5586,Z1042,Z1042⟩,⟨Z1818,(R Z6341 u123 123),Z1818,Z1818⟩,⟨(R u112 Z2479 112),(R Z6957 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z346,Z4933,(R (R Z7670 u105 105) u122 122),Z346⟩,⟨Z1178,Z5760,Z1178,Z1178⟩,⟨Z1955,(R Z6467 u105 105),Z1955,Z1955⟩,⟨Z2865,(R Z7079 u122 122),Z2865,Z2865⟩⟩,⟨⟨(R u75 Z599 75),Z5263,(R Z7823 u105 105),(R u75 Z599 75)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5869,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2065 112),Z6721,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u61 Z3222 61),(R Z7165 u123 123),(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5429,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1578 32),Z6084,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u61 Z2314 61),Z6839,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3620,(R Z7481 u123 123),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z244,Z4825,Z7601,Z244⟩,⟨Z1096,Z5668,Z1096,Z1096⟩,⟨Z1847,(R Z6374 u105 105),Z1847,Z1847⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6977,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z378,Z5049,Z7737,Z378⟩,⟨Z1198,Z5788,Z1198,Z1198⟩,⟨Z1978,Z6556,Z1978,Z1978⟩,⟨Z2965,Z7099,Z2965,Z2965⟩⟩,⟨⟨Z652,Z5308,Z652,Z652⟩,⟨(R u96 Z1440 96),Z5958,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2150,(R Z6741 u105 105),Z2150,Z2150⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7414,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z5484,Z936,Z936⟩,⟨(R u32 Z1628 32),Z6130,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2360 48),Z6859,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3762,Z7504,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z287,Z4888,(R Z7620 u122 122),Z287⟩,⟨Z1126,Z5713,Z1126,Z1126⟩,⟨Z1871,Z6412,Z1871,Z1871⟩,⟨Z2774,(R Z7006 u122 122),Z2774,Z2774⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z5109,(R Z7769 u105 105),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u96 Z1236 96),Z5829,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2009,(R Z6601 u105 105),Z2009,Z2009⟩,⟨Z3066,Z7128,Z3066,Z3066⟩⟩,⟨⟨(R Z697 u10 10),Z5370,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u89 Z1497 89),(R Z6004 u105 105),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u75 Z2233 75),(R Z6790 u122 122),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3432,(R Z7432 u123 123),Z3432,Z3432⟩⟩,⟨⟨Z993,Z5529,Z993,Z993⟩,⟨(R u96 Z1652 96),(R Z6164 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2403 48),Z6889,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3875,(R Z7532 u105 105),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4733,(R Z7537 u123 123),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1003,Z5540,Z1003,Z1003⟩,⟨(R u96 Z1657 96),Z6300,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2408 48),Z6895,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z295 u66 66),Z4900,(R Z7627 u122 122),(R Z295 u66 66)⟩,⟨Z1131,Z5721,Z1131,Z1131⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6417,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R Z2782 u114 114) u117 117),Z7012,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5143,(R Z7774 u123 123),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1245 96),Z5834,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2016,Z6609,Z2016,Z2016⟩,⟨(R (R Z3099 u122 122) u123 123),Z7133,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨Z706,Z5376,Z706,Z706⟩,⟨Z1506,(R Z6020 u122 122),Z1506,Z1506⟩,⟨(R u48 Z2249 48),Z6797,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3439,Z7448,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4754,Z7557,(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1029,Z5571,Z1029,Z1029⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6322 u105 105),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2458 48),(R Z6944 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z331,Z4921,(R Z7657 u122 122),Z331⟩,⟨Z1152,Z5745,Z1152,Z1152⟩,⟨Z1932,Z6454,Z1932,Z1932⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7034 u122 122) u123 123),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5192,(R (R Z7801 u105 105) u123 123),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1338 89),Z5858,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2038 48),Z6676,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u61 Z3166 61),(R Z7152 u105 105),(R u61 Z3166 61),(R u61 Z3166 61)⟩⟩,⟨⟨Z764,Z5410,Z764,Z764⟩,⟨(R u96 Z1549 96),Z6063,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),(R Z6815 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3536,(R Z7466 u123 123),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4799,Z7589,(R Z193 u66 66)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5616,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1827,Z6353,Z1827,Z1827⟩,⟨(R u112 Z2484 112),(R Z6964 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z351,Z5007,(R Z7676 u123 123),Z351⟩,⟨Z1187,Z5773,Z1187,Z1187⟩,⟨Z1962,Z6476,Z1962,Z1962⟩,⟨Z2873,Z7086,Z2873,Z2873⟩⟩,⟨⟨Z622,Z5276,Z622,Z622⟩,⟨(R u75 Z1403 75),Z5895,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2074 112),Z6726,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3236,Z7401,Z3236,Z3236⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5459,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1599 96),Z6112,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R (R Z2342 u105 105) u125 125),Z6844,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3672,Z7491,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z267,Z4857,Z7607,Z267⟩,⟨Z1103,Z5686,Z1103,Z1103⟩,⟨Z1854,Z6380,Z1854,Z1854⟩,⟨(R (R Z2678 u114 114) u115 115),Z6993,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z386,Z5056,Z7744,Z386⟩,⟨(R u32 Z1209 32),Z5809,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1990,Z6572,Z1990,Z1990⟩,⟨Z3005,(R Z7104 u122 122),Z3005,Z3005⟩⟩,⟨⟨Z664,Z5330,Z664,Z664⟩,⟨(R u96 Z1451 96),Z5982,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2177 74),(R Z6746 u123 123),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3337,Z7419,Z3337,Z3337⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5501,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1639 32),Z6140,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2375 112),(R Z6865 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3828,(R Z7509 u122 122),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4740,Z7542,(R u65 Z126 65)⟩,⟨Z1015,Z5548,Z1015,Z1015⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6310,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2429 112),(R Z6899 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z300,Z4905,Z7644,Z300⟩,⟨Z1138,Z5727,Z1138,Z1138⟩,⟨Z1912,(R Z6423 u105 105),Z1912,Z1912⟩,⟨Z2787,(R Z7017 u105 105),Z2787,Z2787⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5156,(R (R Z7779 u105 105) u122 122),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u121 (R u89 Z1287 89) 121),Z5843,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨Z2020,(R Z6620 u122 122),Z2020,Z2020⟩,⟨(R u61 Z3108 61),(R Z7138 u105 105),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z721,Z5388,Z721,Z721⟩,⟨(R u32 Z1521 32),Z6042,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6801,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3455,Z7453,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z174,Z4768,(R Z7562 u123 123),Z174⟩,⟨Z1035,Z5578,Z1035,Z1035⟩,⟨Z1798,Z6328,Z1798,Z1798⟩,⟨(R u112 Z2472 112),Z6950,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z335,Z4926,Z7662,Z335⟩,⟨Z1161,Z5749,Z1161,Z1161⟩,⟨Z1941,Z6459,Z1941,Z1941⟩,⟨Z2840,Z7072,Z2840,Z2840⟩⟩,⟨⟨Z565,Z5211,Z7808,Z565⟩,⟨(R u74 Z1350 74),Z5862,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2045 48),(R Z6696 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3184,(R (R Z7156 u105 105) u123 123),Z3184,Z3184⟩⟩,⟨⟨Z774,Z5415,Z774,Z774⟩,⟨(R u96 Z1559 96),Z6067,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u61 Z2307 61),Z6821,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨Z3575,(R (R Z7471 u105 105) u122 122),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4808,Z7593,(R u65 Z227 65)⟩,⟨Z1082,Z5648,Z1082,Z1082⟩,⟨Z1833,Z6366,Z1833,Z1833⟩,⟨Z2645,(R Z6968 u122 122),Z2645,Z2645⟩⟩,⟨⟨Z356,Z5028,(R Z7682 u122 122),Z356⟩,⟨Z1191,Z5780,Z1191,Z1191⟩,⟨Z1969,(R Z6485 u123 123),Z1969,Z1969⟩,⟨Z2888,Z7090,Z2888,Z2888⟩⟩,⟨⟨(R u9 Z630 9),Z5287,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1420 32),Z5930,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u9 Z2090 9),Z6733,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3264,Z7405,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z909 u2 2) u50 50) u146 146),Z5469,(R (R (R Z909 u2 2) u50 50) u146 146),(R (R (R Z909 u2 2) u50 50) u146 146)⟩,⟨(R u96 Z1603 96),Z6116,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6850,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3708,Z7495,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4867,(R Z7612 u105 105),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1112,Z5701,Z1112,Z1112⟩,⟨Z1860,Z6388,Z1860,Z1860⟩,⟨Z2749,Z6997,Z2749,Z2749⟩⟩,⟨⟨Z398,Z5065,(R Z7749 u105 105),Z398⟩,⟨(R u32 Z1216 32),Z5814,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1995,Z6580,Z1995,Z1995⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7110,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z669 u73 73),Z5353,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1458 96),Z5994,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,Z6783,Z2192,Z2192⟩,⟨Z3393,Z7425,Z3393,Z3393⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5506,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1645 96),Z6145,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2385 112),Z6870,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3832,(R Z7524 u105 105),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4745,(R Z7547 u105 105),(R u65 Z130 65)⟩,⟨Z1019,Z5558,Z1019,Z1019⟩,⟨Z1749,Z6314,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6936,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z320,Z4910,Z7648,Z320⟩,⟨Z1143,Z5733,Z1143,Z1143⟩,⟨(R (R Z1922 u97 97) u117 117),Z6433,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2807,Z7022,Z2807,Z2807⟩⟩,⟨⟨(R u75 Z546 75),Z5181,(R Z7784 u122 122),(R u75 Z546 75)⟩,⟨Z1322,Z5849,Z1322,Z1322⟩,⟨Z2024,(R Z6640 u105 105),Z2024,Z2024⟩,⟨(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R Z7142 u122 122),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨(R Z745 u11 11),Z5396,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1531 32),Z6050,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6806,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3462,Z7457,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z184,Z4775,Z7570,Z184⟩,⟨Z1039,Z5583,Z1039,Z1039⟩,⟨(R (R Z1814 u97 97) u115 115),Z6336,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2476 112),Z6954,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z342,Z4930,(R Z7667 u105 105),Z342⟩,⟨Z1173,Z5757,Z1173,Z1173⟩,⟨Z1950,Z6464,Z1950,Z1950⟩,⟨Z2861,Z7076,Z2861,Z2861⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5242,(R Z7819 u105 105),(R u75 (R u74 Z593 74) 75)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5866,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2058 112),Z6717,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7161 u123 123),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5423,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1574 32),(R Z6075 u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u61 Z2311 61),Z6825,(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3617,(R Z7476 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4817,(R Z7598 u105 105),(R u65 Z237 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5658,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1844,Z6371,Z1844,Z1844⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6974,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z372,Z5040,(R Z7734 u105 105),Z372⟩,⟨Z1195,Z5785,Z1195,Z1195⟩,⟨Z1974,(R Z6544 u105 105),Z1974,Z1974⟩,⟨Z2958,Z7095,Z2958,Z2958⟩⟩,⟨⟨Z646,Z5304,Z646,Z646⟩,⟨(R u32 Z1430 32),(R Z5946 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2139,Z6738,Z2139,Z2139⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7409 u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5478,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1607 96),Z6122,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2351 48),(R Z6856 u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3759,(R Z7499 u123 123),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z281,Z4877,(R (R Z7616 u105 105) u123 123),Z281⟩,⟨Z1121,Z5706,Z1121,Z1121⟩,⟨Z1868,Z6402,Z1868,Z1868⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),Z7003,(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z404,Z5101,(R Z7757 u123 123),Z404⟩,⟨(R u96 Z1229 96),Z5826,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z6588,Z2002,Z2002⟩,⟨Z3052,Z7114,Z3052,Z3052⟩⟩,⟨⟨(R Z692 u10 10),Z5363,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u61 Z1481 61),(R Z6001 u105 105),(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨Z2203,Z6787,Z2203,Z2203⟩,⟨Z3401,Z7429,Z3401,Z3401⟩⟩,⟨⟨Z990,Z5519,Z990,Z990⟩,⟨(R u96 Z1649 96),Z6153,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2389 112),Z6886,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3862,(R Z7528 u122 122),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4749,Z7552,Z160⟩,⟨Z1024,Z5564,Z1024,Z1024⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6318,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2437 112),Z6940,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4915,(R Z7653 u105 105),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1147,Z5741,Z1147,Z1147⟩,⟨Z1927,(R Z6440 u122 122),Z1927,Z1927⟩,⟨Z2821,(R Z7028 u122 122),Z2821,Z2821⟩⟩,⟨⟨(R u75 Z556 75),Z5186,(R Z7797 u105 105),(R u75 Z556 75)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5854,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2028,Z6657,Z2028,Z2028⟩,⟨Z3158,Z7147,Z3158,Z3158⟩⟩,⟨⟨(R Z749 u11 11),Z5405,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1535 32),Z6055,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),(R Z6811 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3515,Z7462,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4783,Z7574,(R Z188 u66 66)⟩,⟨Z1044,Z5597,Z1044,Z1044⟩,⟨Z1819,(R Z6342 u123 123),Z1819,Z1819⟩,⟨(R u112 Z2480 112),Z6959,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z347,Z4934,(R (R Z7671 u105 105) u123 123),Z347⟩,⟨Z1181,Z5764,Z1181,Z1181⟩,⟨Z1956,(R Z6468 u105 105),Z1956,Z1956⟩,⟨Z2866,(R Z7080 u123 123),Z2866,Z2866⟩⟩,⟨⟨(R u74 Z606 74),Z5266,(R (R Z7824 u105 105) u122 122),(R u74 Z606 74)⟩,⟨(R u75 Z1394 75),Z5870,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u112 Z2067 112),Z6722,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u61 Z3223 61),(R Z7168 u123 123),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5430,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1579 32),Z6088,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u61 Z2315 61),Z6840,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3654,(R Z7483 u122 122),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z247,Z4848,(R Z7602 u122 122),Z247⟩,⟨Z1099,Z5669,Z1099,Z1099⟩,⟨Z1848,(R Z6375 u105 105),Z1848,Z1848⟩,⟨Z2673,Z6978,Z2673,Z2673⟩⟩,⟨⟨Z379,Z5050,(R Z7739 u123 123),Z379⟩,⟨Z1199,Z5792,Z1199,Z1199⟩,⟨Z1981,(R Z6560 u122 122),Z1981,Z1981⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7100 u105 105),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z653,Z5309,Z653,Z653⟩,⟨(R u96 Z1444 96),Z5970,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2153,Z6742,Z2153,Z2153⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7415,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z941,Z5486,Z941,Z941⟩,⟨(R u32 Z1629 32),Z6131,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2361 48),(R Z6860 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3763,(R Z7505 u105 105),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z288,Z4892,(R Z7621 u123 123),Z288⟩,⟨Z1127,Z5714,Z1127,Z1127⟩,⟨Z1873,Z6413,Z1873,Z1873⟩,⟨Z2775,(R Z7007 u123 123),Z2775,Z2775⟩⟩,⟨⟨(R u74 Z497 74),Z5133,Z7770,(R u74 Z497 74)⟩,⟨(R u96 Z1238 96),Z5830,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,(R Z6603 u105 105),Z2010,Z2010⟩,⟨Z3067,Z7129,Z3067,Z3067⟩⟩,⟨⟨(R u74 Z702 74),Z5371,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u89 Z1498 89),Z6008,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6791 u123 123),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3433,Z7444,Z3433,Z3433⟩⟩,⟨⟨Z995,Z5531,Z995,Z995⟩,⟨(R u96 Z1653 96),Z6293,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2404 48),Z6891,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3876,Z7533,Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42075 ok42075)
