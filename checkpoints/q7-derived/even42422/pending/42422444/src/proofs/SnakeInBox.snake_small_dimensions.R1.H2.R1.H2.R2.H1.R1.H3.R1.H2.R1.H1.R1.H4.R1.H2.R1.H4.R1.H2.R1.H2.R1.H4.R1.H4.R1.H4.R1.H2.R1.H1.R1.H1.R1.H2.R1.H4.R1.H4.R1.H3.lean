import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s39502 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3285391) (lf 2113540) (lf 2113540)) (node (lf 33538661834789) (lf 9372062974519473537064) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 141304023105618) (lf 16174948497) (lf 16174948497)) (node (lf 16175145169) (lf 8560036930209727168534) (lf 16175145169) (lf 16175145169))) (node (node (lf 116560313417880) (lf 8043537100045640073232) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639529) (lf 9371864823832450269238) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 7231925392399170682888) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440393833) (lf 1098987168514752538) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 8043492070646436053020) (lf 1319069) (lf 1319069)) (node (lf 9371806279240076607646) (lf 97867339808780) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353181) (lf 945846087204503564) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 9002902911963730853926) (lf 3449251) (lf 3449251))) (node (node (lf 8560118009301034123400) (lf 9150404802561591132190) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 801730902282879012) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892519) (lf 945846087204503566) (lf 1892519) (lf 1892519)) (node (lf 3277107) (lf 9076897090125446414440) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098951421956) (lf 3309943) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12416622757) (lf 7822320301741961707564) (lf 12416622757) (lf 12416622757)) (node (lf 51132995625029) (lf 1044909887320064008) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528305913909) (lf 1126007669049032726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117659959230615) (lf 9150566924451595370512) (lf 117659959230615) (lf 117659959230615)) (node (lf 12685107379) (lf 8043708259921224646714) (lf 12685107379) (lf 12685107379)) (node (lf 5973385241) (lf 9076689871766028861448) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 7748380198661611896868) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125355869667493) (lf 6862999529118679597084) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548465) (lf 17249026060) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 1044932977064558604) (lf 14967038111) (lf 14967038111)) (node (lf 3408145) (lf 9002893911361545863218) (lf 3408145) (lf 3408145))) (node (node (lf 11879686309) (lf 8043699237328807100446) (lf 11879686309) (lf 11879686309)) (node (lf 128106595131529) (lf 1157522971909570598) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 1044932977064558606) (lf 136904835899593) (lf 136904835899593)) (lf 3522881))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 93694038668630720082395158) (lf 7600959373956556062766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 6124994647185017716744) (lf 14832804037) (lf 14832804037)) (node (lf 134705544077493) (lf 747687700647411738) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50031738740763) (lf 8043537104443686584344) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107757) (lf 134151224172660) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 97859890429964) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549853) (lf 9076680879959936892964) (lf 16980549853) (lf 16980549853))) (node (node (lf 22542605918217) (lf 9297996768450533867548) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459212463857246212) (lf 88520752578582) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827025) (lf 1098993765584617484) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 1126034059207540786) (lf 3244315) (lf 3244315))) (node (node (lf 3288719401) (lf 8043591156435308150824) (lf 3288719401) (lf 3288719401)) (node (lf 5436448781) (lf 891810587452260385) (lf 5436448781) (lf 5436448781)) (node (lf 16980517069) (lf 1098993765584617486) (lf 16980517069) (lf 16980517069)) (lf 3490121))) (node (node (node (lf 26939175837705) (lf 6862891436130552741904) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802505322647) (lf 9371864822732938641460) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 6567779555349635563528) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538359) (lf 137450093854746) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696870927) (lf 7896044216647034552344) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 1157552656710696968) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 1107967979624251404) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 1126035157779660836) (lf 1056889) (lf 1056889))) (node (node (lf 128104447402149) (lf 7895963155152276619294) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007486189767) (lf 97867339808794) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908965) (lf 1098960780235292686) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 1126035159927144516) (lf 3227943) (lf 3227943))) (node (node (lf 16174686353) (lf 7600977385056530694184) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1107993268392067105) (lf 5436465225) (lf 5436465225)) (node (lf 16174932143) (lf 1098960780235325462) (lf 16174932143) (lf 16174932143)) (lf 3424597)))) (node (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 64325524299813) (lf 9371756731943835041836) (lf 64325524299813) (lf 64325524299813)) (node (lf 185823237144659) (lf 1108019656671526945) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846332147) (lf 7231925400095752077334) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447000599) (lf 6863008529720864587792) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 9150548930943806783542) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 9002812823478508863496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 1098993765584617498) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29140078370853) (lf 9371657643955939688476) (lf 29140078370853) (lf 29140078370853)) (node (lf 499769) (lf 108862456250380) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 137449959620620) (lf 8523604059) (lf 8523604059)) (node (lf 3178761) (lf 9002956955159259398182) (lf 3178761) (lf 3178761))) (node (node (lf 1532077) (lf 7822257243650597011486) (lf 1532077) (lf 1532077)) (node (lf 119310502125765) (lf 945846087204503585) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 137449959620622) (lf 1908841) (lf 1908841)) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 16443220149) (lf 7822338316140471222316) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045637) (lf 675614712372772872) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675405039931916340) (lf 9076689879462610255894) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10330573028833030774806) (lf 6862891440528599253016) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001528610995) (lf 9371909862027747311674) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 9076743914961557405704) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513274) (lf 1125991177313894436) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 30239724216359) (lf 7896026204447548293148) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515681) (lf 90170758299662) (lf 1515681) (lf 1515681)) (node (lf 9371950412022486253726) (lf 891820483057057804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522833) (lf 8560181060790966075442) (lf 3522833) (lf 3522833))) (node (node (lf 34637770711055) (lf 8043744273325080887326) (lf 34637770711055) (lf 34637770711055)) (node (lf 7969930299079227113608) (lf 945847192018108454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 891820483057057806) (lf 136905372803241) (lf 136905372803241)) (lf 3227973))) (node (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 7527091336166825705524) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 9076473698983914684424) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150688575524852891828) (lf 945846087204503578) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1270064576834289691) (lf 7895981166252251250712) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107357) (lf 88519812956168) (lf 12685107357) (lf 12685107357)) (node (lf 12765570287955625000986) (lf 127550328258572) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 1720445434923499582) (lf 9002902910864219226148) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 31338833174537) (lf 8043699236229295472668) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026937276964864197) (lf 1157522970835828758) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810641) (lf 1108013059601661964) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 9002902928456405270596) (lf 3440925) (lf 3440925))) (node (node (lf 3288702993) (lf 7379517376979811090472) (lf 3288702993) (lf 3288702993)) (node (lf 14027432133) (lf 945853789087875122) (lf 14027432133) (lf 14027432133)) (node (lf 16980418733) (lf 1108013059601661966) (lf 16980418733) (lf 16980418733)) (lf 3244363))) (node (node (node (lf 82209907429036952849055752) (lf 6346391609265000529936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651925142) (lf 9371909858729212428340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 8560027915313891016712) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775440055) (lf 1044932977064558618) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 86441664369572614550798350) (lf 7896107267041817853976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 141304022499336) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 97859890528268) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 8560090982201348735014) (lf 2105593) (lf 2105593))) (node (node (lf 128104447402121) (lf 7527046288075924013086) (lf 128104447402121) (lf 128104447402121)) (node (lf 126457663258823) (lf 115459526115354) (lf 126457663258823) (lf 126457663258823)) (node (lf 2007269) (lf 91262015455246) (lf 2007269) (lf 2007269)) (node (lf 3408169) (lf 9003056051943247773766) (lf 3408169) (lf 3408169))) (node (node (lf 168229171789875) (lf 9150503887250951602216) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965257) (lf 945864782056669254) (lf 7583965257) (lf 7583965257)) (node (lf 139654084739278) (lf 6567779563046216957974) (lf 139654084739278) (lf 139654084739278)) (lf 3375457)))) (node (node (node (node (lf 13745036271621) (lf 3195253) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716973740197) (lf 7822239236948668891180) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361377491) (lf 74767730311176) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 9002812831175090257942) (lf 16577880275) (lf 16577880275))) (node (node (lf 1252047979033067543) (lf 9150404794865009737744) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 9371927874227233570870) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 7748515291257270468616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 1108013059601661978) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1315079681179164676) (lf 8043537106642709839900) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1056817) (lf 127550328414220) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 945847186716147724) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 9076843010646034153510) (lf 3178765) (lf 3178765))) (node (node (lf 26941055082509) (lf 9150422816960100646942) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1157552658589745188) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621361844068098088) (lf 945847186716147726) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506491))) (node (node (node (lf 109962438312073) (lf 3219847) (lf 109962438312073) (lf 109962438312073)) (node (lf 31339772796967) (lf 9371864818334892130348) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 882780298318823432) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576181) (lf 9076743922658138800150) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416393367) (lf 6862900447727854010392) (lf 12416393367) (lf 12416393367)) (node (lf 4094124085) (lf 9371927876426256826426) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1126027459319103496) (lf 14564368585) (lf 14564368585)) (node (lf 2072701) (lf 8560090981101837107236) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 9297978754052024352796) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 141299189956622) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 1107993268392067084) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 8560235103986494619698) (lf 3326231) (lf 3326231))) (node (node (lf 11879702695) (lf 9371927861033094037534) (lf 11879702695) (lf 11879702695)) (node (lf 8560262142083443753096) (lf 1044926381672955942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 1107993268392067086) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162439))) (node (node (node (lf 1215997190170869775) (lf 6198790635077291409424) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 105015642841255) (lf 7896044232040197341236) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641470535) (lf 801715503818293256) (lf 52232641470535) (lf 52232641470535)) (node (lf 66528440148023) (lf 137449959620634) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478164998020239958042) (lf 7527082313574408159256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091061) (lf 747686057956655112) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 738672804676943884) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578889919) (lf 9002956954059747770404) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 57727649128485) (lf 8043744272225569259548) (lf 57727649128485) (lf 57727649128485)) (node (lf 125358554316997) (lf 1044923634303172630) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777825) (lf 137455463219212) (lf 1777825) (lf 1777825)) (node (lf 3490079) (lf 9002956971651933814852) (lf 3490079) (lf 3490079))) (node (node (lf 11879702701) (lf 8043618178033072422952) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 1107983372787269665) (lf 6375989319) (lf 6375989319)) (node (lf 138554573095084) (lf 137455463219214) (lf 138554573095084) (lf 138554573095084)) (lf 3359055))) (node (node (node (lf 114361021759633) (lf 7526983229984559317008) (lf 114361021759633) (lf 114361021759633)) (node (lf 1515577) (lf 7822257256844736544822) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 6567788562548890320904) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 891820483057057818) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 999903581619609750) (lf 6346391615862070296604) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325087) (lf 90162369667084) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 127550328356876) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 128105521160357) (lf 7527055295275178770462) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453701) (lf 135250735710234) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 127550328356878) (lf 16443547813) (lf 16443547813)) (node (lf 3457325) (lf 1126034060549718086) (lf 3457325) (lf 3457325))) (node (node (lf 133603213631667) (lf 8043735271623384268840) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 137452242083910) (lf 14027448521) (lf 14027448521)) (node (lf 139653413453998) (lf 8560027923010472411158) (lf 139653413453998) (lf 139653413453998)) (lf 3490145)))) (node (node (node (node (lf 22541666230281) (lf 3162487) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685058227) (lf 7379535393577343860780) (lf 12685058227) (lf 12685058227)) (node (lf 133055538430163) (lf 801715503818178568) (lf 133055538430163) (lf 133055538430163)) (node (lf 16309182643) (lf 7748515298953851863062) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782210711) (lf 8043681215233716191248) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 1126007668109508616) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140467) (lf 137455463219226) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 125906229469349) (lf 8043555121041219354652) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564849) (lf 134151224066060) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 137450093854732) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 1126035157913878566) (lf 3211535) (lf 3211535))) (node (node (lf 1450157) (lf 7896107270340352737310) (lf 1450157) (lf 1450157)) (node (lf 128107132035269) (lf 137449960644644) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 137450093854734) (lf 136904835915977) (lf 136904835915977)) (lf 3408193))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 8043744281021662281772) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 1098953083653832712) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 1126027460258627606) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7969822190145161576584) (lf 6715371531134182948888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074925) (lf 9150539935839179931724) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 82464848592908) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 7305793448880598712356) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 126456052433063) (lf 7822257242551085383708) (lf 126456052433063) (lf 126456052433063)) (node (lf 46734143692805) (lf 115459526115342) (lf 46734143692805) (lf 46734143692805)) (node (lf 663585) (lf 1098987168514752524) (lf 663585) (lf 663585)) (node (lf 3473689) (lf 9003056040948131495986) (lf 3473689) (lf 3473689))) (node (node (lf 1433767) (lf 9150359772062875484200) (lf 1433767) (lf 1433767)) (node (lf 745551) (lf 1107976778603741222) (lf 745551) (lf 745551)) (node (lf 9150666052578913616040) (lf 1098987168514752526) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293511))) (node (node (node (lf 1187857) (lf 8043465042451602014224) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 8855337974269622157364) (lf 135801968418983) (lf 135801968418983)) (node (lf 47834326425623) (lf 1098953083653931016) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684412239320891446) (lf 945847186716147738) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1302559) (lf 7822239225953552613400) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 891801246032773128) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 891795194289242124) (lf 1810525) (lf 1810525)) (node (lf 17114783935) (lf 9076843009546522525732) (lf 17114783935) (lf 17114783935))) (node (node (lf 89464347826477860678565896) (lf 9371927859933582409756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 179225630408775) (lf 1157560354231730198) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892581) (lf 882787994900283406) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 9076843027138708570180) (lf 3309861) (lf 3309861))) (node (node (lf 11879686289) (lf 7896107275837910876200) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 891820489163980868) (lf 14027448519) (lf 14027448519)) (node (lf 16175128783) (lf 882787994900316182) (lf 16175128783) (lf 16175128783)) (lf 3277139))) (node (node (node (lf 12080873624) (lf 9371657637358869921808) (lf 12080873624) (lf 12080873624)) (node (lf 3825639465) (lf 7896107283534492270646) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 8560036922513145774088) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 1107993268392067098) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 7379409283991684235292) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 91270269943820) (lf 17114325175) (lf 17114325175)) (node (lf 16980353237) (lf 747687700647411724) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 9076680881059448520742) (lf 3293443) (lf 3293443))) (node (node (lf 6789194545579406164104) (lf 7527091324072197799966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 747687708901818404) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 747687700647411726) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 1126027464285159506) (lf 3457327) (lf 3457327))) (node (node (lf 133053390700723) (lf 9371909852132142661672) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948557) (lf 1108000967859552338) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161131920359472) (lf 6567788570245471715350) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3211625))))) (node (node (node (node (node (lf 872488965) (lf 3375473) (lf 872488965) (lf 872488965)) (node (lf 64325524299827) (lf 7379508371979579588652) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 137454523580449) (lf 1728595) (lf 1728595)) (node (lf 16175145169) (lf 9002758787979561713686) (lf 16175145169) (lf 16175145169))) (node (node (lf 1237015) (lf 9150341744470226436112) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9150512902146787754038) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068439) (lf 7305712368694143107080) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393817) (lf 1107994367903711258) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319065) (lf 8855148809891132719132) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 97865192325132) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1044925280483049484) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 9076689888258703278118) (lf 3482023) (lf 3482023))) (node (node (lf 8560118009301034107016) (lf 7379535385880762466334) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877768) (lf 882795697723179044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577781959) (lf 1044925280483049486) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 1126034062831419496) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205143287027277828) (lf 3342711) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16443187381) (lf 7896107278036934131756) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045651) (lf 1098953083653816328) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329169461) (lf 7748524306153106620438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117659959279767) (lf 5829873772398985314328) (lf 117659959279767) (lf 117659959279767)) (node (lf 138001394393267) (lf 8043735281518988918842) (lf 138001394393267) (lf 138001394393267)) (node (lf 8120901705) (lf 1126008767621152776) (lf 8120901705) (lf 8120901705)) (node (lf 140204578857147) (lf 8560036937906308562980) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 125356406538405) (lf 8043591149838238384156) (lf 125356406538405) (lf 125356406538405)) (node (lf 1548449) (lf 88520752545806) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 1098976173398310924) (lf 17114587343) (lf 17114587343)) (node (lf 3440913) (lf 9076680887656518287410) (lf 3440913) (lf 3440913))) (node (node (lf 12684992677) (lf 9150503881753393463326) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035209) (lf 882796797234806822) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 1098976173398310926) (lf 136904835899561) (lf 136904835899561)) (lf 3547567))) (node (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 93696104730989123407855638) (lf 8043708253324154880046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 6567716504954852261896) (lf 16443416773) (lf 16443416773)) (node (lf 9298276040563618513108) (lf 801730896981164058) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1270046982769180699) (lf 9371702677753190219800) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107741) (lf 16778535041) (lf 8389107741) (lf 8389107741)) (node (lf 6376087635) (lf 107756703039500) (lf 6376087635) (lf 6376087635)) (node (lf 16980353213) (lf 1126007669988556836) (lf 16980353213) (lf 16980353213))) (node (node (lf 57727112241189) (lf 9371783744745506291740) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 738678859641421846) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105567) (lf 1108000964973576204) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 1126035158719184946) (lf 3277083) (lf 3277083))) (node (node (lf 3288719377) (lf 9150395800859894513704) (lf 3288719377) (lf 3288719377)) (node (lf 6241755205) (lf 891810593559330866) (lf 6241755205) (lf 6241755205)) (node (lf 16980517037) (lf 1108000964973576206) (lf 16980517037) (lf 16980517037)) (lf 3539273))) (node (node (node (lf 44533509398537) (lf 7600761199080276983824) (lf 44533509398537) (lf 44533509398537)) (node (lf 135801968320663) (lf 8043708256622689763380) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7231862342004387381256) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672231) (lf 882803388063301658) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882915343) (lf 8043618169236979400728) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 1098966828892192776) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 137449019981836) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 7231925408891845099558) (lf 1056881) (lf 1056881))) (node (node (lf 97318121824393) (lf 8043537107742221467678) (lf 97318121824393) (lf 97318121824393)) (node (lf 127008023060679) (lf 141299189956634) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1107967979624251406) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 8560235114981610897478) (lf 3260711) (lf 3260711))) (node (node (lf 1466419) (lf 7822338313941447966760) (lf 1466419) (lf 1466419)) (node (lf 5436465169) (lf 137452108128324) (lf 5436465169) (lf 5436465169)) (node (lf 17114652879) (lf 1107967979624284182) (lf 17114652879) (lf 17114652879)) (lf 3359063)))) (node (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 11363464596172608782372) (lf 6863008545114027376684) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 185823505580115) (lf 1108019657409740916) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662547) (lf 7305712376390724501526) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 7527091316375616405520) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 9371909859828724056118) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 9076599799773481287688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 1108000964973576218) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29139809902597) (lf 6862945485923151052828) (lf 29139809902597) (lf 29139809902597)) (node (lf 499761) (lf 108860308766732) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 801731996492808204) (lf 6376087583) (lf 6376087583)) (node (lf 3211529) (lf 9076743931454231822374) (lf 3211529) (lf 3211529))) (node (node (lf 1532079) (lf 7896044219945569435678) (lf 1532079) (lf 1532079)) (node (lf 128106595147973) (lf 945846092506480676) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 801731996492808206) (lf 66528037642281) (lf 66528037642281)) (lf 3473717))) (node (node (node (lf 92369178460297) (lf 3506553) (lf 92369178460297) (lf 92369178460297)) (node (lf 16443154597) (lf 7896125292435443646508) (lf 16443154597) (lf 16443154597)) (node (lf 12544200349672429731908) (lf 738665108095483912) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1675407238955171892) (lf 1126008768560676886) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 84628054252200188107210760) (lf 7895909108658213191704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 8855419042361449857082) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 1126015364691017736) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663316666) (lf 7231925407792333471780) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 161631296618535) (lf 8043600157037493141532) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105529) (lf 90168610816014) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 945863679390810124) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 9002902918560800620594) (lf 3211543) (lf 3211543))) (node (node (lf 1360121175547961382) (lf 8855419026968287068190) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 8560226109437932765320) (lf 945847189870624806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 945863679390810126) (lf 132506789159081) (lf 132506789159081)) (lf 3260741))) (node (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107859607) (lf 7600878312461798129716) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254343) (lf 1125982379341692936) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298262528114529304756) (lf 1044925280483049498) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1286173) (lf 6715425574329711493144) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 725162012505718792) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 134148203331596) (lf 138003542139091) (lf 138003542139091)) (node (lf 1720445434923302974) (lf 9076689887159191650340) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 57728185999399) (lf 9150503880653881835548) (lf 57728185999399) (lf 57728185999399)) (node (lf 116561924391109) (lf 882794047717539862) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105565) (lf 137454523580428) (lf 2105565) (lf 2105565)) (node (lf 3473693) (lf 9076689904751377694788) (lf 3473693) (lf 3473693))) (node (node (lf 7583703085) (lf 7896026211044618059816) (lf 7583703085) (lf 7583703085)) (node (lf 14832738501) (lf 945853786940391474) (lf 14832738501) (lf 14832738501)) (node (lf 15369609389) (lf 137454523580430) (lf 15369609389) (lf 15369609389)) (lf 3293515))) (node (node (node (lf 114910844559497) (lf 6715326490739862650896) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076626847213796245654) (lf 9371927873127721943092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 9002749773083725561864) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775308983) (lf 1098976173398310938) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550765582) (lf 8043681219631762702360) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 10804641804) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 107756703137804) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 9002812839971183280166) (lf 2105585) (lf 2105585))) (node (node (lf 97318121808009) (lf 8043555122140730982430) (lf 97318121808009) (lf 97318121808009)) (node (lf 126458200129735) (lf 141301337702426) (lf 126458200129735) (lf 126458200129735)) (node (lf 1876165) (lf 97859890528270) (lf 1876165) (lf 1876165)) (node (lf 3424553) (lf 9076843028238220197958) (lf 3424553) (lf 3424553))) (node (node (lf 168229171806259) (lf 9371864816135868874792) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436416017) (lf 1044943976006484038) (lf 5436416017) (lf 5436416017)) (node (lf 139654084739246) (lf 7231862349700968775702) (lf 139654084739246) (lf 139654084739246)) (lf 3408225)))) (node (node (node (node (lf 40133315338245) (lf 3277173) (lf 40133315338245) (lf 40133315338245)) (node (lf 12416622771) (lf 8043600165833586163756) (lf 12416622771) (lf 12416622771)) (node (lf 1089990970954121427) (lf 675614712372756488) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577880243) (lf 9076599807470062682134) (lf 16577880243) (lf 16577880243))) (node (node (lf 1252047979033116695) (lf 8043618164838932889616) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416524441) (lf 7896107285733515526202) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 8560172030501967134728) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 137454523580442) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447600132) (lf 9150341751067296202780) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 96718788214909369626001440) (lf 127554154201100) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 1044926379994693644) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 1126027461332369446) (lf 3244301) (lf 3244301))) (node (node (lf 33538124849165) (lf 9297996769550045495326) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107668906183) (lf 1098968479837356068) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621357445551554600) (lf 1044926379994693646) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522875))) (node (node (node (lf 900812294652559497) (lf 3375485) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 31339772698647) (lf 7896161321232462676012) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368595) (lf 891787497707782152) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 1126015365630541846) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14563877015) (lf 7379409281792660979736) (lf 14563877015) (lf 14563877015)) (node (lf 4094124077) (lf 9150503904843137646664) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9076897037348888281096) (lf 16711885013) (lf 16711885013)) (node (lf 1711438235534524508) (lf 9002812838871671652388) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 127005875314855) (lf 7379535384781250838556) (lf 127005875314855) (lf 127005875314855)) (node (lf 9445588753034933305504) (lf 107762944606222) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761889) (lf 137452107366412) (lf 761889) (lf 761889)) (node (lf 3375385) (lf 9002956961756329164850) (lf 3375385) (lf 3375385))) (node (node (lf 1450159) (lf 7527046293573482151976) (lf 1450159) (lf 1450159)) (node (lf 6107553869) (lf 1157552658723962918) (lf 6107553869) (lf 6107553869)) (node (lf 8855486620552901755048) (lf 137452107366414) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211591))) (node (node (node (lf 1216014782356914191) (lf 6715299469142098378768) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 105015642841239) (lf 8043618184630142189620) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907539) (lf 882780298318921736) (lf 65427317907539) (lf 65427317907539)) (node (lf 69826975031351) (lf 801731996492808218) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10478164998020239958028) (lf 7822230218754297856024) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12684992669) (lf 1157516372826439688) (lf 12684992669) (lf 12684992669)) (node (lf 137453853442267) (lf 747680004065902604) (lf 137453853442267) (lf 137453853442267)) (node (lf 17114816735) (lf 9076743930354720194596) (lf 17114816735) (lf 17114816735))) (node (node (lf 31338833158153) (lf 8855419025868775440412) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1157552657650221078) (lf 1630279) (lf 1630279)) (node (lf 2105553) (lf 738672804676943886) (lf 2105553) (lf 2105553)) (node (lf 3178789) (lf 9076743947946906239044) (lf 3178789) (lf 3178789))) (node (node (lf 11879702697) (lf 7527172394363048755240) (lf 11879702697) (lf 11879702697)) (node (lf 5302181903) (lf 1107983375673507890) (lf 5302181903) (lf 5302181903)) (node (lf 131956697825452) (lf 738672804676976662) (lf 131956697825452) (lf 131956697825452)) (lf 3162451))) (node (node (node (lf 936845490254913672) (lf 7600770206279531741200) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3825655861) (lf 7896044233139708969014) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 7231871349203642138632) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968363734) (lf 945863679390810138) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 122058542678175) (lf 6420178592157042720796) (lf 122058542678175) (lf 122058542678175)) (node (lf 17114325179) (lf 90170758299660) (lf 17114325179) (lf 17114325179)) (node (lf 16980353243) (lf 134148203429900) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 7748515307749944885286) (lf 3219847) (lf 3219847))) (node (node (lf 128104447385737) (lf 8043564129339985739806) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964805) (lf 16777486362) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 134148203429902) (lf 15369543845) (lf 15369543845)) (node (lf 3506477) (lf 1126035160061362246) (lf 3506477) (lf 3506477))) (node (node (lf 102266796671155) (lf 9150539916047970631720) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 1044950573076250706) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 9002749780780306956310) (lf 1974385) (lf 1974385)) (lf 3514795)))) (node (node (node (node (lf 40133852274697) (lf 3211639) (lf 40133852274697) (lf 40133852274697)) (node (lf 134702859460787) (lf 7527109346167288709164) (lf 134702859460787) (lf 134702859460787)) (node (lf 133055538446547) (lf 882780298318807048) (lf 133055538446547) (lf 133055538446547)) (node (lf 9224480056519836713138) (lf 8560172038198548529174) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100066162573463) (lf 7822338300747308433424) (lf 100066162573463) (lf 100066162573463)) (node (lf 33539064487963) (lf 7896125300132025040954) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401625) (lf 7748524298456525225992) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 6567788577942053109796) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125906229502117) (lf 9297933718055750565916) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564833) (lf 134149076582412) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 882803388063301644) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 7305793456577180106802) (lf 3244303) (lf 3244303))) (node (node (lf 12684992677) (lf 8043681222930297585694) (lf 12684992677) (lf 12684992677)) (node (lf 114912455598217) (lf 137449960382500) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915945) (lf 882803388063301646) (lf 136904835915945) (lf 136904835915945)) (lf 3440961))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 9371909854331165917228) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916741) (lf 1107960283042791432) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 9076897045045469675542) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 32437673631771) (lf 6862945483724127797272) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074909) (lf 9372062994310682837068) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 1744945164) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 7748515306650433257508) (lf 16980599029) (lf 16980599029))) (node (node (lf 1384489) (lf 8043618171436002656284) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 135250735710222) (lf 46734412128261) (lf 46734412128261)) (node (lf 106390194915959185433296928) (lf 1107994367903711244) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 9076843017243103920178) (lf 3490073) (lf 3490073))) (node (node (lf 1564847) (lf 7527055300772736909352) (lf 1564847) (lf 1564847)) (node (lf 181425459019852) (lf 137450094862374) (lf 181425459019852) (lf 181425459019852)) (node (lf 16980517093) (lf 1107994367903711246) (lf 16980517093) (lf 16980517093)) (lf 3342663))) (node (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968418967) (lf 9150485879449511854132) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 1107960283042889736) (lf 65426781003799) (lf 65426781003799)) (node (lf 1684415537855774774) (lf 1044926379994693658) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 17044242358287) (lf 7896026202248525037592) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 945844441561317384) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 945838390622994444) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 1126027461198151716) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121824421) (lf 6715371534432717832222) (lf 97318121824421) (lf 97318121824421)) (node (lf 179226167279687) (lf 137449759227926) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990885) (lf 891795194289242126) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 1126027463345635396) (lf 3326245) (lf 3326245))) (node (node (lf 16174686381) (lf 8043681228427855724584) (lf 16174686381) (lf 16174686381)) (node (lf 14966972615) (lf 945863684692525124) (lf 14966972615) (lf 14966972615)) (node (lf 16175128751) (lf 891795194289274902) (lf 16175128751) (lf 16175128751)) (lf 3293523))) (node (node (node (lf 14228357272) (lf 6862945479326081286160) (lf 14228357272) (lf 14228357272)) (node (lf 3825639449) (lf 8043681236124437119030) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 9002758780282980319240) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957162926262) (lf 137452107366426) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 7526983236581629083676) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 91268122460172) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 801730896981164044) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 1126007670122774566) (lf 3318163) (lf 3318163))) (node (node (lf 8560118009301034123428) (lf 7600878300367170224158) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 1157516374705487908) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 801730896981164046) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 9076897078030818508882) (lf 3162419) (lf 3162419))) (node (node (lf 1482805) (lf 9150566937645734903848) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157560358258262098) (lf 14027432081) (lf 14027432081)) (node (lf 1974505) (lf 7231871356900223533078) (lf 1974505) (lf 1974505)) (lf 3260777))))) (node (node (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 7527082324569524437036) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618231379) (lf 137454523785320) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175145137) (lf 9076545764274534137878) (lf 16175145137) (lf 16175145137))) (node (node (lf 30238650343447) (lf 7379481334988652527632) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 9371900852629469298742) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 7748434226463977652232) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440295513) (lf 137452241600538) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 9150296715071022415900) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 107762944606220) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 1098968476816801804) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1126008769634418726) (lf 3514795) (lf 3514795))) (node (node (lf 12550791341) (lf 7527109338470707314718) (lf 12550791341) (lf 12550791341)) (node (lf 99135754527527676485861384) (lf 891802890870751265) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 1098968476816801806) (lf 16577781927) (lf 16577781927)) (node (lf 3326259) (lf 1126035162343063656) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152083120300036) (lf 3408249) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12685058213) (lf 8043681230626878980140) (lf 12685058213) (lf 12685058213)) (node (lf 64327135158341) (lf 1107960283042775048) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768852) (lf 8560181045397803286550) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1253401) (lf 6198808653873847435288) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 9371900854828492554298) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 8560235080896750436360) (lf 5973286937) (lf 5973286937)) (node (lf 140204578660539) (lf 9002758795676143108132) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125356406571173) (lf 6863008536317934354460) (lf 125356406571173) (lf 125356406571173)) (node (lf 2105533) (lf 10804740110) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 1107983372787269644) (lf 14966972575) (lf 14966972575)) (node (lf 3457297) (lf 1126007670928080946) (lf 3457297) (lf 3457297))) (node (node (lf 1433647) (lf 8043708244528061857822) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 1157532867514368038) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 1107983372787269646) (lf 128108474212521) (lf 128108474212521)) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101717107957927) (lf 6863008549512073887796) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 7231799291609604079624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618513076) (lf 882795691481792538) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1270064574955225115) (lf 6715389545532692463640) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107381) (lf 88519812939784) (lf 12685107381) (lf 12685107381)) (node (lf 6376087579) (lf 108856348885004) (lf 6376087579) (lf 6376087579)) (node (lf 9445872513900345000124) (lf 7748524313849688014884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26940786663433) (lf 8043681221830785957916) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 747686058896179222) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826977) (lf 137453047005196) (lf 1826977) (lf 1826977)) (node (lf 3293467) (lf 7748524331441874059332) (lf 3293467) (lf 3293467))) (node (node (lf 7583703087) (lf 9371756729744811786280) (lf 7583703087) (lf 7583703087)) (node (lf 5167947789) (lf 891810591411847218) (lf 5167947789) (lf 5167947789)) (node (lf 16174915757) (lf 137453047005198) (lf 16174915757) (lf 16174915757)) (lf 3162443))) (node (node (node (lf 82209907429036952849072140) (lf 8043483056850111528976) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010591510958326464662) (lf 9371900851529957670964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 7305649318299359805448) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672215) (lf 891810587452260378) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431771) (lf 9371783742546483036184) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341879) (lf 1107974028146950152) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 90162369609740) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 7305712385186817523750) (lf 2105599) (lf 2105599))) (node (node (lf 128104984289447) (lf 6715389548831227346974) (lf 128104984289447) (lf 128104984289447)) (node (lf 1035945575865450695) (lf 107762944606234) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638241477) (lf 137449019981838) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 9002956972751445442630) (lf 3309863) (lf 3309863))) (node (node (lf 32439284441139) (lf 7896125290236420390952) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448841) (lf 141304022990916) (lf 5436448841) (lf 5436448841)) (node (lf 17114652847) (lf 137449020014614) (lf 17114652847) (lf 17114652847)) (lf 3391835)))) (node (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 11363716799950966136882) (lf 7379517379178834346028) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 185823505596499) (lf 141304023384180) (lf 185823505596499) (lf 185823505596499)) (node (lf 16443662515) (lf 7748434234160559046678) (lf 16443662515) (lf 16443662515))) (node (node (lf 1252030385236410391) (lf 7896026197850478526480) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 9150566945342316298294) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 1125997772504711176) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554793) (lf 137453047005210) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 7527028272577902870556) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 115459526115340) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 882796790993436684) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 1126015366704283686) (lf 3293449) (lf 3293449))) (node (node (lf 12483674284) (lf 8043618172535514284062) (lf 12483674284) (lf 12483674284)) (node (lf 110514274869385) (lf 1157540563961659428) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 882796790993436686) (lf 66527500509225) (lf 66527500509225)) (lf 3506485))) (node (node (node (lf 109961364504713) (lf 3539321) (lf 109961364504713) (lf 109961364504713)) (node (lf 9002857885867424759972) (lf 8043699245025388494892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230546) (lf 747672307484442632) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104933028083) (lf 8560235088593331830806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573028833030774792) (lf 8043483061248158040088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845856947) (lf 9150566947541339553850) (lf 16845856947) (lf 16845856947)) (node (lf 16711885015) (lf 9003056017858387312648) (lf 16711885015) (lf 16711885015)) (node (lf 1135045111048782010) (lf 7305712384087305895972) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 161631833489447) (lf 8855256896282189807644) (lf 161631833489447) (lf 161631833489447)) (node (lf 1450145) (lf 91270269943822) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1044942872669356044) (lf 778329) (lf 778329)) (node (lf 3277079) (lf 9076689894855773044786) (lf 3277079) (lf 3277079))) (node (node (lf 1360121175547961358) (lf 9150566932148176764958) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8560262138234951729288) (lf 1044926379994693665) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 1044942872669356046) (lf 136904835670185) (lf 136904835670185)) (lf 3293509))) (node (node (node (lf 43433863553039) (lf 5756068777307456864272) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 9371765743541136310324) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 738665108095582216) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040562678857908) (lf 1098968476816801818) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025421) (lf 6862999526919656341528) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 88519813054472) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 135247849177100) (lf 138003676356819) (lf 138003676356819)) (node (lf 14093889002893308837950) (lf 1126008769500200996) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 57727112241161) (lf 8043708243428550230044) (lf 57727112241161) (lf 57727112241161)) (node (lf 125358017413317) (lf 891801246972297238) (lf 125358017413317) (lf 125358017413317)) (node (lf 1810593) (lf 1108019656671526924) (lf 1810593) (lf 1810593)) (node (lf 3490077) (lf 1126008771647684676) (lf 3490077) (lf 3490077))) (node (node (lf 3288670225) (lf 9150404808059149271080) (lf 3288670225) (lf 3288670225)) (node (lf 120960239378628) (lf 1157540564901183538) (lf 120960239378628) (lf 120960239378628)) (node (lf 16980222125) (lf 1108019656671526926) (lf 16980222125) (lf 16980222125)) (lf 3342667))) (node (node (node (lf 96767761850504) (lf 6862900443329807499280) (lf 96767761850504) (lf 96767761850504)) (node (lf 9076653869361651826838) (lf 7379535399074901999670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9076536749378697986056) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 1107983372787269658) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 104464343359638) (lf 7822338305145354944536) (lf 104464343359638) (lf 104464343359638)) (node (lf 12819325111) (lf 88520752545804) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 108856348983308) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 9076599816266155704358) (lf 3162371) (lf 3162371))) (node (node (lf 128104984289445) (lf 6862972508620426952734) (lf 128104984289445) (lf 128104984289445)) (node (lf 126458200178887) (lf 127554154201114) (lf 126458200178887) (lf 126458200178887)) (node (lf 1876133) (lf 107756703137806) (lf 1876133) (lf 1876133)) (node (lf 3506473) (lf 1126027463479853126) (lf 3506473) (lf 3506473))) (node (node (lf 102816619602099) (lf 9150512894450206359592) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1044943973859000390) (lf 7583965201) (lf 7583965201)) (node (lf 131956832059566) (lf 7305649325995941199894) (lf 131956832059566) (lf 131956832059566)) (lf 3440993)))) (node (node (node (node (lf 40133852209157) (lf 3309941) (lf 40133852209157) (lf 40133852209157)) (node (lf 134702591025331) (lf 9150404810258172526636) (lf 134702591025331) (lf 134702591025331)) (node (lf 119861130461395) (lf 738665108095467528) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846315731) (lf 1125997773444235286) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615985504407) (lf 7600959357463881646096) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622825) (lf 8043681238323460374586) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 9002893888271801679880) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 1108019656671526938) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 99517413531813) (lf 6715389547731715719196) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 127552006717452) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 1098969576328445964) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 9076897053841562697766) (lf 3293453) (lf 3293453))) (node (node (lf 1351112876781576204) (lf 9371783745845017919518) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 119310502125705) (lf 1107975676205760545) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621361843598065704) (lf 1098969576328445966) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3350935))) (node (node (node (lf 15944059559941) (lf 3391869) (lf 15944059559941) (lf 15944059559941)) (node (lf 34638307680295) (lf 8043735273822407524396) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785989) (lf 945830694041534472) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 9003056025554968707094) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416393353) (lf 7895918115857467949080) (lf 12416393353) (lf 12416393353)) (node (lf 4094124061) (lf 7896161338824648720460) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 1126034056388968456) (lf 14564368537) (lf 14564368537)) (node (lf 1711438235534524476) (lf 9076599815166644076580) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 126455515512999) (lf 7527109337371195686940) (lf 126455515512999) (lf 126455515512999)) (node (lf 1613893) (lf 108862456250382) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 945864778902454284) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 9076743938051301589042) (lf 3408153) (lf 3408153))) (node (node (lf 11879702695) (lf 7600833269868454576168) (lf 11879702695) (lf 11879702695)) (node (lf 647245) (lf 1098969579348983846) (lf 647245) (lf 647245)) (node (lf 9150634525732254580904) (lf 945864778902454286) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227975))) (node (node (node (lf 1216014783430656015) (lf 6862873421732043227152) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135802505322675) (lf 9371783757939645825076) (lf 135802505322675) (lf 135802505322675)) (node (lf 52232641470487) (lf 945830694041632776) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684415537923154006) (lf 882796790993436698) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14832607389) (lf 7896017195049270280216) (lf 14832607389) (lf 14832607389)) (node (lf 16980091053) (lf 801729253485199368) (lf 16980091053) (lf 16980091053)) (node (lf 137453719216338) (lf 801723200399654924) (lf 137453719216338) (lf 137453719216338)) (node (lf 17114816703) (lf 1126015366570065956) (lf 17114816703) (lf 17114816703))) (node (node (lf 57728185999397) (lf 9150566931048665137180) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 1098966829831716886) (lf 47834058006599) (lf 47834058006599)) (node (lf 1712289) (lf 747680004065902606) (lf 1712289) (lf 1712289)) (node (lf 3195173) (lf 1126015368717549636) (lf 3195173) (lf 3195173))) (node (node (lf 11879702673) (lf 7600959370658021179432) (lf 11879702673) (lf 11879702673)) (node (lf 6375989263) (lf 1157560356110778418) (lf 6375989263) (lf 6375989263)) (node (lf 138554572898476) (lf 747680004065935382) (lf 138554572898476) (lf 138554572898476)) (lf 3195219))) (node (node (node (lf 12147990681) (lf 7895918111459421437968) (lf 12147990681) (lf 12147990681)) (node (lf 3825655849) (lf 8043618185729653817398) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 7305658325498614562824) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372063017957968363702) (lf 1044942872669356058) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 6715326497336932417564) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 141298250317836) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 135247849275404) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 8560172046994641551398) (lf 3227907) (lf 3227907))) (node (node (lf 128104984289417) (lf 8043591150937750011934) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259987013) (lf 16778534938) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 135247849275406) (lf 1908967) (lf 1908967)) (node (lf 3522861) (lf 9003056058540317540434) (lf 3522861) (lf 3522861))) (node (node (lf 133053122248883) (lf 9371900844932887904296) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448465) (lf 1098993768604794962) (lf 14027448465) (lf 14027448465)) (node (lf 1657395039200477232) (lf 9076536757075279380502) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3539297)))) (node (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 12148170917) (lf 8043618180232095678508) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 891787497707765768) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9002893895968383074326) (lf 2007157) (lf 2007157))) (node (node (lf 117658348617879) (lf 9150503874056812068880) (lf 117658348617879) (lf 117658348617879)) (node (lf 34638576115739) (lf 8043699252721969889338) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973385289) (lf 8560181037701221892104) (lf 5973385289) (lf 5973385289)) (node (lf 139105067229403) (lf 7231871364596804927524) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 98967590600869) (lf 6862972507520915324956) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105535) (lf 135250735710220) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 891810587452260364) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 7748515314347014651954) (lf 3293455) (lf 3293455))) (node (node (lf 1417381) (lf 7600977379558972555294) (lf 1417381) (lf 1417381)) (node (lf 128107668906181) (lf 141304022728740) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 891810587452260366) (lf 128108608430249) (lf 128108608430249)) (lf 3473729))) (node (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 9371927868729675431980) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 137448080392200) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461493) (lf 1126034057328492566) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50029859676187) (lf 7600815246673852039192) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107765) (lf 10805583884) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 90162369511436) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 8560172045895129923620) (lf 16980599005) (lf 16980599005))) (node (node (lf 26940786663461) (lf 8855274910680699322396) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459208065542299652) (lf 135248588226574) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1827037) (lf 137452241600524) (lf 1827037) (lf 1827037)) (node (lf 3522841) (lf 1126027462137675826) (lf 3522841) (lf 3522841))) (node (node (lf 12819226791) (lf 7379508369780556333096) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 141304022745126) (lf 1679437) (lf 1679437)) (node (lf 16175112397) (lf 137452241600526) (lf 16175112397) (lf 16175112397)) (lf 3424585))) (node (node (node (lf 44531361898509) (lf 6198808649475800924176) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642742935) (lf 9371846808334429126708) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 137448080490504) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672243) (lf 1098969576328445978) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 34636696870935) (lf 8043600154838469885976) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 1157540562082611208) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 1044917583901540364) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 9076897052742051069988) (lf 1056895) (lf 1056895))) (node (node (lf 101716168335525) (lf 6862945487022662680606) (lf 101716168335525) (lf 101716168335525)) (node (lf 179226167328839) (lf 90170758299674) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990887) (lf 945838390622994446) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 9076897070334237114436) (lf 3162407) (lf 3162407))) (node (node (lf 11879653521) (lf 9150485872852442087464) (lf 11879653521) (lf 11879653521)) (node (lf 122059751022790) (lf 945863682545041476) (lf 122059751022790) (lf 122059751022790)) (node (lf 17114734799) (lf 945838390623027222) (lf 17114734799) (lf 17114734799)) (lf 3342675))) (node (node (node (lf 14228553880) (lf 7527028265980833103888) (lf 14228553880) (lf 14228553880)) (node (lf 8120639541) (lf 9371846809433940754486) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9076545756577952743432) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 945864778902454298) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 7822131141761518780444) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 141298384551948) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 882795691481792524) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 7748524314949199642662) (lf 3326211) (lf 3326211))) (node (node (lf 8560081976655523119240) (lf 7896026205547059920926) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 801730896981164065) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023655) (lf 882795691481792526) (lf 2023655) (lf 2023655)) (node (lf 3195187) (lf 1126034061355024466) (lf 3195187) (lf 3195187))) (node (node (lf 31339638579237) (lf 9371927866530652176424) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948553) (lf 137453047652434) (lf 16174948553) (lf 16174948553)) (node (lf 1974481) (lf 7305658333195195957270) (lf 1974481) (lf 1974481)) (lf 3309929))))) (node (node (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864357) (lf 7896017206044386557996) (lf 64325255864357) (lf 64325255864357)) (node (lf 1522266157846528083) (lf 141304023285864) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577896691) (lf 1125991176374370326) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 8043564121643404345360) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 8043744286519220420662) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 8560090965708674318344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 1044950569250865178) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351717) (lf 9297870667660967264284) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 108856349040652) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 1107975676205760524) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 8560235097389424853030) (lf 3547567) (lf 3547567))) (node (node (lf 1433773) (lf 7600896314765679738910) (lf 1433773) (lf 1433773)) (node (lf 114912455614661) (lf 891802896977936420) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1107975676205760526) (lf 15503777959) (lf 15503777959)) (node (lf 3375413) (lf 1126035163148370036) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152083657170948) (lf 3424633) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 134702859460773) (lf 9371846803936382615596) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 137448080375816) (lf 64327403610181) (lf 64327403610181)) (node (lf 1675407239156768820) (lf 9002902903167637831702) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10330428900450345598984) (lf 6715317487938654404632) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325107) (lf 8043744288718243676218) (lf 12819325107) (lf 12819325107)) (node (lf 8120901657) (lf 9002956938666584981512) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663513306) (lf 9076545771971115532324) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1368103) (lf 7527091322972686172188) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 90162369667086) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 137450899259404) (lf 17114587295) (lf 17114587295)) (node (lf 3490065) (lf 7748524321546269409330) (lf 3490065) (lf 3490065))) (node (node (lf 26941189316623) (lf 8043735266125826129950) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 891803996489564198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 137450899259406) (lf 136905372803273) (lf 136905372803273)) (lf 3195205))) (node (node (node (lf 9887797121271134789636) (lf 3473791) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101717107957911) (lf 7379517383576880857140) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 7305586267904576503816) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618382004) (lf 891802890870751258) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1270064576834273307) (lf 7822194189957278826520) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685107373) (lf 74775447830536) (lf 12685107373) (lf 12685107373)) (node (lf 6107586587) (lf 115454223958028) (lf 6107586587) (lf 6107586587)) (node (lf 2089087) (lf 8560181053094384680996) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128487) (lf 7822338307344378200092) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 801729254424723478) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810649) (lf 1099005860212703244) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 8560181070686570725444) (lf 3391773) (lf 3391773))) (node (node (lf 3288703017) (lf 6863008542915004121128) (lf 3288703017) (lf 3288703017)) (node (lf 12249052440094493409292) (lf 945853783786012705) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980418765) (lf 1099005860212703246) (lf 16980418765) (lf 16980418765)) (lf 3195211))) (node (node (node (lf 82209907429036952849072136) (lf 6198817656675055681552) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651925158) (lf 8043744285419708792884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 7748371176069194350600) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 945853783786012698) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572614550798358) (lf 7822320290746845429784) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 137449759113224) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 91262015455244) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 7748434242956652068902) (lf 2105597) (lf 2105597))) (node (node (lf 101716168335497) (lf 6862963501421172195358) (lf 101716168335497) (lf 101716168335497)) (node (lf 117661570236615) (lf 108862456250394) (lf 117661570236615) (lf 117661570236615)) (node (lf 15638241445) (lf 90162369609742) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 1126015368851767366) (lf 3326247) (lf 3326247))) (node (node (lf 168228903354419) (lf 8043699242826365239336) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448785) (lf 945864784204152902) (lf 5436448785) (lf 5436448785)) (node (lf 17114456239) (lf 6125057705276382412822) (lf 17114456239) (lf 17114456239)) (lf 3318163)))) (node (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136868) (lf 7527091331768779194412) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410953392339) (lf 141304023400566) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 8560090973405255712790) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252047977422454807) (lf 8043600150440423374864) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622745) (lf 9298140897932261146678) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 7305793433487435923464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 1099005860212703258) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1315075283132653572) (lf 7600815248872875294748) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1056825) (lf 141301337702412) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 891803990382395404) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 9003056034351061729318) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 8855274911780210950174) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 1044925284308811812) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 891803990382395406) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359031))) (node (node (node (lf 109962438246537) (lf 3187075) (lf 109962438246537) (lf 109962438246537)) (node (lf 1499191) (lf 9150503889449974857772) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230532) (lf 801715503818194952) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664576213) (lf 9002956946363166375958) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893321) (lf 6198817661073102192664) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 9298140900131284402234) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 9076842994153359736840) (lf 14564384921) (lf 14564384921)) (node (lf 1144052310303523002) (lf 7748434241857140441124) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 161631833538599) (lf 9150404801462079504412) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105521) (lf 97867339808782) (lf 2105521) (lf 2105521)) (node (lf 761945) (lf 1098986069003108364) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 1126008770439725106) (lf 3293463) (lf 3293463))) (node (node (lf 11142112670088899641358) (lf 9298140884738121613342) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8560262142083443769480) (lf 1044926383820439590) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 1098986069003108366) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342661))) (node (node (node (lf 43433863667727) (lf 5829855753602429288464) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 7379535397975390371892) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 747672307484540936) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1107975676205760538) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 7379508360984463310872) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 738678858701897736) (lf 12685058205) (lf 12685058205)) (node (lf 122060556427474) (lf 16777330700) (lf 122060556427474) (lf 122060556427474)) (node (lf 17114816759) (lf 8560235096289913225252) (lf 17114816759) (lf 17114816759))) (node (node (lf 26940786647049) (lf 8043735265026314502172) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554284229) (lf 945844442500841494) (lf 125358554284229) (lf 125358554284229)) (node (lf 1777873) (lf 137455328985100) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 8560235113882099269700) (lf 3359007) (lf 3359007))) (node (node (lf 7583703057) (lf 7379535391378320605224) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1044932980890206258) (lf 1695823) (lf 1695823)) (node (lf 138554573095116) (lf 137455328985102) (lf 138554573095116) (lf 138554573095116)) (lf 3457357))) (node (node (node (lf 114359947894920) (lf 7379409277394614468624) (lf 114359947894920) (lf 114359947894920)) (node (lf 9076653868811560468630) (lf 7527109351664846848054) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1125990075923202056) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 137450899259418) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122056529404054) (lf 6198817663272125448220) (lf 122056529404054) (lf 122056529404054)) (node (lf 12819325103) (lf 10804740108) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 115454224056332) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 1125997774517977126) (lf 3187075) (lf 3187075))) (node (node (lf 101716168319113) (lf 7379481342685233922078) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 134151224066074) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 115454224056334) (lf 16443547845) (lf 16443547845)) (node (lf 3391789) (lf 9076897071433748742214) (lf 3391789) (lf 3391789))) (node (node (lf 133602945179827) (lf 7896161319033439420456) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 1107994370789785670) (lf 14027448525) (lf 14027448525)) (node (lf 139654084542638) (lf 7748371183765775745046) (lf 139654084542638) (lf 139654084542638)) (lf 3473761)))) (node (node (node (node (lf 40134925950981) (lf 3342709) (lf 40134925950981) (lf 40134925950981)) (node (lf 103915996995749) (lf 9371765739143089799212) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055269994707) (lf 747672307484426248) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846315699) (lf 7305793441184017317910) (lf 16846315699) (lf 16846315699))) (node (node (lf 118209782161559) (lf 7896107262643771342864) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 9371846811632964010042) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 9076680864566774104072) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 137455328985114) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905692598437) (lf 6862963500321660567580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564857) (lf 134148203487244) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 1107976775717404684) (lf 14967070927) (lf 14967070927)) (node (lf 3326221) (lf 1126034058402234406) (lf 3326221) (lf 3326221))) (node (node (lf 11879686309) (lf 7600959365160463040542) (lf 11879686309) (lf 11879686309)) (node (lf 128106595147913) (lf 137449959620641) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 1107976775717404686) (lf 132506789404841) (lf 132506789404841)) (lf 3375425))) (node (node (node (lf 42332338626565) (lf 3416479) (lf 42332338626565) (lf 42332338626565)) (node (lf 65425170161715) (lf 9371900847131911159852) (lf 65425170161715) (lf 65425170161715)) (node (lf 14832804051) (lf 1044909887320080392) (lf 14832804051) (lf 14832804051)) (node (lf 136905641205973) (lf 9076843001849941131286) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14563877001) (lf 8043492068447412797464) (lf 14563877001) (lf 14563877001)) (node (lf 8389107771) (lf 8043735291414593568844) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 1126035155900612616) (lf 16711885001) (lf 16711885001)) (node (lf 1711438235534327868) (lf 1125997774383759396) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 126456052383911) (lf 7600896313666168111132) (lf 126456052383911) (lf 126456052383911)) (node (lf 46734412161093) (lf 108860308766734) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 1044943972181000204) (lf 1056849) (lf 1056849)) (node (lf 3424537) (lf 1126015367509590066) (lf 3424537) (lf 3424537))) (node (node (lf 12819226791) (lf 7895981175048344272936) (lf 12819226791) (lf 12819226791)) (node (lf 745549) (lf 1157559255793827878) (lf 745549) (lf 745549)) (node (lf 9150666052579047833768) (lf 1044943972181000206) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260743))) (node (node (node (lf 1216014783430770703) (lf 7895891089861657165840) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 100617327796375) (lf 7896107282434980642868) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426781003847) (lf 1044909887320178696) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537923153974) (lf 891803990382395418) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120958896832669) (lf 9371756720948718764056) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091037) (lf 882794046778015752) (lf 16980091037) (lf 16980091037)) (node (lf 137453853434066) (lf 882787994900283404) (lf 137453853434066) (lf 137453853434066)) (node (lf 17114783967) (lf 9003056033251550101540) (lf 17114783967) (lf 17114783967))) (node (node (lf 57727112224777) (lf 9298140883638609985564) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762757857351) (lf 1107974029086474262) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 9445732885817342951584) (lf 801723200399654926) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260709) (lf 9003056050843736145988) (lf 3260709) (lf 3260709))) (node (node (lf 11879686313) (lf 7822320299542938452008) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 141304022843442) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138553767592108) (lf 801723200399687702) (lf 138553767592108) (lf 138553767592108)) (lf 3227987))) (node (node (node (lf 14295670937) (lf 8043492064049366286352) (lf 14295670937) (lf 14295670937)) (node (lf 3825655833) (lf 7822320307239519846454) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 7748380183268449107976) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372063017957968232630) (lf 1098986069003108378) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 6862900449926877265948) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 91262015512588) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 16777429004) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 9002893904764476096550) (lf 3260675) (lf 3260675))) (node (node (lf 128105521160329) (lf 6863008537417445982238) (lf 128105521160329) (lf 128105521160329)) (node (lf 40136939708425) (lf 16778272794) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 16777429006) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 9076843034835289964626) (lf 3359023) (lf 3359023))) (node (node (lf 133053390684339) (lf 8043744278822639026216) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432137) (lf 1157559258746617938) (lf 14027432137) (lf 14027432137)) (node (lf 13577380161131920359472) (lf 1125990076862726166) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178857)))) (node (node (node (node (lf 40134926082057) (lf 3277175) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443154611) (lf 9371783753541599313964) (lf 16443154611) (lf 16443154611)) (node (lf 48933972369477) (lf 945830694041518088) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867061) (lf 9076680872263355498518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870386419859607) (lf 8043708236831480463376) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1414164371881811994) (lf 9371864826031473524794) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8120901717) (lf 9002902895471056437256) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229371) (lf 7305658340891777351716) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1026919682631073957) (lf 8043564128240474112028) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548473) (lf 16778534924) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 945853783786012684) (lf 17114587351) (lf 17114587351)) (node (lf 3375377) (lf 8560172053591711318066) (lf 3375377) (lf 3375377))) (node (node (lf 1548461) (lf 7822338308443889827870) (lf 1548461) (lf 1548461)) (node (lf 119310502109321) (lf 801732003941990438) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388457) (lf 945853783786012686) (lf 132506789388457) (lf 132506789388457)) (lf 3506497))) (node (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633159703) (lf 8043618181331607306286) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368581) (lf 6051207670890045292552) (lf 14564368581) (lf 14564368581)) (node (lf 139104664330421) (lf 1126035156840136726) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50031738724379) (lf 7895963151853741735960) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094009373) (lf 10805583898) (lf 4094009373) (lf 4094009373)) (node (lf 6241869907) (lf 91262015356940) (lf 6241869907) (lf 6241869907)) (node (lf 16980598973) (lf 9002893903664964468772) (lf 16980598973) (lf 16980598973))) (node (node (lf 31338833174565) (lf 9150422815860589019164) (lf 31338833174565) (lf 31338833174565)) (node (lf 1459212463588810756) (lf 16778534926) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827033) (lf 1044950569250865164) (lf 1827033) (lf 1827033)) (node (lf 3195163) (lf 9076897060438632464434) (lf 3195163) (lf 3195163))) (node (node (lf 3288719405) (lf 7527082322370501181480) (lf 3288719405) (lf 3288719405)) (node (lf 5436448837) (lf 882803394304573490) (lf 5436448837) (lf 5436448837)) (node (lf 16175112365) (lf 1044950569250865166) (lf 16175112365) (lf 16175112365)) (lf 3457353))) (node (node (node (lf 26939175854089) (lf 6715317483540607893520) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322663) (lf 7896125296833490157620) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 6125057697579801018376) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775538391) (lf 1107976775717404698) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 52228882915351) (lf 9371765728147973521432) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 1044923633363648520) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1098960780235292684) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 1126034058268016676) (lf 1056893) (lf 1056893))) (node (node (lf 92919941079177) (lf 7379454321087469649950) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393167559) (lf 91270269943834) (lf 118211393167559) (lf 118211393167559)) (node (lf 16242229476) (lf 1044917583901540366) (lf 16242229476) (lf 16242229476)) (node (lf 3211559) (lf 1126034060415500356) (lf 3211559) (lf 3211559))) (node (node (lf 16174686377) (lf 9371846801737359360040) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1044942876494856260) (lf 1712209) (lf 1712209)) (node (lf 17114734767) (lf 1044917583901573142) (lf 17114734767) (lf 17114734767)) (lf 3391829))) (node (node (node (lf 14228553884) (lf 7600815242275805528080) (lf 14228553884) (lf 14228553884)) (node (lf 3825541145) (lf 8043699250522946633782) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 1125991175434846216) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 1044943972181000218) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 7895918118056491204636) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 97859890585612) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 891802890870751244) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 8560118005452542083208) (lf 8043600158137004769310) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 801730904430362660) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892551) (lf 891802890870751246) (lf 1892551) (lf 1892551)) (node (lf 3227955) (lf 1126035160866668626) (lf 3227955) (lf 3227955))) (node (node (lf 64325255864371) (lf 9298275998224501112872) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027399313) (lf 137453047390290) (lf 14027399313) (lf 14027399313)) (node (lf 1974449) (lf 7748380190965030502422) (lf 1974449) (lf 1974449)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p39502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16762ce855e8e0b13b43829080936311ec04e4995871a0d323a6c7f30e992566303855e928715bc2af4909932a25644a180c1121126564d88995017a2ac2862c60b1f1d430e37386e50d55430637586e7217f15a42e850bd871a00ba4d8c0bf017626c285dc57f0bd142e61c6802c8fc3006c07c90b88e031c043f047058e9a1c1441e86b8a17302b43a380d0a16f07b415747e18fc210b285ac573069d42ce03b8032a1630b0c27690af81f2034a84ec0fb213942b618980ab0f361cde4148736a1571e6c18950a98aca16ba844c0fb2111429e39b88290e451e3e421878ea14b154c2a583cc8e771fcc39d50a3812e3f82840c2c301a5187e30f9080a14314ec392c73710521fb2381c7030e491d3e421874ea13f15ac1a8509d815a1d1c069509b8efa206e418881aa133102484bcfcd03cd42563ec84088def1bdc0005093815e0282848c5710245422e221908aa11f0e841a6507b86823fe683d81108e0f1c1c394476f9ff21dba7efc5711fbd423611d873f181d201e19e907b021d1efe37586e70ad2173a3a3c747106e1cd22dcc703100d16de2dc85590b6d193640487be8c8f19342ad8646a11715bc1a8508980d2421e39187010e6e02b2842c35b067e420e7ce87b08bf3073c1f685f8a1030af435c4835906e20d283fc00d068241f63d7875b02253eae3058faaa0f71d643d6c7e70f5941e609c818b03f11cf6383873ca0ef04540bd5075881a1f6600087d910021bda839c57d0bd141c62bf836ca0df00943ae8709905e1c22598c76716620d6a836c47b06d941ae27a80d6a0d30bc407950678b521a5a48dd067056e0acc48d5067922e0b044a0505b87ee416a825d04b01a541962b28350a0c714ec36688410fd1416608084f520b1418608082c905da0cca82fc997099d41762b38122a0b70d0c1d450598a2e155a82bc5430a8a0cca82ac34309ee0f32520c4ef09e20d423ccc7990625265e20a84170c2a134a4b7c997009a012c4b74997932e01245205041a0820c4a33dc115030519de33b855d0cf5414e30981f6a0a3183c339504f8e0e1fd2826c13104c9280636e86e11401209e3808826a09714ec3a388370fd510ae26d842aa09320dc3b7442b8a0a10aa105c2d90415411e08084ff01ad10ae24a84050a7610ac3f587df906e1f7a3f8c7050fe214ea822c53f07b9410e139865306261b34820c7971083210c420472b90621caa81ec4c71da9082e158827303ca0c4c81e820a8f1320dc3c4503f841e0c4c81ec789106e1e6281dc4b70d2940e617682ef202d40de06487d70e8320743a050358aca0d3a819c2a904a240c630b81f8a05f16b434b502d8ae6049257acaf515e60cca815c60f0abd40a6304855ea04f0454812c2cd0459408e2b0855ea0430b340eb8332a03f0d0c1d8501d81fe040c457501b8daa17aa80cc22102ba048a80bc5870271405610e81f6a02712d47f05011843a01e2807c6170abd02e608184b901713f8608180b881db03fc17880ec8ebf3f843af500d80ae401c3da500b8afe157a801c2c3200540262be855e8ec31d84803c81d0e354016367857d0cf91b3636e86cca0071b7c276831301a61e64800c8370e8d3ffe2fb8ffd8626201c404879c9ff710ec20c4ff9906e20127fbc38b06c93fd610e821f1a093fce2b8855e9fdb184c2af47e390861f8a3e8c8430fa13f7e11581249f8f1d8c396c8010e590cc62a98331065e01c239fc6e70dca3f6c39f4fbf9fde0d623dcc7e70f711bd637a800097ab08bc0514b638ea61d72559c3c515652d667d387408df7000437cc6fb0df11bfe37f876696931d9c1ae8b318dfe1eea39fc1270dce1b942a585430e7e183c2be86a71f8e133a379c6f30f660d7239fc1270dd61b9c372854b0a860cc4195831d04ce3f7c2ac855b0bd217ac35386a9079e069425e829901e62d647df8b631662133c7f98b4901b6032402b873f0e3320c438c4b59863a3f7c093832b04ce2f5437386e50ab61aa414c86eb0ab217ac0d28fed16b2150c18e833101e61b9c372855b0d4e1bac2ac85e90a96133c7f9c5530a860f747f8c47b01453f7e37586e70dca3f7c2f485ef0aba062c3544fed9f8a04ba7efc6eb0dce1b947f68fde9f7f08ec7df8fb49fdf1ee43f387649fdb154c2a58543099e18542af857f07b93fae2a58543099d3fa622b8fe786ba3f962068fe38f663f8641887d49fbf1aac353855d031617aa3e4c81d0f911e961a086ef8f4a1bbc376c6ed00013f7600681128eb71bfc3ad4fdb8c2e3f6615686a89faf3e743e94fd18dd61b9c7e84f9380023e4c0894fd59f9a102a3edc7e70fb53f4e40087d89fa306742e84fcf881a07ac7e6c7db0fce1e0a5acc23b16b13f2e0a1812c9f930f3c1b64fc78dd21b94195831d0ce619d423e82649f8b1d7c379877d03d53f0e0c481249f8306240904fbf825e3ef67c6877c9f77079c7dcc77d1f6f1bcc3af812c96b308e45ac4fb5847607aa7d9c77b0ea720bc3a94fb1840a07a2388c82f0e213ebe21d807e9f5b1bac37385ce9f571ba43738fa9887a190a3c0c8010f013e9e40e86f49f4b10ec1a847cb8fce1f2a7d1c35d1f433e443e34f9f8f8a3e7641787a49f371ba437284790ce53e6610f86449f2f04447cac0011f271d4c41786ec9f2320c43d94f8f88f6106a7c6c8310ebd3e2e37586e5037217aa7c4c13102f5) (ReplayFast.packedGroup 6 0x48a8e5c57b239547566cd8377185d474e2f98592a3a304ec8e7c22f0259473622b835aa397058409a5041a0821b2a8e4c28d0301471e1e7844706cd471625e840aa3870fec0ec51c18ace05cc1cb85b2a37f10248dec36f088e0daa8ddc00718bd46e62ac8368a36f1e0437b51b58c2a106420b8467232146ce1ec9178a3633e5408751af89b60d028d6c3cf20e146ae1458692871f0f641c78368a32b185420c8417069613348ca51a98c2a105a8d3d1750eb109be1de834a84d709bc18b826aa34b069409751a38c2a10628d0c14d0259467e2b2838b0699467621b8418a33710ec81a5199852a1a4a8cbc1770d254656255848ea3270ff425883a6a323132c2668556a31f08fc7e5518d8872105a8c5c61508354626377833ca30f07ec0f351858f720d6a8c1c6c70cb546062bd81b502ca04d28bfc6090ac6157a8bec23d22b51c5e1d09034808b0cf402287170f5d3e7e7cf833ca2f70e341a75179870e0da28bbc57907160da2896c141225945ae2bc916aa2eb001437d5173847e04ba8b8c7510625207640f881ca2df410c410516d8c2e45828b5c38b06d545a61028112a2cf10741a851658b6616bc8b1c295095a1a4a8b0c5650abd457e0578030a2bb00340028c72a2b708140f3515986de10741a751578cb21634096515586ea0d6a8a9d0d90d9545461bd835aa29f08bc8a6c13b026d452e0af811ca2931a04314514786b63f8e7f18408a28b024439686f6a287001c37d51418df61e0c0f3513f883a102289ec28704d144ee1128124a2731a642af46d38da617a289bc581036a056c09a513583ce18a43f7877aa2671e140f3513180b60112897c157225b0014087512b845e04e27e4c4471f9144a63ed8758a24f0dbc19e5125834a448e2f985eca243016c00186f50e26011288fc2051f67079c7d98112a23b185c12b81f8a237002408749438c12250a88cc81b0cb1445e2bf8ff2a1cb109420450dd815e01ea86cc7f11091419e11e90fea09b1de437e504b8ae60d42821c7db081140be3788f9106b540862048fd706813fce3048ff2a0071b1c32a4837898e1032418c3d306b920be2fa88298b721faa40ec65b081a1b1c25e86ae90270b94821480f81f2412a31dc3eb0c751c9607d87248e0b03e4382480981f2400a0e2c6e30389200627190d88ff31b7c86e461f8dc2187a3f9c6e920cd1f9e14690208f830a1c82647a38dd240ba345c6e10d151a26370868881a303e406846cb8dba1b2a364c6dd0d911ad636f86b480d303f4034406581fa0192056c0fb015902a607d80a8814f03ec05340ab81f602aa35cc6df0d711ace36f86b28d6f1b7c35b45f58dc617d23c9c7a30f251dd63d187748f2b1fcc3e047518fe61d42000c79500011e163ca87848e631e5439847178f2a1c5a387c7950e1d1d163f387448e5f1f9c39747158fce1c52386c7e70e191f3e40487ce8ef320243bc477190121dc23dec8290f791f9641b87e48fef2004409474390021d0a389c81d0e251fd641887f88e1720c438547ef905e203a3f6c82f0fed14ee3fa853a8fd71fbc29d47e98fda14ea3cfc7eb0a751e763f4853a86271e7c18946fd8f3a0c4a000c6fd00011bc6378800081cf03dc07340e981ee03a2033c0fd00cd03ae07b80eaa1c3145c872463f8dce18fa81dc6e92075076608281d8a1970414870506b81fa432a2fcc6e30bf1416e258905aa0d30404835505581fe41a2827c3f720a9409e146902680df0414037406d820a01b2038c10500e1035e08080d681e303fc07846978dd21a5a34ac6e90d291a4e37486928d231ba4348468f8dd21a3a077c0ff01dd03ce07f80f28db71b9436d46c58dce1b12039c10500e53e2e16990468f3716047c5476b86261e6c414876a8f430c4c29d904f0f411e5e3cb8312a22b0c4c3d187a0a227107488551118c2a408a421c60b0abd1dde4218776a21f3e443aa4a63840a298a886c22f03d5442e006833ea21308bc0fa51078c32157a3e1cfa70dd61b942a985430f8544167c8877ca2070814086500d81b6403238ec7e70e394406231835c9fb71b9c3728fda95072a0c4c0804b112143fe3408658a1fb08bc33b50fb86ba43e632c87b7103f200440f508da11a2f5a87bc1850ba143d65a4812ea1e73efc09750f1898e3fa2877cf8d0f4d1d9e3b387950ffe1652876c12f0df3000437c8764a1d70d743d9c0010f6620c437850e9888e0d727d3c6eb0dca154c2a1857f07ba17bc0c385590dce1742443cfa710ee013c4434fa7809601344b9489592de225238dc0db00ae00047d3871a8c77006c0e48039211118be317863b0abd07660ec8070a1cf02d403e43ad84a607e4178809a80e710040f0807287570eac2a783aca1cb0fbc1ee50e387ee13c42ab45f78dc617da870c3ff00e107160e285f48c7f18fc27c86c4a1bf1b9c14886350d25437616186b6a103183c840508f8aca423a86dc56b0699436619b83e5078d435e2e6909e81a703f401d84eb01a5435607c82bf0072034a5acc00116b2030a869c60b087a1062392c283094e14ec39280a8a1a32cc4096508781fa0a0c253908700cd433e2b5834ea19b15e4854c38b21513e6e2c18f9a9fa315b47e84281850205627cdc6111f351f0e1ee85e88e530e1439487a30f851c9e3f98726a197073c1f68064a193110c1a750c78c0e158c840c5770abd)) (q (ReplayFast.packedGroup 6 0x201e07f8103100d49660af802aa02304040819010a4a7494c1a05257855a13423a3c5830e8d49567ef8444a4a73f5c205525188b23f9a927c101020601ea926c105020600aa925c619082d49162e885d305a248f627e86c4a43f0dd42c9835923d71ee43fe51b58b0e0da28c8c1b90b0204e28b4c0030de1453e2b5843b06a20d3c20b8419073e14545de50e381260d7439887baa18712a428e8556a18315f43678672a17b185c0fb50a585e2146c078508d9f1a3e441ad86510259418630b81f4a0b308e49174feb851646ac34b86610cd2408a7edc66b23553f5625686949fa312a4207848a9f9315d48bf4fad88fa184420b47a3852a1e8a7d5d0490329072e0e585f49f4f147c17c866f0db50d160a68595068a04b22d2c4ab097202822cec5a50b391d1e242836c81d31d1c054405d8ea21fc402e80e89f3f148482a4f9b89761a5a607c60f201130362ba85fb0bd9301e27884f70831300603f807b051e3f825fdc5fb0ba52fde38c872b00ae3f240494be59c1a1094704431d863a47aa5ebc31d23692f3618e9190977b0c748714bb7863a41623f3c31d0fcd2ece18e90608aaf0c742ab4333863a0cca5d2c45706ad255e4ab89ae928302f44a04ba18f5a20525cec7db10292e46894840a971b00347fc833e96f704ec0914b63884a4082455c8ff010a22aa590c8f5010e229a4b5c949134202ec54e496791e225ac05f896695fb103c26740d18e9a0342574c7f5103616548a7865895bb05340954ad388c608fc868495b92b6272c04388b894b708e40f34a598f5a0cfa4e6c48504cd255e55780bb12ad262e38c8054900f095c04d47c78ea604423e1c4c708151e6e006833c8e7f109419f46eb8f02079a373c98b12ee0224458458b887a105a2a9c01b21110cc630a855e865f193c366432b82be00c2192c23b21e90c767d3832f0ad61bac37385d1031e0cac1de8fd10f360c94198855315fa002456e831d1fb6250c3a98ba122d22eda2a9c325065e15ac37586e70ba21cfc56e433196f61cfc5ce432fa14a0cae19286eb0dce175491e8adc863b1e6c19287c3063a0f3c90f81a50eba1f141dd84bd21861ba45de43258b160c943e1831d0b161e6c5d98fd1065e0cac0bd8b91079e487c0d2856b1f5a0ef419885530f8e3e3409590bd15a51efe00683408dd3050c095431d863a0dbc7d383688dcb057c090458b863a0dbc7d386eb0dd215842d7431d863a15ac90f86eb0dce061c2e84553877612f48618c068a970034403431d8dd61b9c2a9854b063a15841e685ce863b0c74192d245180d0c767d386eb0dd21b9c37285530a960c743e18fd11f36162c86187bf064a0f342e7855b0ce6111c5ce8c0117ca2c840068425078a0cf47eb8408864b1efc30e831d0b16430c3e18fd10b123e9c37586e70ad617442af818f0c2627345eb8b9d164208141928009071a044c8d38ae8939b3f44197832b0f3605ea3dfc31d0b16430c7d385530a961efc1e6856b0abe181c60647bf8f7e30322c5c7c31f363faa192c1e30dd61ba41958325045a2e741028a5b137a162c52c45439faa07a218ec9cd063a100c2a58543099e430a4e6c9cd181a430456ec18f243e06947e8879b173a2ef4590814322362ace5b1812a939b303c90f81a50d023f443cd8b9d177a050c2ca812b068b1bfc3ff431d95ba300418e8fab18190c7656e8c0f0d0230047d3831d0c32157c2b5834517ca1ba42a9854b16420f34559431d9fa22e7460786810b121ba4197832b063a1e6c5de908d02f6099c0a189cc95bb1624374832f06560c945d28bfb1f3e2fdc34087c31fa23f6c9228b8d045a2f341028a5b071a2b740c1815713853e7e90f86e70dca182486081850d512e9630a873f0dca1b9c35384bd1f4e48ec91e855f077a15ac7d386eb0dca17a43cd83cf174a2dec1dd800d1f3d3eae2b48faaa49315a42af5247845e07ec0fa52458aa6152c1e6923ca3bb04ec8ee4345a43e061c37586e70aa6152c2ea85d1068a0f32423c8470be9490e7f1835c8cab1a0432a524181b6015a83ed07d0679425e2048205212d48fe1348136a47b487c37586e70dca17542e781850ab61aa2861d21f0dd61b9c37286a72186156c87b523b8ada157a91cc8350f3d48de8de8594a11b42345de5235801a043a919c8410d9548c628982eb0d953ede7db8754a45f1be4096522d9f1a473a915c70f0f75211e2dc8846a453057c09a52278e6e02b28c2c447230948960068375100d488e005922186ea0cf4570d08306b12b4e9108ae102862b4a910c14102ae2eca90fcfa70dd61b942f5521d85161a5290dc07100de0774018521981ae0b3c03e52178a8e14fc25a84af20bd485627d82c901ad484e27784d2a423185c80a520f85f603ca906c7b306b1482e3408590a4130dbc2d952078cfe1962895c1a52255441688281e6a40b0bd41344b5396a62d441995203906a1e62900c45b0811461e1179186a3ff08bc09b51fd847604b28fdc23f025947e622391f7883a105a8fac5750abd47ce223841d082547c629280f2a3df08f40f551ed8dee1d0c06251eb859a074419951e98afe0da2587cb0f161a0cca5b5cb6b16d20cca8f3c1bd20354796340837b0b29478e3408594a3c3109431551df8476079a313c6810c4d47760fd8122a3af08ec096813b23ad476e0b98122a3b3207c3b151d7a30e) (q (ReplayFast.packedGroup 6 0x17ec2ba85b10b5e1d4409d836f0716039c5698b6681a30ca42a88b75265a1a4c07f810116e22dbc0828323065a0c6c35786ab0c2a2dac25f84c3122a222443580d110bd245655f80ff01ea04040818a0b114e24bc49388f5124a129c2e6805d05662452505cabf007200d4505819d223e2d72505c03901fe03d450a896526d6282a447c10116be2dd4194810506362a3435786ab265e185c5b88b6104ce08ec4478a7f1256173401c8a12951b2dd436386cf151e1ab43588a8d26aa08bc8185355951a03fc5b8832916ea4cb45b7831b020607e413690bd03f60274223865b10321fbc31392eb16d92a36194855116ea4cb43498b7116be2dbc18d8b6104ce08ec54692eb0d022db2547c0ff02022dc45af8b750d32185c9aa8b6104762a3c53a897f12560b0c27682dd053e1fe43c9c793107d290e08280ff134a227c0248a42a6f317ec2ba85eaa6ef184423c841aa6eb073c2fa482f839e0fb4417530383f2157c20d825726054dce0b9812081a3138416e82b501a14dc62b1868d0b5d4dbe0dc8134a6db158c34685b081a30a7c068879080bb0b7402e536b85ba0ad4341805d80ba1e4414f432588ae0c92913d2270fd14da641a86b6a6cb040407f81031146126c25388ff0cca2412835c73d0159039607283ed039e1e8418980cf0e4e1cec83580db015103960e780e4a60b073c253828305864d94072c0e501be4c129b3c73b01514d9616184ed07da073c25382830f420374392536389da1fe29b0c0ff131a040417582e312124d5c53a535f8e7612949a853538aa203fc13f827b12c625d431c87a2a677154419480ff109620fc366864f0d26187431993528ccb15442a283290636199434a933b0d254d7607f810105b20b7c4bf935ba6ae24229acc0ff0176041443b82b50aa20ca486f869523564d144d785890c3a1ae441d85b90bf14d5e2a8854506520c6c3338695267646aa9aac54506520c6c36d82670c2e1ab29a9c6b9135d4d4600d80aca69f18d43198080a69b18e44a7534b820a040c0165349820a03fc43681cf131d4d1e07f8101132202f449f494181fe04044a049ad820a03fc43683ed07c6263c2ee8986915303fc0808103115202f4458495592aa02ec4d65345817613b44d748b781fe040408188b7017622b28b8c7030df9264e042827722e203aa4a0c94113254d0e31b8696a683184c0fc533f850a09b299ec2a103ed4b2e99a92ca97a303e407b91ec972b2f441028b94a6773f2436d5339892e143429d5337852218e434b533586d60fc41b6533381b602320ecc1d907ea10042f753318c0e4922997c60f0d5d4cb630486bb0d594cae3fa87549f4b15cc7d25329871a0daa93fc00724fd1dfe3bf87d703d2102c0fd9327883a01fa992c42522914c8e1c4834ea1870fbc30a8c070c2a462c8618418a6430cf498fc3b506b14c76219846b08294c6e2bb9160a63315e41c585650b651bce37987d4939b0ca407f831b0206026c4e6809ca0e71b3c839531783f64c5614c81e8a62716040dc85ec9f9f08e47e75311882e18dc339530f96ce0ddc566530d959605045a1530b872e05ea4d8c0ff020626c2984c57d0c22157a83ec00d20f94c1e1ad8b66a60b02a439b90aa81d30c0c18280e9215d4c0e2a885450b0a161c24753018c1a07d297fc04916514bf68db81eaa5f707ec04052f987020dd456c52f7851204da97ac3f5256d4bce1468285026d4bc61c08681067e4b7c2ca4afd89de145457e52ef872e0da2976c02b00620ffc0ec485790ea021442b52eb8ac247d2974c3d321d501161e28044a14f00c401584ab07fe155a248c283094e02ac8538066891b124429f848ca5cf0efc1e187e88a4f0a1c0e98131030103c629380f08133186404c81f925cb03b417880f308ee4b9204cc61905ee026407992e58a36106a971c4b109520daa0d1c1a303420cca970c4091faf3f5c19f463f85a218fa96fc7ad0ff94b762c391b506da12ac1d852db8d761aa2323d0d70c8d4b662c2902aa5af089419952d5895a1a3a969c7090049097612e8138a5a3116420452cf82be159c2bd91cb02461b9418ec13705ea0a1418e432b86560a3c1449285a50a048a195c02b21960caa966d01906654b2e1d8836aa5930bfc29380f2a58f107403e52c584420472961c68121f54b0606b8080a57f05842b38121030e472a95ec19d0ada174a95dc56721014ae62b88958a56f075403852b586ea0cf2959c42524a54ac628c86a50db54abe29192ad85f21b6a955c2f30db52ef628a8bbca5530f1419e52a7833a15b42eb52a58a42483a951d2390d714a862bf85eca53f04941468120a53b088494c529b88162e748a4529982de048a94bc38106794a56254848ea527016c012529182be4a22947c4b70d2d4a3679483771e3d4a2e27b8556a51304841668122a50f121405052858ab204da941c6750cfa12b434b52818e1e1eba93fc377067949f6149809aa4f71a048f58594a4f3145c28e841aa4ef0dd419f5275882e484c20d52738362077c09a52718b0217c2937c3f307b949b620081e100e12ef62558bbca4d7182c92452698516487434b86612491499e2c3836c81330bdc04c852101e1499628d80f2a4c706e42c0926123220bdc07952618a4a149c2f842c783ae0b1c199525f82c215ec2da525d86be0f7292dcb4315964966082810324b1) (ReplayFast.packedGroup 6 0x4042b4932d1136242436e85351556073c07291150a5e128441f8aa30d7218cc55745358ad24cb4453430f81d2033408288930206238c07f898d00ba03d4080830f04ee0a0c13d80d10d06294c9ab89090a2614d431a863911222a8c27684a10d721c1441e803900761fc450e896b07da171455545358206238c141868304ee03442a88fea81d3040c47185510c3a03a413b828301a23fac34140e9820a224c4a58a1d0392033408188e300ba03d407485350a5e129c86a86830e9a4d8418940e98646153430e80e9155e1b1408288931296287401c81c90206238c02e855101fe04042aa863b152a1d2429884eb09ce42244b58aa3001e00641a189d10762111430a859c8e930414449810311c6252c50e863b152a00e40e4861d019a03fc4c6805d0aa203d486a909d0e921d3400c873713a202a43d180dd0d061b8418940e9820a224c4a58a1d0072072408188e301fe263402e84ed11da1a0c25382831012037407448ed8c3a0414449894b143a07244768aab0dbe033408188e300ba154419480f50d2e4d843f985a713a22a5413f935f0625252e30e80cd020a224c08188e301fe263402e8551065224c444886df09da251c18681cd039e274455587f30b8a1a0c54e84a707ce00ec857880f0e92037c39b80a8928f24c44488105112603fc4c688ed1556171454e83e70076251c38180650092012c51f85e11541251e0828893126222444768aab0b8a2a74066874b01a523b627686df019a0414449810311c603fc4c6805d0aa20ca407a8101260a0fb4341869726c216242fc880b101a16e4393911511da09dc4e880d10f464d5c54a8909094a144c3f54931819a041444985c30b9a2aac54e803b09d624c43a590ae9263041444983ed039e0aee2dc85f4819b017408288930206238c19483230a9a0cb4184830b057e033415d82c3143a294c55785c31556251c0078019003624c44e88a950c3a045481386c50306185c2ce4947820a224c1f6810311c6154403490890e4e1284253880b15461a0c2fb8589266d24c650e8a53020a224c08188e306520cb40078019003600444e88a950df604543ac8183021a16743188b92925f1ae41f39238925b073c1f68ffe924b04040828865127601740e481cf1232170c47a489b8a8a0c6c44e86da90530fb441485f88d670174493932d0c3a03fc0808103113624249a780ff020223dc175850b1282137c49286b2924f4cb430e805d01fe040405f80c11136242428482df122a241c15b86b5124b48cc4194915820604049a748f581fe04044a980bb1355226602e855106521a5445b8105020616a42d3803311ea2b9c00c801f113123d607f8101122202ec4b148a7913a229a476c01904fe01a40669114914f15441948695020a224c08188e30b52169c4e8803300322b9a44ec6072011226e2a2831b0db6198c998468380ba1a0c556489180ba03fc0808956911f0b7c36647e1833a0632341c0ff02022552068c05d01fe040453a8977017a249202ecaef16ea15442a28329064615542a6832d0636034402e83cd0ad6223c30b86150c1e2d845b58b711122226c341848b069e03fc0808103083a10243ee809b00f21e148c3468381fe040c44e810116ea4cb45b780d100ba223c30b8b6106360c8c194832d0c2a2dac3078b710aa21a4c448889b020a040c041823d04d22a245398929111a236c5438a7905061a0c15a84e10fc1226e827924e912303fc08188a680bb03fc0688b75265a2dbc1948323065a0c6c08188910aba156c30a860f16d62dc402e834d22ce226c453c44708b6227604e8b4091370dbc20487d51f2221ac5b6838b260d21ae3408ae880bb0ca42a88b75265a03fc08088910c1e1a4c18d8323065a18545b58b6f157e041407a854d02062d9422283c510d62a6455b889b128e267c4768ab9056a142c25f84a700b922465ba86ad020203449968b6f0aa20ca4082889116e21a4c2c092eb0abe2db42b585c90d022d941e28a2f113a00e44a5489196ea1b3c357488f8d5a1abc2c0888b8b8e44e2444c5850abd21ae1948323065a0c6c20e842523462daa2edc5610bb5217e2e785e38d3217a22edc5fb25d64de434c85ce81a303fc5af8b75265a2dbc2a88329020a0c6c06883bd078a2d942b585e316da1a5c42f818d0ba617842ed8b25181e157c5b886170d022d84133823b1505217e0808b5f0bc62db41948105065a06745ae817b02860edc488803b1101178e1de83c516ca15ac5af8bfb031e0ef48478acd0ad60d341b7838b16ce178c5ae912d0eaa3e4498f45e3833a04842d585d281a32dd406880e78d9e4cba068c0ff16ea4cb45b7832906460cb418d810316e2034430b86ad0d5e1ac436381f9045e09b485e81fb01ce2dac2f188111036196c3c8c4470139178e31391e10b972db45b285078aea4582073cb750d5e1b1c9968b6f231610649758447083a2db432d91490fde2062068c3290aa22dd4996869301fe04045b8888f16be2dbc55f80f50636040c5b08267047603440738507114e24bc47a84a70d02142c5b685fb25d624b434c882f09be24c2283c31b065203fc191832d007213843c8850b0a0e130c4bd896512f22dac2f185cb06611e465b083290aa21a4c5b88a0b16dd039e08280ff020215542a68889111621ac42f8891056a0f3428582dd0d020a7c2b58b6d0f22)))) (q (q (ReplayFast.packedGroup 6 0x242434c85e50b3a48ec0c140cd8202019449d8103115a041443280cd0032004448886fb0eb20c3c15982b11232043c491811516510c3e081810100ca22b4069810510ca033400c891100362514074868305061b8449d80ff1202003c16e8551065203d42aa832d06261e5c3a88841035e0c3c34c859d075e06040c1858724750c3e0808065127603fc48082dd020622b402e832901ea0c6c484932f0d5e144c30b80eb1326020c134892a835f0404032893b01fe240416e805d0646153436285691136242428986ca81d3040c0808551269e1e8a066c0d3019a0404032893b01fe240416e810510ca154419480f500ce1c9c07481af0d061a4c07090df265a248c56182b1062506be080810500ca219406680670e4e034c49d80ff12020b7408188ad0aa2151419480f506361b8414184910626020c042808705660ac449589511232248c134826d091617240f7930281d30404082806510ca0334033871f10821c9c49d80ff12020b7408188ad00ba193c07486830922021404380df12562544366866f121103a6069810100ca24ec07f890105ba03d407081af06260acc158891912461724072865d01d106be08080651276017407f86e30dba2b0c47a89090d3216ec074c6630abd0386081810100ca22b413b827b1256248c9ab80e481a7033408080651276017407f890105ba0414432889101a614ac27484e512d6253c07089090d5603a418780670e3e06bc420832e861f040c08088ad020a219400d8011128a462415ac34317c506be08080651276224415b86df01fe240416e8103115a154419480f50e421c9c41a83130d6a0a0c30e86930d0503a6032810101fe2404082886500962534024891f00ba038448480cd12761784918884711e9038608080ff00ca2404082886501c2253407480490bce247a074c065020203844a6889101a613944a780ff00ba13a44b5852b12760adc36f80cd12020b7408188ad020a219407a899312564d5c34182830dfa0c4c381875100ce03ac007801b010e25144a8835f20b5038608080651122034c272894f01fe0174274896b0a5624ec15b86df019a240416e8103115a041443280f50096264c49593570d060a0c37e870300ce006c827894481a72244080806512760adc36f80cd01fe240416e8103115a01742a8832901ea1adc419883d107e210488a8277050609ec495868312464d5c48485130d9a1fc432784a1269a1a4a066c10100ca24ec07f890105ba040c456810510ca01742a880f50a6e14c41f383ed07c625ac47a894d0b8a1704448891b0d6e20fc88a827f04ee0a0c488892b0d0616a42ec926880cb017407f80cd116e02ec06980e901c20c149ae8683094e019444893450ff220e439b80ad00ba033405d80ff020a21dc45b80d301d203841828065268a22443fc883d26be266c41d85b905b625cc16c897f001e00644b185270b1216ac2fc88f480cb017406688b70176034c07480e126ba1a0c25380ff02020b7c48482db12e60b644bf810510ee0ad407a85df11ea0fb40d789670b9a268401d84eb061e202c39387f100ca0f542f389a4861f041407f887705cf0fb49ba41af87da00e40ca877320921c9c40280690bee003c00c85890a4e258a074c10501fe017406680bb10ee1b8c36f88f5135e17044d0803b1579034e08280ff00ba033405d8877039e23d408081c912ce17144d085c3268a224415a87f9107a1d3406940e181fe017406680bb056a22dc07a810101c214b4297849b0942129c25289a9134e1a0c4cd866526a6242488a933a81c303fc02e80cd017622dc08080e104ee0a0c13d897f0d0625d49ab890901ca22449a286ab0ff220f4419884101d2143c4d4866b11324d6447a40e9820a03fc02e80cd017621dc07a87f107da1b3447a864f113103962a883230a9a437c31a932f0d89038608280ff00ba033405d8877056a22dc2a880f50202155437e91150f320c4c2dc883f20021cec9af899b01c203943d0934509d6139c4b580ad134e1704007834311ea0ec42c4892c81cb017406682b50a5617d447a80e5020a03fc02e80cd017621dc08085c321aa259a072c6b71121038608280ff00ba033405d8877056a04041f383ed12d623d42e2896700723eaa066c05d0652041407f80f502020c6c081898d11c6224c066830f0a6a1a0c37084a701c215a4996889b12120bac28980e5155603a455085e10bb228fc998855f0386012430686fd13261de406881af024e099a074c0f500ba03fc4c681051126040c47185350d061b84253830f019a04040708569265a226c48482eb01ca2aac28980e907c6012c17381c9143a170c44884ed25450b9e37e87a10e06033c03240e18206238c29a8683094e1b8418780cd020a224c07f898d00ba03d408083230a9a18e45559305039e0fb40728aaf05d6038406e82e705c61b144848491147e034434c800f0032006c4e88a950b3a149a382c5770c77183c811463981d204144498639128e287401c8b188c73040c47185350d06129c37080e9019a041444980ff131a017407a81010392070c50e8a3f126217142ef8891153a242427686b907ce144c91c4535861e03a406681051126040c471805d0aa20ca407a93610a6a2b0434b8589125a2aac3f985a713a200cc00c8ae28a6b01749b0830f01d2033408288930206238c07f898d01ea) (q (ReplayFast.packedGroup 6 0x2f6a0d7c105020221841f681cf210d0376082810110c215442aa800f0036407c49940a7820a0404025805d00ca02f44308067127a142c02f88a9094e1b8405340d18202012c02e80bd020a218402f88a905060ca4196800f0022060429386fb024e03443c1808503d20902033c1010096017403280bd0a16017c45484a70dc203d40d780671216037429d87eb0fe21c1c39e87cf107a0b7448b827f039a24d216ec1af020a040443088a90506129c194832d0b86250430f8921022a02b4007801b030616ac499427f820a040443085510aaa072401e8069078e003c00d8335126616ac1d841cd835e04042e285c112361adc4a040dd8096017403280bd02020414430805f11520a0c37080ff07ce0f8c49a89370b8a245c2ee81c912120bac074406780ba012c02f88a90506129c37080bd0202041443080f51152142c0d7806707ce24d42e089410b8a246c00c81cd01d21adc06e88390e6e02aa0d7c10109be13744a085c11269019e00c81cd00c3018429d870700cd03a6082810110c203d429883e7126a17142e0891b1282445441f86b681cb17144b382bf00724272032c0ff020a21b402e810100ca4d240e481c312ce25b42e2898507ce177c0724065809603fc08088f709c20414436805f00ba22a414186e101ea019448480e507ce0fb41f18985131e261c2e285c10bc2259c4a0896d057e1adc174920281cb017402580ff0202242428488f709c2017c45484a70dc215442a2832901ea0c8c2a6831b02061fc441e87f912821b1499786af0c2e1854392808304d2122c37340d381fe041443680f50b1216ac06940cd80360fac9134065809603fc08088f709c20414436805f00ba22a414184a70dc203d403280cd0b1217ec069c829131d033607f810510da154407a8555014e263c2ee89ad0bbe261c3ce853b12da1f4439e906b009a0f5c9a8800f06a60ebc4c140a781ea20ba032c05d098a012a02fc04b00ba1544194810501fe03d4080810300be02f427080bf10da22c44c880a7019a1e8c34b87f313061624032898f094a1b8c2fc880b26be1fc413b850926b60342066c04b00ba017c05e80ff017e264427081010c3a15a4996889b122a24244a0850905861ae44198841019a0c1c36540cd8c3a017c02e804b017e02f407f8991122a250416184e10d7220ec2dc8833108204042b4932d1136242428480a7020a21b42a88329019a0c14366864f0d2a16242d480650bee263a066c61d00be017402580bf017a03fc4c8891512820b0c27086b9107e20f40808569265a226c48486dd014e03d488a80cd05ca0342066c0ff020622c4082886d0aa20ca49af89830b5a1a543349268814f012c02e805f017a03fc05f810311620414436895d0032029c996924d15cd029e02e804b00be02fc08180ff017a26442a883290d261a5c2bb90230cc2197c30786e7013e2d6a032c3ed07d6263c2d3898280bf012c02e85510652041408080cd0d661a5c02f80651152218405380d307da0fac49e85a71265034e082810110c2242c00c81cd01a6019a053c10502022184485801904fe03fc47b83290aa21a5c2c480db0bf624f42fc880b0e76029a06fc48506d5034e082810110c2242c00c81cd04fe0ca42a886970b121c8c3938737101617dc49e85a71266129405640658652154402586b30d2e1624032864f00ba03fc08080c101a623bc06f85fb1205037e07f81030202017402580c11146041442d80190bf2200c405884101be4d94447890881bf1cec13f80ac80bf017402580cd0652154435986970b12017c3d180df020a03fc07a81011152218447b893d1266142c37181cf07da17e4252801b10161c9c3ca87f100d20e1426e84db01c3002c3d240df8652154402586b30d2e162402e810501fe03d408081030182216c451890311f21b8c0e783ed0bf2129400d880b0b721c9c3ca8069070a002c00087af01a61fac26e91ae81a7012c02e80ff0202142428289090cca23fa066c0ff02024d1c060890480cb012c2a883290d661a4a02fc04b0aa20ca4080805f127e1acc3f9405f809601742a8832901fe04040608905124e1fca025c05d0aa20ca4082810100ca24ec432804b039207340e78919122223d42df805f0d061fcc2d4889d0d29017e032804b00ba040449d810510ca073c47a805f124a22440e489190b8a252427483e70b7e073448881c3123e0c3418880ff1202040c456832901ea0c6c25380cd0156020c042808701be24ac4a887f102621f0441e826d0c3e248c0f786710abd0336032804b124a2244080810510ca072448c805d1276073c47a85c5129213a418593690e69018606d80e3214202aa02fc101020a2194030805f15d5012e07f810100ca240408188ad020a219449d805d01a6033406d80490096247c4a685e701c20c24158892301ca1a0c25380a90202019406680ff120204144328049123e012c4a685e71276017448480e305ba48cc39940e181fe040402e806501a60334480810510ca012448f804b129a179c48486dd01c6036c49d82dd020622b42a8832901ea03a40d7868301c21e5c85588410e6e1b34055864f09421a4c319894e835f129c14190ac81d3040403280ff1202041443280cd0092247c02e80e301a624ec16e8103115a0ca407a832d001e006400d8911128a03a434186e105061e5c42081af0d96) (ReplayFast.packedGroup 6 0x14740bf483386de0c42417c75b0f0a2032415c7531f3a1fbc088833f0b1a18a2414c6cf0ce920963ac8783101b203408848138ab6156433c8675095e147c244480d827647fc0f3480b84b207d22d1c55b0ab2098c36784d5026e19d423885a3052a1a5a404c25703e920161c9846f06d5200e0a187d08ff300043ee88368fe712cc34747df8286478a3e8c23f025a476487f47c1840a477a3d1c46b0f2b10cc20b477580fa0294013477395c20cfa3a8c2ad05b91d260d2812a8e6b1f4c7ce87be8e670ab40fb427f86ea09fa393c4ef0aad1c963d687be8e470dbc1b5466b8cd6079a390c39706d51c7e23c84168e0f1cac0484703840a296a373c7b90f5a4c82366c1110c42165235cc143040a044235ad0ef067d1ace36882ab0d510ede1db85f68d07050c1ba8b8c8cd708bc33c4669888e08bc33f86788ccb0ef43df466386ee05045c6463989a20062317cb9d0c51187e7f080b9095e0d922fcc079202601fa2fbc7d90815179e00392f08bcb1b7440945df814e06322d4c0fd105d14ee2b681cc81cb0724072453787c24ce2195c15f065514d6370872481a715d406945318c164632297c57d266114b6001913080bf18d402f452b8aee4dc2293c57726d913b62b790c882ff186420d417d82fe0c9c0be44df8a2a3f4226bc56724bd135630790048983183c860449b837249c2248c58123cd10be30c901487af15e48e0438f8afe0e3a1c2c2950fe50cbe17a87c0862712cc99b42ff8af24bba078c2ff01e10c462c3836a861f4964967430d896e1e8a185c2971f350c1e2568fda860b0bcc95843038c3207e2175c57306990b7630c81f685770dd415ad08d0b2909fe2128241a39a115c7f141cd833a04920d7c00707020cfa074c3f500e103762c3855e81a717ec2d840d186ea1e6a05fc4d70a7a1352053c0af21263e7c04d406788c60d6a032c58504c604e2030c61304b607d202fc2d105221b142a3869680bb13cc362404b85961a7c362401980ba012c26280ff02020174032890900be012c00c80bf0206030445184a7020a216c37080f500ce0c0c16d88f3014e018448386b7107a1fc41f685df1205018602f86e100ba012c00c80bf018203fc08181011146129c033830300ca242416d88f3014e034c3ba8307020a216c07a80610fd616e406e88fb01ca03444b340e5807a065206ec06101fe040406e40a781fe0404191854d09be137426d890711f623f42f2888b0c5e1b12033c0ff0202017402f804b003202fc08180c11146129c082885b0dc2019c40680a712ce0acc0e480d30a62137c26e890711f603762e085f51205034e41f80ff01ea040429d86b700c2241a053c101020a03fc42d80f5014e14ec1f383ed11f6171448140a781fe0404069406780be01740258019017e03fc08181010182228c141810510b61b8407a80a712ce019c069c4df09ba241c2e688fa80cf017408080ff0096006406080f500be1b8405f810510b6040c4518283014e259c2538067120e03462e1882f1205029e15981c92229019e02f805d0096006405f80ff0206040406088a30506129c082885b0dc203d415b86b7222a20f40e781c90fe2240c4b383e70b8a23ea032c05f00ba012c00c80bf01fe040c08080c111460a0c253810510b61b8407a850905be019448384df056e1adc41e883f0fe244541f383ed039223ec48185c512cd019600c82df0096142402f805d017e03fc08181010182228c141810510b61b8407a806509ba23ec2e085cd1206259c0e782b32081019602e804b003202fc060806105be142402f80ff0206040445184a70dc203d48a940618202041407f885b07ce0fb447d85c11205006602f86e10096017408280ff01ea040445484a7050601942b4932d00c202f4270886d1136242428480cd009603fc02e8065265a018405e810510da006401d8b1e8033012c02e8061017a03fc08080650ad24cb444d89090a12041443684e10c3a017c4548283094e1b844c2801901ca03fc082886d01ea263c1f6922680c71f7c39a401981fe26144c1810510da129c37085510aaa003c00c801112ba1bec8c480d300ce0ec441283430fbe10bc4c4406180ca4cb402e804b11520414080886100c2006c008893300c6137426d893523120ad449c40638096017407f810111ee041443088a900c2004437d801b003201942b4932d11362424175850b0c3a017c14184a70dc203d40318067105620b43f8911507ce0fb449a893d0b8a170448d40678ffa0a0c25386e101ea1a2c417859280c70404082886100ba012c4548061003624cc00c890b01fe23dc0328569265a226c48482eb0a16017c25386e101ea073c0e481c300c624f448b891d0f3a1fc42d585c30f1e20f44a0861f01a1018607f810100ba01942b4932d1136242402588f70a160414430861d00be22a414184a70dc203d403380a7127a018418581c9122e17142e18935125e2502030c10101ea22a4082886101fe23dc28580a7127a0bac0748060814f073c1f6806080cf0174032932d009613048698bfc80cb0414080804b00ba019405e886111520c8c2a680a709be137426d84c1128224e4362806700320374485406780ba012c03280bd020204144308067127a0fb40e7805f11520a0c25381af01b602ac15d873881bb040449a810510c2006c00880dd126646242ce83430c2a))) (q (ReplayFast.packedGroup 6 0x1e0c0c787ad0cca175a9a4c22b268f05cc82e534581b608e43a2533b9d9a0c3c65153398d76175a99bc5fb0b5d4cbe22b92e0a63f16044c2530782d216ca982c37504814c0e1ba9146a3af1edc3dd87810dfe475a855c457215548267c88f8d06b2482409552fd884a451a970c00d25c14bc63049202a5df02b438352d788b24b3e87583b920e9426e84d8658a15723d420487d50fba3e343c290ab23bd4b361ba814321a10c763728ae7063942ae0fd81e5215523d622b88f51f694b162548678a56303dc07d808c863b0c743728cb0a3b7115c204474f8456476c65143398f721f6c48d833925a103ae3a780eaa547002c00048898c0e2222948c36f231124e62c08938a4ff24bc741527d88b61f423e3c7c70fa549de306855ea4e30f14023525f8bf616ca904c13b24111a8635085d09f7707ec09d8fbaa49b0a1c133523f879e0eea91cc00718d9489e22d842511ea45f2874c031005a07740bd40c188b608f437b90750e5a1e0404980c123dd115682c90130f4a462483a814702960a7414d837d08aa43a2901c6bb0c9547fe86a92cca3cf036c5fb51d988b644c420651cb88b644c420451c1834a3032898c239226146be0ce8fdea347133c00c518d878a340a89fc0db01912b863a0878115c12f6e2c18bda955b109455647e3888e44fa232c7e308c93f5e2128fd7145d18e618d854d06460abc31c51879f6e043a8b7d21d0c9141ae11e906aa2cf08e411e8f0aa2c30dbc8f4513d88f21214719513981b6437e86f86f6959b036c56686f68e7b1cf442551318faa1f747c68785025a47748ef50f980161bea874c421083e1e8286fc72d012543662128ac2a1ab066c89d50c988b623d48f746e5a4b21b92860c68d0c91410e2129042a15b1a3433946e5a52248a40af86e5026e048c0e882f525e60cca18ed1cb02c2048c18e8120a1572dec096509d80163442843c64b0c860a447ea506b9bc608e472f5057847243b2555caab0ae2159c7b450378ab6156424286789137092c44d501f8472450280ac00b1a01404e11c92fca00b001c1c09188a0030dbc20e833e9fff15a46a04feb8ac234da3e3c13b0f8d3f962b48da29fc715a46ca4fdb8ad215846e34fd188f213527e6c3bd0f353ef62b485611ed13e7e1e283409123224435485171f3713cc26747458e8a07aa5edc47f07b60db25c9c55b0d9e226435383db07b21af42ab4b91814a02025b8c1fb0196101404080a5011d2dbe102882a96db15a47404b6b8eca04b2574c63d0d512b86064808b03d52b363a180c89587116c11e916f21fd2b063ed8820957f11b41ca836a957340dc2054ab78fba1ebc5564aaf8f5a1f6c556d1bf067d2aae76385631d912a8e86c9230954311b41b54a838ad62a0a0f0c1e103be00ba54ec28b0d2d2a662ad80ec952b050c8d84a8f8ad63aea546c6b10c552a262b48ef6950715a473b4a7f877210324abc56b12ad296e22c883691270f4c38d40f181b6015c02981a700d103b644980ed01e21aba3c9c56d0ad2158476b429f8f260a7a529c5690ac23dd251fc40b07720d623d9c7b3123528be21287c28e2b1c543ac4a1d8ada390a50ac56d0ad633f2505c56d0ad639124b9c0db12e5274687c8066935f15a42b68ed0935b15a42b08d4693570f3c87449a993523d442b28f749353158c2b78f4e934f15842b48e8e934b1094968499f81b6024a4cdc459084a3f8c48d499383ba03a24c8c02b219600c249dc56d1275263e2b58cd6931b15a46f049898ac2344a4c3c42524ed261609d936e930706e4032497f8e063ef44a5497b8e32014a3a2c0c90e8a1e0a4bcc68108c608f487d49778f0607a24bac463047a438a4b9c463012525b64a892d7229525ae11c8967828225967db8110927f0ddc49f49638cfe16524aec41d1721255e2b485611ead255611790e29297050c4a5495382720a1c09a495182de4b124a7c05900a9253609d91fc929708e40964949845e0294048494783f604424a2c23b21a1250622c8fe5123524fe570927e927b04d409c828703051b360ab86cc927715ac2b08ebc8a970e040ab854a927308bc48c493784c604da49ac4590ff124861de892092670ddc1ac4931884a24ba3d4c7a90f920eea497c4c70bed24b622c892b898e3f9a493c37515c20342492c14302ae31da491c45906b924861b7834a8de7116437992d0923f0f3c3b9491d8dde06ba203c4c700021f74203491b88b20d6a48cc1b90271245e29e85470911245619990570aa21222488c5172425242e0579093254a026a484c36f088e0c42483c47b06d524160a18141186d1cd620483bd0e69240e11682cf00f52406148869691fb0a3c2578fe091f30e040ab8b8c91ef032c063482b801a20aa414c55b0ab220a247acfcd0811059618c832702ca48fa479c2ed066523be09c913d026923b62ad855911d9238e35088e291db119c971841691c70b2c36248b7815e02c404b8137116304e40e98182915b055c2f348a9849649f409b48a78ab206f409c82f90be1228e36786a69137059c09b48998ab615642f485bb0d4d224e28d80ee9123156c2ac85e90b761aa2447c5590bfe06d42f6488b8ac2156c2ac853f0dae19f4934867290db15642ff85e890cb0dd4231908490c30f642fe92a0908f040c0808078907f0fbc1b4483b8f5e0d02375c1110dd61d5a41cc3dd0a2e) (q (ReplayFast.packedGroup 6 0x2afc5ed86cf0f162e4a4d0d02b2052341c86c8d048f0f06e42c081348edb1e1c3b681650016056469b819d0ada3f7c6078d3921b234ea3c3d35502c91db60b2800d0d57002c67f420f83660cca0b2c165041e26843c3876d0532161c04181e308061de40dc8919026a0634143902704d20be4248849b0b860f6c35584cf09ea13bc03f49a1841e161c3c381e3010624640dc8135050e09a417c813b24c6100c05f876d0532131c0c687e1031e17ac2e28b9101b603044d083c51aa12e463c38dd11b12116c91a9129106d1e2e7cd86a88f0f083c3c5878696e30f141dd478b8b0e40ac3b6829903721b3c0c685bf0bd51e1e1078587266224bc3fc8425088e353c18883c525211de630484558ad20372107c455041e03044978f19084a3c5439dc57f0ed5083e3b6829b053a131c0ac82390182407c49786f50de207ec20e84250e821cac10780db018a02340658b90841f1bc47c6901f1b92252c82c90570296051c10781ad0ef21e2a22ac76d0532160c39d8001125e1f7421284550a5e3c5a39dc76d05360a740ac8239203e24bc3788425083e1cac7c68b711296416482b91a10296051c10787870f1a1ddc39d81ad015a4cca5b8c0010fba160c3b682990f8e115630784550abd1f1e9988f8288ab183c20186cf0d5e1aa425e84f3081a133c223888a82cb11540b280c124fe3dcc21285811ede1dae304924882cb11540ac87c701821bc493f8f031f1a10944a581651d9615c43b547c781823daa22ac0010fba11543b68a2f05322dc430785850f8d2dc62c28ae1a6623dc2555c6bb0d4d19ae8d78f6888ab11543b682990cd6183c36792da88ab05642638bd11eda3c145f88455078a34f23e3c1b90d9e06342f585c30d511db626387f90dea2b8437b4769a3421d3e87781ae86730dbc7e6430f8702055c94942818dee1e04396841d01b61d3a0b2c0c11edd05661408007001a002c0ac8b7105020034005815902ca0c3c659822f08b232f406d80930e561f5452d415982ca0a042c48159000e00340058cf9182e159c0b9819d02410566003800d08b208e419c87650f0604bc09681eb03ce070414d827902b21db43b4873b0f12083c4d2899b0faa0dcc977431d83f6029403e4281926a05960418403063a0a040b2800b001a001c3e38aab16e34afc60a47c782ca001c0068281063a2dc43e3933b0ac615ec81447c788b608f43e380db01261cac3ea883696e33b2c1878ca082cb03040b24aab8ac215ec17f8721072e05a428e85b5095a122a3a7cacd16b22dc40f44165863a020c140857b03c61d3c0b284032262158c8148aab017e374406d8cb7098e01b46a8926300b621da555c57b0e4232cc223822f155544c618e82810e9e15ec00087cd156e109426387f91a9a111c1e2923f24cd32ce2bd8169026d1d3e060874e8f8f36e49138c33061e35fa3a7c2810af60c743a78f6f0ac640a47b9474f863a109493f4281863a0a043e3800d000e1d3c2bc8007001a002c2b1902919663464006800b0ac615e4814845b22623422659cd07045632ca3a7cfc90e9d44c689888368f8f0a0418e92710f8d4d2639587d5081949c606085630af240a478c85630af240a493891af1dc149c69a79270a5e306941e78c0ca4e315e465b872123b3111c3fc4aaba27237423e3c0c10502158c18e876b9e0649fc20e901f03f64bc47b94281863a1f1c555800b001a001c212858923b2116c11e90c908120a7414d87d50fba1cac7c6881b0f0a024c04892b103ce036c13d81fb050235e42b3812302e6305a140c65b0cb245cc09686dd03821dac14051d99a0e28bc3ee8785196607ec0f382391a2d32ce2b3812302e63092555c9310f8f0c745558cb324e2002c6828d4d1a2a131c3e391d8a4e332cc0608f151dba159c860d01f03f60732659c00d018200342bc8f150ff24d3c223872119652aae18e8f6f26a603023e3c5890f250c76382831c8cd724c478082392026407c49786f5053207ec20e871321da06940c6818f00fe34e40659270863b2aac33590c1000e002c3e385770b12158418e8d08a1831f1c49890c1257e3b7a3e3c5770f8e43062b188888f8f00344178d4f078a1fe448491888cd72aac33587c7000e4d5c9a6856321824d44754934918fd43063038563098e15dc41b840b088e107439090c1045631ba9a8c2390faa1f743958f8d0f0a4ac40f581e7053a0a6c0fd812d04f24d429abcaab0f8e002c3358a2f0faa1f743958f8d0f0a34642b08239256207ac0f3829d053607ec0ff9351800e1624096812f02760704091815917361daa9a6c00b1a9d1f1e335857712621f1c2b18607125e107486081fb203e08ac75447c7810624bc20e8f171dbe407c2b387f903f6435403e807f088e048c14987210d1b3f842a380d68cd715dc006934d26a2158c303868d125e107486081fb203e1f1c63f91430cd61fe23e3c721072e111c2da87c7106d4d460068f170ff2111c3908cb5269f050482c4aaba6a24d3c555800726752aae2c4893115563dc4303892f083a43041158ecca69f4d549a7474f8ac61d3c7665355801634f29a9c00b1a714d3e9a789311ee14d469a690c71ee119ae22387830cd54d3e2b18607125e107486081fb203e3c129a6c00d126120be0068425040a20bc55b4669884a081431484090cd2079a7d9c1fb00fd199600681e71f66) (ReplayFast.packedGroup 6 0xc1419843478b0206e4989855f060b16fc0c6413382c226c408180ff013a11f45f985450aaa04cc18283dd093504ce2078bf302c2040c07f809b1362078c2a881050aaa19c49a5802b074e04cc1a3440f881e05844d880ff02062fcc04d8263013a111c1178ad927e62fbc2a2855507ba000424d882323054fce00393ef17b12fce0b081e3065203fc18d810317e6027244ac1fb2281103e44a816101fe0404081840ea7e315142a684d28ce305840f18329020a03fc18d8103013600ac04e81690ce122560b081e3065203fc191831b02060064157918b08fa22549f981610c2a078c19483230af6157c8bf8567221b08b4423489582c24fc44d88551020a155408183a7005a05844d893f1112a0c6c19181e300320abc8c5844705320d6c3db878122194fce133809aa21b03fc081910d01354fc69f78160868f0064191831b055e18542af834708314fbe0808103087601ea7d0c3d310623e841dd4bf3813619c623e826682c3078c338816117e64fb23b0c0550ec204aa9f6cc0f0c714fae00281411f2d2fce1948323108e2fcc2b9822ca7d33ec49f3c005236d4f968158638a7c7110c1a8416182c20d4c9f0467182c20d4c9f0856901fe040c0f18639013602743389028a7c315442a280ff02064f66243809c82c30584080810300f6211c20e81fb01fe040c04d809d045e111c84c4bf9871640d25fac0030df5058607f810317ce0584320c22f013505869f0858703c60404081816117e601ec4238641205218e25f9c5510a9a11149274161a7c24f645fc858703c6154419480ff02020c8c0818847013a01ec0fd84470886079c5fa8693045a1df42b9881b21fe2fcc1c581610b6918e62a28638a7c3078c4e653df820a040c015802d27bb04ec1b790d0a7ab03fc08193d4a7b7183c91d53d981fe040c242809ca7a311642318bf8912b4f4444a8bd8a7af160491d53d584b6026a9e9c68106894f4644a8bdf06f62b5a521c57f201d221e08280ff110e290a9e7c3d306b1103e04e840f00f5468e2a2854d0312468a9e6c3772311228e30788a2a5f3055c0a68b78910b041407f888492df160c7f64895a5f22b7c1bb8bea910b25bc44a8885009e21ba44ac10501fe22529e5c4bd053200629e4c43f0882155a9e3c1af17432e848a453c58c2607d29e1c29503ae06029e0c7ef23c14a160ae821125094efe2b285b4a77b147424551eb86f616548f5835aa7770dd484252f5a5ea00ca8d5c4b723554ee625984168ff71fdc3fd53b7826e074c09c53b5836a04d40ef92a0a76717ac1ed86daa76312bc25a8416a75f12b4480480b8c26202a9d6d09f074d4dce2b39372a7570bdc05080eea7530b4436253a78d361b6a9d2c3ef27470f3427e85d0a7433d9c2638e84a73f0d541c1539d8ada04829cdc3f907994e66176826ca72f15cc09053958a9201c29c9c4c701894e460cb938f82d604829c6c2f724991b962c386e4a1470a24851538b801a0dd490648f3850a23ca9c4c5ff24894e1e35d932d0d52146427784cea2af206c7c68f9108ae08ec8ab91cc84bb092410981f4837b06f412e41658e1a1eb40138165067d4e1605792eca70701e403e84fb01ad251622b8944a70315e42af50a3895e428a9bfc4ef0a32155a559c00502822acc0885135847244d20bac06b02ea0e8c019420f8376083a9bece7b26f7131c7aa5211855a48429bac58124e617aa81ed03d1ca14dc630681f6a6db3c342638e60a6d7186420c536989e6134a9b2c56d0ba14d8612d867c813f3eb423e825b00c201dc04f535f8372160412c8138a6bb151c269533f86064cfc16e535b8c2e4cf29a4c45b2692024a9acc28f01354d5e246848b09560da29aac51b241d4d36158934ca6a718640fa535185a606329a7c50101ad4d3613c8796a67702bc04e53378c264022977c2a7055a1b6a96dc60b08314a460f3877d1f22019a945c4b70d1d49fe304864b0c8612dc14886948da715fc1ed86d2a4ef158499b52718ac217ec2e985cf05aa13e4362523f8982303c26a828b0aca1a5a913c37b241905460a88110977b2ef41a7513185ee099a894c285051619125dec351177a106286cc42525c1424628b8556a0f704ec375503f869e0d34254928a9ff30dd49904fcd9ff20cf27ddc2f504c93e6e2b19276972708ac8484abf86ee050486845e58a1e17922d4c6e30b510116005804486570c9c19549a1801a41ea48cc583157d2016308880a81a71584069476d8af22012390c5790e41037e2c180de829305240a2903e863b024418e81e682cb0294963415982ca24643b6800b02ca0564664892d87a624b248cc375098e25023b6c93502cb1db40b28007001626842c38b9312da30442638919045e3e6c2128c231fe6309a4b6c58724b248a40db81b1030e25b25c9c76d02ca26842c3800d001632f42638919045e3e6c2128d050ef234224d0c165001626843b68b931a8e15fc0ce923b1fbe345486c8d170c1e34627cdc0db08161f543eb87dd0e561d043c29333018a079c05280cb03f601e26a3c23917ef06745f8c56d17a304947dd812097271db44d08165001605646898cc90472131c06d8745053215fc6a58ff31a8e28bc3ea8bf7172306943f049a18eda0594003800d001605642018af3182a340c67c84c7047232f406d87451a120a642bf89a10ab615a468290d91a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4242ec01703de2d542a8832916b618242b486bb10ba3f2429786951f51217600b8b5b03de2d5435d81010206218c4398b4310ba21ba439c5550a9a0f34953486f802e218c5a58b5b0f7e1e9c3fa801703de2d542b4832906460cb418d90291f9214bc2c0857f16a62d5c5a28b4d0577050c15d4863802e2d3c5ad8b2303de2d5435d85690c12154419489430a0e14bc2bf8b570d2a2d3422b864307a6107492141ef802e2bb400b8b2303de18e400b886310a22d2a431c1ef0c72005c9f78b4f125e2d020f7c1ef002e0414081800b00062d2c56590b907a62d3242ec41d00f518e620e924e83df07bc083924f083a187400b855106520414191832d0636040c8088b4710ba002c0018b4b1596496c21d857321722d145a78b4d122a42ac5ab923f0c71217600b81ef20222d1c9278847083a07ec42e8b4b08761bec5a7878303d2000414c87dd238a006242ec1ef249e107442381fb21f21e9440a83bd151a4a9a0f7c017108e493c30e832906462d0c004822d03f615142a681ef02221d643e58b5b055a006425e84cf077610ec1e28b4a83df005c5a18105020604ec0158acb261a055c5a28b510af6158409b81ef0abd21660048f9290ab002c428c3c50f49213e09d802a909b0f14576480786de42d200ac10501fe040c4378015109d031e00b85510a8a40ac0634641833a4e722e5c10502060e840164535840a1baa268c579002e15442a2856522d64204063c331091502ee2c193308093185c15681f8803b0ab41814017818e02ec1568019003a12f400b804906de151407f854d020602742678afd158a2b2422389b1219e2b6456b83c51f4104360a1810c8177005c573801d80920dbc9a54017818e201c00b801d16be02ec5d4924f0753107449740bb8092031c40389b127de2e9c1bb8ba2802f003c02480c7100e0ca4082832d02060054009801710ba214200ec0c7003a0ea405d814120222d721d4c00f0092031c30c89b116ce4c3c1bd85ca8177007406380ff0206027404d8447045e04b43b287db017612f400c82ad16e902ee2068b68803b0ea44d8801d01fe040c431401d8092031c2a2810501fe04042a68103003a007c426884f017a02ec42c925710a90ea602480c70a8a041407f81010a9a040c3208535003a007c426884f017a02ec42c8855055a13441d49011170d0ea602480c706ee0ea229ac00f018e201c194832d0a6a217680881788a6b19040638545020a03fc080854d0a6a012406380ff0206006c457901125fe038a320c04902820cb406388070652003c08381790a8a041407f81010a9a190400d853590ba219c05d80bd10f614d44404641818e151407f81010a9a040c45288af017602f445d88c10a6b0ab42694049818e201c3209011009221cc29a8b09174e1f5c5c3805b0282221229ac0c70c82404440380ff0206026c117853515f22bcc0a08005245d221601287918e121bb229ac8730c82016c00180ff0206031c04d822f013a111c4d89011100e221c4428ba920ea12f43c88534910b05044424887820603fc063809d088e26c45c59075097a00641568b98910b41bc0964873818e4044320880701fe040c5758b2d1652000c0a08863813620e637d822f16d51e4615680188c83012432080c7100e041407f81030f222e9c56c809b045e00ac09d922e8f23040c07f80c7013626c42a2854d099e2f7c00c46418c821f5c3c88ac500122b3a3ebcb0900122e1a3c8c0c7100e0ca4082832d02064d2c985802a8c83404406343a9a0224fbc5c1404981fe040c32080c7100e21cc024901116f200141d48671888e40ba1d4c049018e201c4318ba927de2e8c808887306a61554007855107520cb419481790fae2ee49258847083a10f40fd8bb50d264f1c5c785fb0b6d012607f81030f220122207c41d24950126439800f10c60d4c06385510aaa0d6c86887bb02821bfc09788390ce201241d493ef081d012608280ff112e01244cc4671818e19c459c483990e61f5c1a980c70aa2151424386710aa20d4c2a287d7090e0d6c3dd86ff025e0694439800f018e15549f783a910722212439c7d706a64f8407f81030f2240bc4398ac500164fbc56b4873818e201c9ef8af900164fbc5d148638fae0d4c2a8854501fe040c20193d88faf4f540634535818e201c5dd43c1888e41d2099cb31025d038e37c812a818f04cc5808133165e031c2a2854d099e134c25e813313622f0c1e9861525d62f3c07187b506b20dbc1bd934b15a9038e09989b117860f4c3e483bb078a4fbc5df40c78266020c08280ff0206006414c8b6110e62e7c04d8263013a08bc5e98b2f088e218c4d88bc9098e20dc3ea87d710361d043e480c70192033c07181b9110e0f3c1dd83c10076196429a885890c7040c07f813310e62e7c04e8447165e2d842a2855517860f741e9886300b62b5492c8b7f001243aa439c13316c2151407f85550206049c4e68bc3165e0f741e9886300b62b5404d809d045e111c9ef4863820a03fc080886310e602f444f4bdf83da211a5d7c575201d26764ce92f9175d2e3e5f58adf175e2f7c3318b8e97e71edc40f90fe933b05040a68b8e8ce340449f78b29157e2cca208c049009a2672207d01117150d1e20e87be82c30034088413397e6058408180ff013a26c40998019082215142aa83dd068d0c162c081b92626) (q (ReplayFast.packedGroup 6 0x1040c08587202e0374063836d030a178434f9364810b00d400881ef165e2cec59280c11671010601d85731f8100fe18d8015002e00d41948269020600ec08290b90aa2151419681830082161c01f4041820600ec08290b906520cb40c180150636005c01a82690aa2151409b803f810a00fc9f7848a807f00fc0204013802600ea00ad011020600ec08290b9006a005c2a8854506520cb400a848b01ea05e4061808b007f00fc0f740f58a8a005c2a88035002a122c081803b020a42e4196858722d606e449e40c38a8a005c2a8848b020600ec08290b906520cb418d826d02f20104045d16b010b267456f8acf02862b42020c1ef01fe040c4ad403f807e022c044901c807f07bc07f8103117e02144b04035806a4cdc2b5803a806f0a64008889e806b0ca401d80350ae60c8c2b7910c806b4fb400ad3ef0075004e2a2854d27de133a008c0110076004c00a80090006172c5674015802600ec57980050b962b12009c03b0aca0ca4191832d06364fbc808801316022c3c01a84ed002a00ec85a841d0aca07bc2a88329163a1a4c8e584d715f100d601d93ef002607bc1c581890229004e009901100764fbc01a800315b62b540f780170aa21514194831b04d2122c572845b047a00da01ac03b20224fbc2b280158aee4f92009c03b020a040c1d081730065004607a8011002600ec0f780170aa21514194810501fe040418d810327de404401a82690916005201ad01100764fbc2b981ef002e15442a28329020a03fc080831b02064f942c2858304ca122400ac015006e021c590803510a500de0828101125200d4446401583de041407f81010206022c455803510ad004e1d9801181ea00dc008803b216a10742b981ef0026005456f93ef2022110c56d8ad515c62b0c572803f00822b6201fc1ef002e15442a2835308b21224061401580764fbc081803b020a42e400b85510a8a122406181030076041485c803324b2404401f8846802700ec0828103158a4fbc85c8114802303fc08180150022004c459411586360ca4191832d161e07bc00b85510a8a1224584845904ed00de01d80f50ae6041c0f7832906460cb418d83ed006e21ec9f78b0f08b2116c5848b1d0083160c9f24037807600dc1a1924e807f045401d857303de00fc22c8ba900822f2201fc03b0ae607bc5d38041178500de08280ff020200fc42d803711f500fe08280ff007e00d443843ed81ea0fb480880c3007615cc00b85510a8a129c1b193ef27ca122a253c03b002e15442a293ef09110fb607a8277007615cc08380170aa215141948323065a0c6c43d93ef122a122c1b193e484ef041c0f780170652041407f831b020621d445a8011158a21ec92c8b0104ca2be411c897c81eb00ec0f780170aa21514194810501fe0c8c196831b020603d4004800516262b149f790b926962c3c24487d706de116448d87b10f6e1fb4396855510ea024c45a8277109e073e2c9859507da073c25390888aab03d400483b383de06264348aea81eb00ec0f780170aa21514194810506460cb418d810315ea000c56793ef21722e2c24487d708b2030c0f78b2901b62d72061c10501fe040443a803511fd01461ba9188807715342aa83cd0075010611c8bd08077010401d8189003100ee07a8b6503de0104599810501b603fc01d8871160a040447d803500021f3425e83bb009a061c4b8403b83de03d4426804116662d9406d8b050a8a041407f854d033a2e0c00486f10e32030c01d805100a606941e783b307a621dc5ec84cf254215fc30a85bf0abd030e0f786f70e86030a020c0f5160a010407a81ef1666036c5b240f581ea0034005800710e62bcc5628b01033a18e2434c0db15dd18e60f7925915f208e45f8430588b243aa07ac0f5060a2bba020c04110d1030e06d80c3279621ba07ac0f5060b0f1431c87a48083041407f8101008223ec01c88708083041407f8101008200f442d41ab8ad24ce207ac0f503de21340d58aeb159a1bec25e84c70f06006458682ad0c2a2c048f78b1d038715f491d41ab909a03d40f7832906460cb418d8aeb15ea2b3437d84bd098e1e0c00c8b0d055a2c047d890d3163103d6426829901ea2bac0d580190de23e342a2854d099e18541948323065a0c6c57a8af9060a06940c6818f152a070a182c6150dd2070e9758b12835707bc00c86f11f1a15142a684cf0c2a15441948af90fc206948b98893163a2c2495d84790afa1b3c88b86970ce503d614c80190a8a1534267861527ae049c0f7829900321bc438c86ed0ea615142a684cf065203d4191832d0636229455e8b0115d62bd414e80db060a1c6c02981a5038606340d5818f0eee044c9a69234860b0f3c18248a58a8a153400c84cf060608bc12c81ef0de21cac00087af0a8a15345758b1d227225cc2238b0920be400418848978eb6251a426c84d163d21ce006887a909b2f8c439884d078a002c44b8b75113f2cfc5fe81ef098e2b3244bc5450a9a134c9b5841d01c1221e22c90749103116c83a4869820a03fc080896911e200ec434487ba0222bca439c29927e20062437c0db23d921761e790ea909b1514191854d06360abc269801883df21741de801703de2d54426856f06a221bc00b884d03de2d5421c91a290df005c42681ef16aa15bc42e83bd26722d6a426c01710ba21345a54863843e) (ReplayFast.packedGroup 6 0x2b561ba8ad522a92e7e1b593bd06d12cb62b28b2c97330fe41ab4b8f8c3200425c5c61500212e1e2b78439069d2e0e1bb800726412dfe057809a96f30d3c5bac55b082d2dae07c80f72725258e4b1867896d30f6c4234b67a65215141b44b6589f611125b0c21f26012d7e22b90fb06ba490c310910496bb2234194d137037246442b6819d0fc24354194812496b708f45a6c0db0e6343fc0498731104520265a6821d101207dc0fa85f9226e2eca446c00d1119204e1858812901308744044b578a2a134a5aac23d25212d4e13184d493a31a04231823d13a12d461ba91cc82db05b40904b4f8c2a47d25a6c24525092d2e2a7904487f705a41fd4b47847a4d224bdc05b12f61bc25a2c58308f22d0e20d8b41882e0db499a851709de4b8c08a44e789ce00e415f880e967f145c1f78114967712dc349454d8a3a0d5a17fc5650e421c5c4ca82ff095213dc28e854d02292ce61c5857908f20daa59ac425001a4364102833f156e1eac3c287f703ce1944314431d8e5a1e0418e427785da0494091828704ed2cce25992c4966302949994b2f8aee42b2048c45901210fee2bd81350742423c01783fb256d25c62be8970900f10744034b2da2d645dc1c58544965318342b7864b26e20b2c03f4b25850a099c18a822c83e7094c15381f296474354091812503ae0412026c04d025501b60ee806c964308ec8d047fb8d02189c3fd8594963f15fc1b4836d0712120408a4b1d8526060258cc05b00410d0e1a189ee96270d341a783ef06652c3e03e828512052c167c584ff160a0492586c4ff00f52c262a380b313dd2c1616780d696030dac99d809d01660ec257cc26300ca483c0514af5a456009a200c40107f6175248fc41d123e17a2579c0af08364cec28d872695df22dc20b4aed84763a2a575c0af15d12b963ac8160916f22dc03e807b25e62b92574c03100560ffc1d34ae7815e106420b807d00f611dc16784f5045a0a3418d4903920601f2572c2cf04592b8e0a1823b15bf3edc0b04adb87022b5a56cc38102ae0584995859495af08ec9e94ad5888e47dc19f4ad187a64882567c5c90d512b2e190832704592b261bb81411f992b16050830b0cf12b0e1c081571f9929660a181608e733b141028f64893346841a287650c422962141c15706f604443aa8f910e161fd41ad8027004a164c2ca8499050602a417385b98b721ce255ed1f921fd2a3623d810093df486403d48fd91fa01ea026c04d004904062ad8101083527362ad81ed15d126c600186f6813f026404f499d84ae405a165c2cb269d26660ef8287020925f616282ed216d25c636785ea8d17188434548a589560d7c45249698dba0ac4820496185521abc17c81f892b726541c691b88e030bf436d46c18d821c024a3c4ab022924a617682768aa70b2c08243eb87d6154a045c08b0ea9246e15581048b17182c2c549158a220f843f845a78b4e40ea488c39d20691a2e13e868a91ff14248a948fb8b3e157a45ac31f116923ce14b84bb1fc123c627b88c187ee045245dc4bb052e1a4a2d6c2f3274d154e252827b0aa50c362d6830d0d2a181c2b4864a80bb408c34e805c916b0c8416882d5024a05e2459c2c505de0412457c3c5124d22ae2fd85e8914b0fc41d7489f847e118c048488d800e002c60a48898aea158492f487b98e231ec1028c5e90ef384c6fa82051c7521d611e823918f90f1e3e783c690e732041ba8c8290e332046418375190d21a6946885b86f60e0478d48578a42121a429cdfd1c0a115c6ff484f8a42026c246484d93de138c4f2484787b204523f3c141000a038a3ebc40517ba10aa393d3ab01e51c5613d80ac8e0317ec2e746398a0a101424a87010fd1172e2598080802310ec00845578b0e499c99a851702290b4e057807905a64e0a2aac239025e3f1c049455182c6059c082454d87de0e641a645458a3a0d341f7835689af105c488841a89a30e5c01744a7863e0a349c1441380f201ec0fd841d2131101e1e992428023004420b43ed969204aa1d9c1f903ea40e4162810486cf05342f3401180222ef2107c011041d0d5e008903e866700449e4432d80224dfa194c01111e50c8e00891fe834700440d1431b8022429a163c01121850a06008914e84ef004416341ef80222f5a0d0c0111799062600887e6822b00442ab410580220cca081c01109de15642ab937f0a2e19f400a8365051616849a14101802215641b68517266a105c476872681ff18dc259830b0d2e093c05040f5845e111c87f40c784b64d02061c1a103be4e5a042c25b01450106008838d08f60d9c1b585590aba004c1a78f8f180e0fbc2189090807f1c54296403b86de0d3a01bc56f111100d62c28fec803300043dd8356802f15e47fb40158b0619ca009c55906c20d32008c01116ea00542a2854d0022134c01a8551002e123c18d832300320abc0bf8036802300ec9f78013083a005401a801103de00fc5f78be716ce116c203403f806a07bc9e880110de21bdc7c88fd3081220c459c401383de00d42a880170a8a00542478013007e006414c8011055a01049e886f1010a022e7c88830808307bc00a803500222fbc5e18be716ce2cd414090c8807f18542094015802a00ec191831b0026006415784d10646005418d801300320abc081803b020a42e400b8035065209a4196803f0ae6))) (q (ReplayFast.packedGroup 6 0x232e0d89374919315d493b48c785424d42462c2871251230e2788b3e917f12c447846cd89e6238a0dec581037905260a081488a23001436644e5800e2472191d13706450b9687f91490d02482c31386550b2a0fa427282e5093a0d7428891528c7f15cc84f863f0bad22f611e8ef8917339a411c8e5a87ff0ffc0374867830605f4143901690a715fc1b5484d81ee144c551484b85f60bd404d455581b6155228fc51d0a3e17c2402c8050059212628e851f0bd121161f985f08beb3ff42fa4805822a12bc038806f03ba0c6a3f9c42527751fc667082391a491f5e18c817886ab14341aa4497892e4e7a3cec8530f3a3c0c22c8f0a8f3b116c2318efc8d67384411d8e3a8c8738c411d8e0c8c73375411d8de28b3706848c5446583fa080414b4355892e0d541f084650f3916661fa802e8357182435d8be30ad2190c14881ab059a16640ed81050556166a00dc9d510fe006c45e459b8d76182436a86a88b3318242b486bb0c8618e42cd85988d2b1ab428c86a88b3715a42cd90288b3318e430485690d76190c34a85990abd1a56444863881fb03dc07e88668cf7075c33d46398ad21aec31c927f17c6182432182910d2a173c27687368c731aec2b48be303560b343048643052218e435981048c7306640d544db89b618e239bc5470a9e0f32399c4f1099e15041e64715a22a14da365c4f10a2a045234ecd691b1635540ac8d8c8d33001c56145a789e2145c26743f99c520f4c6b141ab97c615a435d85d10c12190c14881ab0d3213b429785a6835706ac2b486bb0ba20fe430486430d3a13c408a84ad082e133a34ecbe3045215a435d85d10c12190c1488aab265a0bcc2ff81048d3314f40d585690d764e6c2e846538856324c0a18c7280a3002c028463587421c5c9a38173216512d61cf90b5096a00b2181c80504b2161418146338a2a4d74247424d84be0934082462d91fa105a10ac215043604122f2c7ad0fb62ab22f0c6110835172e36a933e82d705ac08e45c18016334a2d1c22b00fd14e62c381348a67185c39945098af20e2c2b285af09662fe2282c6bb217d1376057802c885b168c607427b8e223e74023834101964c9a031c27b085a018c0544271827205ea105c1df02f5012e025857d04e2082c08f80818102124e16b934e8857318c75e814d1d390a5e36e904084e318cc3f9420b852218d4348411f89760a5c34a40ab8dba0ba428787a081133a9463d81571e1d017e1e292208097012c02f860f0111017e025805f0112181c18580ab063e0b5c2e5869681570c2c02f86c509f2140404040898b76157a025c5bb00961a44316855e809716ec358867f063e09c414b8291052a0a2c2e085c30abe047c316928b0d1e151c24984ad09661b1402583490d32185430b869d0e2a0224055820b14aa271452e8a6114d629345328a6905660b640e383e509ba0cdc282840517ba1e82105c509041629f45408a91150a10ac545450993d627f44fa89df13f210ae1f283370fad082e0e3810904162a9454b8ab115522a7c20283371d75082e0f28b81041502ae07d88df11ae230c472810903ca2df2044c8c50a120224055842b0ca62e54604442b81f622e446c88dd021210145c440ab8572143c36e80ab038e17942718a7514de29c41f283370855138e36e82df24664d32055c6dd01561b2c424884b222a06fc299853909ba138c4f8453993ce136c4f145338dba1fc448a83e513c217844dd40ab85be0b944e340898a1e1b7405586cb109214cc04489c1137e13741f287f08a6703ec2998539119623444698337141d02260e3850f01561b2c42586dd222a0acc466801f011102ae16f82e51489022628786dd0d9621144258737222a02ac15980891489142636e884d038e231c5338a5f11aa294428484dd07ca03ec16f82b30f41213636e89cb13ca213445f89f705ca0f9407d88fe918f0ae40e38109118e29cc54388db05be142407d8968918f1b7417288c7154e2a6c470850909ba0f9407d87a0918f07947558eb31d5e10942048b9d0c49231636e88c514f2295c4748a9313b203ec0e381090415231636e850f118a291c52789bd119e0b9415981c701f64102462c8c5139e27244eb8a1113b5231615c81c7021223244628a77118e239a464ca7b11d6231e07d85e4918b143c2028ed31712194c53682df12d11c5638a8a17141228f451d8a31143e289c51b81e5080a0cdc78e47158e2a28345108a03144628645088a248e2b1b7446288c9146626dc5158a39140e03ec00f84e307ca14248508714918b1b742878a0507ca231c1f286dd066e138c50788c5142603ec2154a0f8a1e1b74172865317c2418a502ca29145a283c50d8a051423101432981e51e69231e50888c7146a0b9432980fb09ba418a5f8c61904ae0c0c0fa4bef895612b493b44898a82153c2444beba56a420c8aa4be79f460eea5f1c6090ad2480a5efc14312c92f662598313243a07d25e1c4c10a5e40245e184d497af077c0bc4aab8c122aaa5e9d353060722cc1814bcf88724b6a455c57511552f3605289ee979308ac7ef8b93278619225e1c5610ab6156418393b924d122ce9db813925e622ca5dfc56500212ef610c935a9777106c20c843588e610d408a4bb98ae6087413b81f4976b182c2b78010976715642ae86489753130c287840c974f21ac3784ba38ab6) (q (ReplayFast.packedGroup 6 0x308c16c841d14da15840e381570dd607ec1c0877485b315a461181570dd607ec1c085590ad61584970844706224b2c97184b900f905562ac8d4105b207ec0aa841d146d0b6616c86ea82ab055403e42d9827614e40158155815e337c0ac8cf2822729b436f8561038e29b452f81430276055410285690ab615641178137022620ac20e842505b2105c688411382aa15840e38a6d14be050c2ac813b045e04dc687855b0ef61f4c089823d1a2e0c2468885e5102a19a2089c1550ac2071c5368a5f0286156409d81371a1e334c5468d1102262ab252fca6d14af08147cb42d985b208e411e8d0f1a2211e468b42d9845e0b6469a8d1119b608ec51e8d4285b30b645468fad1a1e08ec69d42d983c6334c66c823b08f21fc20aaca6d040a15840e3837502261cfc885841d14be0b64117815506ea156c0a18a571a210b66102855b22b61bac3be81431f220b646884a5f94da1b7c5368561038e0dd4089910b083a1cfc102822f02a2055608887551f221fd42ca867f0d0205542ad85590cf2105c6a142d9882e0556223915482a315648a6411394da08142b081c70f5e1eb43ad87850222044c0a88fb122b6050c0aa82b305b206548248a5f15f62bdc3cc4a6d8ac2071c2ac855b247615a450a8d0514da0dd45384a73883a2b9a538c55b000240bc3d7873f067e47e46804a6f845e08ec11c8d07147a3342536c5590ab648ec2b081c7142a33fc2b48d050df620845348d0114d7109451b4a69951a04041848cd1088e419c6834a67888e4bf46804a65840a298637d8a5f8ab2209252ec0af09ba00c40ee817b062e03ca4a4c135026e25240154a578ce2105a52ac4250ab228da529ca15066a15a42ad855903f648ec67f8c1519a202bc5468a5180fa293e03c92e316c91bbe006836f0dde442a526c6a524e9291e2a389ee948b099c1938990947b4a1c185903694770a640c64a39888e4b823bac6ed0e121dd251bc001156d28d60fd86ea94671eec5d14a31828608fc4b24a2d8ad215ac69741d58ad2308a015c0310056075486548d5843e2352515c457084a490c514c3d31991289e1bb92fc94433e9c51048d38ab2041446981b5026a26649d94a21a55e0db235bc7a315d509d60e38d2119e2156c0fb81fb03f208bc22f856b1a5a00343c985590dee1bc47c98fd3031e28bc0c68d3f1992069454691e719b9071e0e3845f0ad634b45108782838f117c2b58d2d001a3e543c9845f22b608140f482d90ad634b458a8b111fba05840e382b304ea3eac3cc430988f20402160c79308be15ac696800d162a2c442ad90eb0df60004906844708ba112c40a830906e2105c3cf8d4b083a20d43a881fb1f2618ac16086b6935b06640c6482799ba28641b940f788be15ac696800d0f26156c2ac80f71f5a11f407f8679045e096c1b986df840a450207bc45f0ad634b40068cdd01ee33c2344cbc30d9e41cc23488990bfa068222fc55b0ab2158491d8d02884f158469f43738ac23482184c3c3085220ea13ec42706e60cfa07bc0010f76440437b87430f5e1f3437d88150f26156c99090eb06e60dc4223845f0836105c25e841d07761b7c1e180c525ce1e7c4138835134e09f434440c581ee03e4062427d861209f435b862a934f18a431282bd0d6d1b7e36f86e10c49255e029808f00b202940164793935a255c1e28793001a156c2ac8a271f7a46243d2800106de10743e68369079e0eec25e841914a6131c4d34a2792ae0f147ed879312ae00341e992e90f4a000451187cd14a6289620283ba9447156c97491f90f49288600686fa943f3e548964a1b8ad215846564a1984ae1b2a50bc45b16c51b2e2ad855920f103d62ac83b301ea04022a9c4af0d950bbe177855294270a1c14693528933156c0fd9109093121b62b08bfa8b4f154409a41d18ad2156415482a30d9a041443685ff0b4e17ac0e885d49423156c144828f03e9283e2b88842941b0e049494a09831a06240fb4a078ada15847634a05854e09740824a03a1be00043dd835d009e43b24fec55904b20ece9db855b07664bcc0fa49f98b0e236a2a2c3690a8a0daa4fbc44300f927d630b81f90d5a07dc1688285020927c65de81050426091c83049eb8c4219624f2c38908ce0daa4f1c45b16991e463c8802693bf00140048c1893b70e2455049d985264bda4ebc4c71e6d273e09c8953127a0c6413449cb8d02116c11e909b22f92726117907a938f111c04749c5847625ea4e0c0db168d26fe3c0931480d345c403449bd8ada3ae24ddd1a711c51e2e2ad878a936f08ec0a1897b9f72456a4b4c23b11d522f611c88bc8f172f6c367878b01cd259e2b980770442258605c834e8c5b18b403f492988762bba48ac20511c523fe0ab81108c97191432584b3243923f6340923721fd23c62428747267602bc29287269017202c12c88b303f123ae002896691d3147492e429f853e1ada2abc4ef25c6155a473c1f704ee4f12472c3c52009088e11190e691c7055c0028110909b15cc5824407884a101a081c55b02051b769c381aa8c731b7442644a191be18e2031c4a100c5238600393cc90e7000c4bd485b90b621ca46fc08320d518fe31f902c91bb075c83b48db871a2d9a46cc61326c1235e30b89608d83158436048d588862ca2469c581276919ee146867a91a315d45f748cf8c0e2cba466c57f2365) (ReplayFast.packedGroup 6 0x8b450c898f0ad634c469485611a5a118c34082c118361b2c11790ff10421ee4033836f10321fbc3f690fb1432156c2ac82ef027604d41969149083a105c20c8515091e153c9d8835da56e00ca196c559027604d42ad81fb031607da177c3cf0ac215ac696920b0be64c4a160c15723d503de04380f7060608b602b856b1a3503de0438057001a0c0c1b980911a39021e04380f71a1e15ac6868131801a02460008a70810f03dc1168057010e34747e5856b1a52050c2ad875d0ea605840fd82ef03ed021e07b822d1f961d943dc87ad0582021c0068ba2810f0b0407b822d1f961d8c40f875d0fda1d943dc814300ae1564516856b1a3604c422380871a621a0490584630cae02442ca85f3131e1b1c129837b183617a48f8933a810f050c7e5856b088e492c219855b083618743b2870d0f721624083855904ba1a5c33c825b19ae0cb460d817d075623ac1bd8005004e07ec04381f7214a257a196c32d06b215ac1ae432d888e156c2ac924b086618742c4825d0d2e19cc083836f00d7492c219855b08360cb428c825d00d601dc52681f680d700b4018806b02f50d761e98cc2858308b407b82c10a023f2c3b287db0f7215ac40b8a7f06b9205e11680f70582015c68d850108b2115c4c7809104b634c2280c56b1a550b067e586ff001a29c207bc7930ac215ac696800d01ee109c212892f19e103de2b08d371452015c1b980f705823522238c001104508b6116898900ae0dcc2388561045e00746a544718ac215ac696800d1a6e08bc2ad805706e607d40fc82c50f2618742ac84270a02205c9d788bf0cea0bcc2388cdd0cc71f644d244719a5a34dc97e836f03f610943318c2108e2084c57580af020a077401648bf9a6e28ac6a44817845e1e4c2ad805706e607d40fd84250cc630842ac88170cf2352411f909319b9205e0fd867f0c52205484987db25a23372280c55b0ab2111c22c845719ba2b146a4422d845e08b4280462b82761ada280c55b00ae342c0fc82ad1a3108b61178057028608b428082e30f4e03442eec3b5271514062ad8d1d03f20bbe1568d3c85c73e3409581a50fea3e442ac837506b2164c1e79122845b08bc2b580571a36071e2ad81f902ab0ab469940ff8ad6306a048c0570ad6050c2ad8d1b19ae07d40fd8f970ab607e400280a71835015e2ad85590ac215a42b5923b038e015c04880ff000a003460d8a2d1a1a050c4bf897b19ae08bc11d80af21262dfc698848314ba28f4238847d074e152422289ee81ff024402b8561038e28542ac855b247633e42b48d05111a15ac2b0815519fe33942b085690ab2156c91d8cf914de341407f810106122a342238d0719a243fc410872f0126036c65e40ff8ac215a42ac855b247633e4537856b03c634040ac8cd1015e0b8c17e8285164a08b416882cd1206121468480ff05de414217ec55914a10b8e6829093147a111c68381fda1ca072656090fe82ab22341ba8ce502aa08bc11d82391a0e3344849847d14cd055665e8353111a156c1e990f306b206943db87bb0e5a1e047e986ff03d628bc09682991a0204ec0c686b725da2cc4668409180ae15840e385590ab648ec2b48091001a341465e815506ea0f4c1ac87b103721fb409a813b1a1216542c986810be625c4683415580ae024400685590ab648ec6728561038e46441178cbd0ad2341467f81551a0229a40808a8d1042111c668872f133d055602b8091001a15642ad923b19ca464411785691a0a001c51781590fba294c899409180ae15840e38a15145a02443c18154812302443c281559272456a048c72f0ad6001460d82050ab2156c91d85690ac2078c40b815501220b8c66b88b7083a07f40e442e3888e208c17190671a610b8e22381670e5e078c0fe8903014a023c66180db19d507f622387db0f7210742048d2b08f234a4098c831198502460b3813b102e1f6c39782050ab2156c91d856b0ad215840f181fd19ae0b8c6988091083a18ac31486b10cfe19e4339822f22b61dec3a99103031e0bbc69492d1026234aa177c36d06d6148c45f85dd0ba902460b3855b0ab2105c4818d2b014a0c2c0148679062208bc0488d2885c708142ad89cb229247dc69541fd815e424c4818263083a07268a48d30826304ec40b82050ab6156420b841b083a10cc8a486971a6219e4339822f026214648ad877b0ea6440c0c78a4d031905562b580051836156409a8137005608bc05280af19ae33ac034d3331985015e5368057145a08142b081c70ad601a4686811382863e5a034ca6d00ae299451640578ab215a40898561038e29b40aa89631a2a08bc09b813b0dda1d4c088820103fa043c37887190272069400093b7162e2c6c5388d3919960bbc1b7838106fa0da41e7805500ae0724171806885df1bb43a9810f031e04440fd80010ffe1ebc2b4855b0ab246248858593077a10742f9807f00fa17544ec82d70a02041417790690d8a0bf43574a718f5e1eec7fc4963845e156c2ac8143047608e46a68cdf147a34e41ba8001205e1ffc223896282ab15840e381130ad2055468a8a6d0eeb050c9174155822615a40aa87751a722a340808cdf088e297e2b48ccb227233ca3bac1130ad215843ba81c6946f111c8fb910a82ab044c2b081c70ad2055469c877586ea332c16cc3d32419055608985691a8229b42b081c702aa)))) (q (q (ReplayFast.packedGroup 6 0x11c48af848a88e30dac2578030865b350c340800d0b12156c1b7928b0b2a1ff43ff87ad0eb6442c2138111083a00a40fd8623065a0b2e4ff82cb03ed113e00686ed0276050c6888539034a156450c8cdb001a113c1b683cf198e1c6c677444f8fda350c3408559089e122c5cf836f0b1e17cc424444f8a7e12bc25592f526ad109e08881fb05f910063f687530702055c28885e6865b00342ca87ff0eb63ecc08840f5801a0e0424c8ad88067054407b8427065a113c2ad841908ce111c2ac80330276055c0a180f5080208bc1d98c1703aa068468c4401801a119c2b484710342100468c4471888e15a40ea8c2308e243fa0eac5590b3103d607b8a8d0ad605445168cd71a1a03fc07a88210e5e15644a4403381ee0544213832d089e156c20c856b0ad200cc26581d51a6610060068d4f08e203d20eac0f702a2109c196844f0ab6106401984cb03aa111c546856b0ad224746a741d581ee2a342ac822f0766346411f8ce28067054407b8427065a113c2398467151a15ac2b4855b0ab204542e58033045e07d40fd81d50d021b346868ad90802305a366c1510d02156c11781f503f603dc5468559047e263c56c8c1308030e4441f41d599be08fc68a40338b9603dc213847308ce04540a8832d089e156c20c8447151a15ac2b4891d145a337c68a800d23f628c48c387650eba07ec0c787ad0ea61fb49a981f705da1b34136840114220a1c019879b077a209a019ca2d06de0e0401981d4923b156c34090ff1032208c3a987ed0dfe16540968d0d0702058460b81fb26a607dc87393988b9703dc213847308ce04541ec855901ee0ecc122842708e6119c08a832d151a46d41c880b913dd113e2ad841908e6119c2238559089e04542e5891d0276055c6128599872216641b4491d8ad634c40068559076608bc2ad8419089e2a3467084d31f2e45140fd80a526b64b022e5ca8d1aa20f642fe82ad0b9642ea423c12d0e9f07ec1179352889f132c6a8432d82a2162407b84270ad6041c227832d1a62003421b8a8d19c211cc23384470ab204541c8836912be0ecc666822f227233d2196c0f7089e109c54684df083a11cc23384470ad605442ad85590e9e1a0448e8cd7100634341d980f510321fb43f791490c4a07ec19686b103ee1654905919d06de17cc08a836907ea0fbc423491d88e6119c2ac891f123a0da248fc46708e62a3426f891f0b12041c21b895f86be11cc2338a8d022a0fd4017802d142605ec03b831904da4d4a48fc681083a156c2ac83b301ea208440c87ad0fde20ac3df910b0c4a07ec1de836f0d6207dc1b4919d022a0fd41f98847805e23142ea474f82a203dc2278427151a11cc2338569145a337c3a78d15108e46d448ec3911239211e1af847308ce211c48ec4370229211e2ac883f87b20da23a7c00d083a2a342ad8127028647ec518876503f61eb49a981f722160bb41b7826d14220a1c018444f883a109c22380f7151a15ac2b48151089e050c1ae8663145a337c611874f23f5198e0a88803131e0d9c609444f883a15ac0a8844f1a62198c612444f884e03dc54684df083a11cc233856902a2113c5168c230cc7003448e444f82a215ac07b855b0ab21a041b980f5104220643d687530fda1fbc31286b1089e03fc0ab912f233a482c2ca818f022a17cc1b7883f0ba9113e2ad855922160dbc8ce884706d10dce1b98d0c884f040407b4373915a305a1aecd311a9a30940068381093223e213ac25b147908b6212845b212905462b080f71a96015c1b982ad04e903de04380f702a2109c116800d1fd61e4c11685610cc6113a116c5610ad634b20a8c08702a20d74116891f04b215ac698491f8d9608b2471c8e3221e45421aec151010e015c2b4891f1a460d746a6491f923e054407b808700ae257c68f835d1a85257e1ba800d0ab61564212898713361e9c3fa895f1a4a335449b82630276165433f8a390cf1257e50c835d19c1247e0a8808700ae347469d835d84b21b2a0a8c0f7010e015c0a88d1d1a6a15a42b58a191a7234a466c8681084a116c90087d510360d720a8c0f7010e05445168501045a1a0422b86cb045e43fc87d88210f671f6c53f415181ee021c02b8569001a0dd40a888171a3e28643d98cda902f109499747b38d020dd423180670f6e207c1aec8170cb105461ba8d231a8228643d98cde81ef021c02b855b0ab203dc1778569001a05443c98d231a7235341ba8a1919be118c41a8beb210a1d643fe83bd083a105c20c8515091e153c9d884ab104e04ec0ab81d506ba04d2413c00d0ab6044491a859303f6063c2f981f70d9a17520a8c2ef01ee054469d8561026235220a8c56105de0cd404380570ab605442278681104e347466a8375106a1ff42ca813b02ae1adc60c48358ab61ee43d68a3706b5209e50c8cd906ea209c3dc87ad06b6442c223840e904f0dd4340800d0ab21ff4410858f0be61b2c11790ff0cae111c363891f2495113e02b882682a31584177800d010e015c0a883731a6e1b2c11786f70e5a33c44b98cc882a30bbc0438681089e118c1ba91550f621edc3f6881f0b2a43fc1178150889f1a04177800d010e015c5858b071a3a000441186ed0d9608bc87f844708c2113c925841d0f4a13a67ce87ef0c4a442c274837d0f3e20d44d348bf8bfe17aa40bc22f0d950bbe07b8087145a) (q (ReplayFast.packedGroup 6 0x4cc20e8367182a059467f88ed0202137c0a881010ab215241c8895f06d1059611f846302ab2fcc8aa415188e6467408a4133847e00cc0348a1508be156c20b84470fa243fc09d814d104230543dc915519fe07540f78d0880d7015c01985590ab648ec67d8a1508be0c2467f837500d6105c20c8447097a45543da8741197a15642ad923b02660a6489f8ce48267156c12e84470ab207dc0fc8219045e09543378133020a069445f406b8ab2156c91d8033061233fc02b8cfb0ac2107403a800f00d607d41898679088e32f41e98033142a117c8aa87b70e5a1ed480387b10fda0dd467280db2482438c0478053025208cc0e7406b8ab2156c91d8033197a054409d822f061233fc20e8075024e015c67d8a15066a15842198ae9014a01dc0fb8155079e062c03541558066285422f837506b21edc396933319c901ae2ac855b247617c42f6866f232601aa0a8c22f0ab2156c91d8033061233fc50a845f06ea04b43b280f78f720d641e98cbc80eb00cc50a845f182a05340d782e30f4d01a601985690ab6156491d8d048067015c07b81510ad200cc0348a2d1a4615a44fe8d150286003441c856913fa34540a1800d08e101a6019815101ee015c03a81650586071c2b585890ad209d466b89fd1a1a050c117824904aa04b43b2872f19d601a405282fd043205520e3c56b038d0b0e07b83090065059607b81510066015c03a82c3001a0dcc24586f902c9122e1b98143001a1d547c68fcb045e11c62ad81f5089f07ec7cb43c78eb61bfc0b2437393fa0c24688435d8f4e1ebc7c6875b02c90b0e0068a5482cb156c0a18fcb248e058203ac56b1a3601d41848d1f0ad6346c2ac81650812111c377836a82cb15ac68d800d0fb103fe152824c80eb156c20e84250e3e347a019c56b0ad2054402b80331a46346c692800d0d0201d40b28c1880eb015c01980f702a215a42b58d2500ea347c5468cd51a46346c00685590202111c4018d0b01fe2e9c20e855906de0da469383d903dd03fe02b80331a4a05442b48d2301ee15ac03a8d1f151a335408084471006342c68d855901fe21ac3d3910a81ff015c07b8151006615a46918d250ad6346c03a8d1f151a3354080844715fe2c0c2ac836f06fe0da41e78cc10d02003437d86f50de21e943768821200e1cac32a89570a2613a203acd1b001a348c2ac85e51a46346c21288ad1832003440a914903f6100c68d8d2305fa02bc1168cd4806715a40a880f70ab20cb403a8143006628b41618d4c81531f542c691188067054403a814302ae04ec196803301ee15640548c2501fe305c340800d14320ecc609822f08b617944108658815315ac0548425001a15642f281d11a2e286429c802b016e2e7c000836f0f5e1cfa0e8c821102a15ac2b4855b0d02452431281fb0d6207d40fb82fd045e284405790ff0cae116c3638ce303a21a9a054c5591a6234343408a190766335c117845b0cb22084397894880eb0cb4019856b0ad2054407b807501520d746988425001a156c2ac83730bca1d640b081fb03ea07dc17e82ed142202dc1368b9f0052062c29c4373815e0bf40fd8b8d06de0f921aec56b0ab20dcc1ae83c687cb122c8af43c78ad615a42ad80af075a0bf410c821302ab04142b5820f02aa26b21b9c6810ab20dcc66b845b100634341d9822f21fe208440c87db0fda48042ca841d06de0dac5cf8547095e27ba1b9c55906bb00342f282cb8ab615643ac87fd1042044492388fc815303dc03a832d006615a42ac8a2d1a9a02a4161cd1514320ecc66f822f08b6003452f40a9945a00342b4835d145a003407b856b0ad202a4117896503f602bc17e41c58f5a1f6c8df910a8153156c05381f880eb0cb42b4815101ee015c2ad8075145a3534611800d07020b0c68a82cb0d0e1a141b98083078e08bc0fa81fb02221a643aa870b1f1a1fd401280270dd2164c1f380a90b7207121e3c381001a46848c389650eca0ae4386820d004e4d9c3c643738ad23454516800d06bb337c1a2c6f923f50b0e2b48d4d001a156450c83b319be08bc22d8a5e80eb0cb42b5815101ee15641618d3101fe01d466b845b100634341d9822f21fe45d4410407582a215ac1618d310d0203fc19680330ad2162407b81070ab228640be8d0d06ba0b2c1b7836b25aa01d2165c0050ab60d142ca822f0ffe225c0fa40758ad6108c07b855b0ab20da44ee8373122601d40fd8623059501d650c8d0d0ab623ac4e1822f00ea026c1d691f086e70dcc3a5874d0f9e20f440089e90b8e4d8c4ff4373a16242bc4ff82bf0b9226e21aec6810b12113c96a846f13e6111426c854909ee13ec27c83b113d2244c4ff89dd21620f941e3874a85870cb4019856b0ad205442c480f7020e15642128373143205f41ae86810bce2b1c22792d508de27cc22284d90a9213bc27d84f9076227ec48989ff13ba0b0c1be837f0986203a227c36b25964a2c97189f286bb0d7468b4373865a10940a8837309ca30921b9c4250ad6054407b85590bce304c22d84090cc61f541b987f510360ecc213c22f11f90cb6019856b0ad2054407b85011ffe350c0068681065a307c0b2c38102ae2b642ca81fb02ca1ff2196c00d1a861564227832d06d6111c238848b19b62e7c40184af1a22109c1d98755045e206c87f448b8ab20da44c984dc88e315641b583690a3a) (ReplayFast.packedGroup 6 0x23de5a4812c8cb3147432c83dc874f0e9c01744bb8976240a460c727013922fe0fd827a912f0dec7df8adc89c3148c270486b85ee499241fc58124d500661e98018907b067431f467d8ce62a7433e47fb87b641c222ec3f5066510d663b8ca50286319a1c3c4850145004e3fd899512b60e3401780130ab60fd421a834a86c710ec413834b071a1fec21d847308f60d2c1a8838706be0d8c2ad8bbb08ba0452413c43b16ea0d4240cc6190aad2046052802090031d543fa920a886b10d42cd84d706c91fee218838906951f9621d8b7889e31d3421d84f10a2e417a3e7c4f109ee10523cfc56b171d1e3608a84ad0966265a3a6c43b08291d2e2ac872f8aba004238fc43b0e3d117627a845c89e715bc305908709e62f3a38fc38d219d1bbe46681148d9b0e1c1a746a5870e45ec1a5855907de45e2343c8f700fd1a161cd81148ceb382c6ce80db1cc919be1c58b868cdb0e2c27646638af245fa32ac5792221194e30a84cb2339180e2b085790c064592317c3c90736436a0e4c5891a2a07243298d11033a19043128ce7027607ec263929b083a412c85a83cb06de27bc3fd80290d6247242ff93648393345468c80690caa18bc68886170abe15fc1568d0f19ce07e422b8837045e072232acd0b19f2345410280691a321a0432a8c17122a055c3aa87570fea1e043fb85950b2245f4314836f06f617cc669841d0692343c36983c90796214c32cc46f0229195668a8cf90caa334c4e586588cab33e468c8069197e339c32a841d0cc6343c2a6c38d119a214c2a691e88cc734541029149102a1f6c8ed86598c5e344232ad0cf213e45ec1fb839f0796343c2e583d321e23442329cd190ae62e2a317cd190c5701a45c54625833a40b2311c56b1715187e21c81aa8b97185408a81a108ee106a2e3c611002116e61c6917b00ee43a22ccc0af22be4374016921903ba4e522abc587082e155c20d42fd8af24cd417e836a8b1f16149bb84790aae105a2c6c005143d144e1c684ec88db002c0038c128857194c215846d02ae3bd2280c02913dd13a69c491c889c319b4956445d80fe117403d44df8016001c60844c9883a0c72261c00d2029129656e912508bd126600390ef252d122e24580090006318a245ccfd000a306a238c00d000e319a236c1410855117e0a6859288bb0a3c30f440f961a27ba1b9c16d02090c4e682842519f90c1e1b4836d0902230217ec3930229056e0ad815d02090ba6183828b16760daa07dce27084a388a066c4a501f6033205ec0f909c21e7c3f280bd0a161322171c693117612b405042c383a63e2215eca8d08f641b419884d684eb115c418425d8b424a3a00ac55b0ab20054934867c84ab2dc403441ed9d2228bc7bb41d58ab649e20c2c2a1030907462ad92ad25de07e20e3c5230db50616166818c82d7065c0b541518ab60a84504413385420412081c463227103de212862f21c901d62ad8559245208748a5818503ed01a60348033142a015c2ad8559247633ec0358d01084a075409980f719fe116422b8cd11a0e286412d8cf9212601d207bc151006615642ad923b0ac215a402b8cfb08be285407b8cd104ea341c034806b1a02109450c8cf906ce30543ed81d081ef040c07b81518066285403485590ab648ec0358d01145e3392081c03308be15642ad923b00ae33ec0358d010266116c68381d5142a01a421285690ac212f420587d31f3a06bc60a891904ba0db499a8697176e040c33c807f03da1e2c684413383aa00cc50a80690ab2156c91d806b1a02109422f825519fe071c668813321ca1f543e9872b1f3a1fbc0d78151182a341c48c836d266a2edc081807b014a32f404780db19c909560198a1500d215642ad923b00d63404212930308bd07560198a1500d215642ad923b00d63404212845f088e07549818cfe83ab111c0198a1500d215642ad923b00d63404212845f026643943ea87d31f1a3e743f781af02a230546838d090066015c67d89fd19f211b428a85690ac2156c12a822f0cde04b409d81d5022a13cc7ec42558ab615640fc81f50d4a073e9d78674838f00cc50a80690ab2156c91d806b1a02015c67d85690ac209d46838151208620520a8c03308be01a450a85590ab648ec0358d0100ae33ec99281fb03ea08bc0fe41338066285403485590ab648ec0358d0121ca03de3e987ef0066285403485590ab648ec0358d0100ae33ec684855b055a07dc35681fb0d624782035c0330ab2156c91d806b19f200cc07b8d0700ae33ec50c8cd100d2117c65e8ce501b61b2c1178731088e118c0808cfe81ef00cc02b830319f501ae02b80330ab2156c91d8cfb00d6334407b809f1a0d03de0198a1508be15642ad923b00d633445468cff06ea01a419a85610d0203dc1178133083a105c22391550f621fb42ca813b029a1adc60a413380ae00cc67d855b03ea07ec5468cff00d2285419a845f0ac20d9c8a48c15102218ac17140f78ab2156c91d803300d633445468cff00ae33ec0348a1508be0554223840f0066117c03485590ab648ec340805719f603dc32b88191a121fbc3a881fb0c5103de2ac855b247600cc50a845f00d633445468cff06ea01a40aa845d15e203dc3408765102a04b409786250c52052c0a382e9057a0a5a035c12700ae00cc2ac855b247633ec0348a1508be1584041806b1a0e))) (q (ReplayFast.packedGroup 6 0x5544c78ac71ce2115c0248e63047623d473b87c116be1ecc3c14ac78ac2100c006804922fe199422b8a2d04762afc96b8ac7084a425a563cc5906363782516c4571cd6101c6b546659d0239942128664931f391472384570092390c11d88f51c9a4bf45af90e506de1f5440d898e91eb100c30481ab0dba107414c88f482ab28b40aa8e751c8a39cc0a1876b1cee00744e28e6282ab28b40aa876b00922adc562ce7d1d0e3a24733814306ea2b0e10289fa956f00341988ab71492050c1ba88350eca1ff48fe91e31cd529267478a491cd12ade73f8e811562399229ac23b0a692a9e73f8e811cca081452c41559c92392c723876b1c9a05946e9801d1c8608ec56d8155154e3132516ca2d149744447394a4984761b7a516c8510092444473e8e67222245fc11d800d1d1208144b2813b0ac217ec44480d306de2cec1488cef1ade0f141e98a4920fa292c0c793a490a3444472442e385c621445168e4f1cbe39e474880491cda29d43b58e9494eb050c53a4a2d945a396c7208e550092394c0e2876b1cb907162128205264a071440a4a2d945a39d472281430092398c4e2876b1ced2abe0a18950945b2adc0248aaf028600343b5895102860034735842514721cfc1b38dd706de28b46284aaf8ed63a3c5618425155d2b0e73487c11d1d2ade72580491c862adc3b58e4c956f08ec56d8a3903fa31346e98aa7888e424a428c2e310a2393c72f8e791d163a4400686150286012473682bd20b2378a428c2e310a239d47228e551ce618540248e6306620af46ec897f1505214617188510ed62a9c72d8e591cba18542af8a8d1baa007472984a122fa1df440d8ab721fd2a9e3b58851001a2a9c0248ac1801a2b0411d82050dd6050c7438331151a407c6ef4ac19cd2399c0a18331151a375c3e88ab7888e0402558c23b040a050c3754aa79d1e3a240a186150abe2a346f08a3103f64d4c82c8e6a90a339047248e4b0c2a157c54685691ba6393411f868119ca002c08086f1088e4462171d17f05c62a9c7278e791d2a1094006885119e92a9e8bf8aa71cee391472a8561201e398c11d82050f8225a43be8c5310361c841cb8447240e2322553d17f154e0b8a557c1c50f052a9e5538aa2955b2cd45438a74954f00345538aab9cba1094554c85119cd2a9e00690230ac22a9c2128aa90ccb08ec10287c10cca1dec35893c095531094006861710a233a2553c6171cd608ec67983c5245e4624543c13b150d2a962fd856115492a8e726842515452a96351869f21ee4de2551c85519c90b8e17186551d150b8e8bf86550ac239647248e891486399c102896918aa1c841cb88d1119222245cf817705c523ae0fd88ea95431f844be812493f315ac4fc4a9f83722a6a365c6cb201d0ece1d9900e93f306e42c089f9144214e454ec8cb10cd2a6e9bc84e118192a5e22181aa9527148c1ee431d883a0c72548d305151710740d54a8786de2222542c0a527052a0605782d314fb01e403e921503190c7618e87b694f7026c95280a0870f1d1c24283870a4a2be2323c22b1fbe110c323403593fa00d2405c613101529e60b48a77872e222253ac425001a08145578ae494e302bc05b8029173d29be44491ab01a5085610a937094db08ac276802913ed29a63128a678c8206742744a5f8cfe44d252ac6d726f1294e09d8640859f15bc057844306a2437403e82cf208d29461d084ec85bb081416e4a4da4f64732172c1110eaa1d5c7c887f510361fdc1724a45871a28da403c57323ae201a51fc45706f649ec8a841f3843a07cc59148078ae642ac40391cc83973ff40e54a3588ae0b024f5c45b047e47ec4b287650ec61f6c40f89eb2401134605288bb016213441b78af5239913462b293bf17ae16ba1ebc17307ae49b4268494d929a02bc963494d88ae476c8a387d506de3e344a6915e863702bc5bf909310ae14842a384a9063601f409d8a3483bb13740ee915e9473116c11f81fc946f13748af8a2d03bb0774143817a945b424c5bf848114b91cfe39f92df23c528ae18f85f8944f115c51349518df247f2383d09326760bdc133822105a6254200fc005040a08f4231917d16aa1bac3be801f0e0d28a60cf818c943f02bc849843b161d286699d80af21260bdc5224a158a364cea509c37722152826057890293ff10ec57349fba3c64cac0b049f38c16421c20c81ab26d1277621d87168b6f0e8c30085b682eb11ac2e589f1015e05d24e1c22f16c126e623c847308ce15bc21c84f30d9a045213bc21d04ed26b63058b412189269e5b484a4934b06bc8778adc933f186415e499796824dda4b5c19d17a116d61c5919a85bb00144b54277a6a609dc16e4031806222ec2da458f8c22163a4cac5632701264e546847b0dca424c99d82f7253a099a4c7c3cf119222ac33f900293130dd48a392fd083a39340d58e5092f739444c4897b181d26265058c0e92f715a47268375084a25ec3d387ab1f223f4c51f497b8ad239344c3896f801633924b1c3d31acd0e4608a8b69072247a2342c3cf09490e7e1cf868486b70d3c1b7835b0f6e207c1a88963181e393a4b1c7171c9606ac1e58e4d21fe08fc4f780af1ba5257e184896e92b715f436784c1096619f2459c8b303e91ad609683750d69255e23d84149293344c0e48d16923f3f14096491d86ea0b62489d1850ec9) (q (ReplayFast.packedGroup 6 0x1dd63ba8ac918aa0e848bf916d1d1233bc73380090476081480f8965131e3772564d17f22da3a247338abf840a25a23bac56517150d360438e4f0eea392c4dc8e49069a391c22b88950c12185c7268e430476455c5af89c38faa29fa1a6ce4b0ad61dac44a8e4d0c2e390c11d88db189a05348d08ad70eba0dbc3f6834d219e482c1e483330be61b4a4dcc6151129258e4dc8530912b15ac2af47759c9e1ad4724916d1c8608ec5968e4722da390c8bf8e4d12c62d7a35ac5650661021e04386b51cf51cfe0048cea8d6b021c74c80871cc21dd404386b50e7e22524a6ce931d0a050c1ba8457102e25148688e97138639ba44ac00d1d0a115c5648e6f04764b5c55f8de518ba22544a64ac988ae2b1c74b84071aed292660692af26f11cfe3ba80870d6a292439f8e971d26050c0068ac712a239ba51cc6f916411cfe7498143001a109451c873f06ce37941b78a3718b92b1e3069248949300343eb8e971f3639bc37686f10ea63e345618a4923f92b16057921b09b92b0e2fd8561028244b4095818f034a21b49d28c0c8eeb021c72846b5810e1ad474c4725888e286235ac0870d6a3982363c18f0673222419c886c8d6b021c3ba8e8d010e394435a800d045e1b1c74987251d0a1d94560c3750dcd2ade29f84d326391b1e1178e9302861b1c1358e6f057a11ec305836b1d2e0dbc56146c79d26050c30c899f24921b1c74b881f8eba1d8c3f6881f11f91ad604386b495474dac319924a946304ec50c4775810e1dd47468e5114623a14749837502862a8c737823b15c64b3410284470b163a5a551d3530c3207ec92489fb1d2d28c60068a311d2639bc0a185a520b237922d2d06d08f60f641b590930b4a0ec2518c00d26a6267c0fd8e93146237923bac0871d1a394400687751d0a4bac30586191d2e39bc102823b12ca04ec069888911760dbc59d8b55062e3794050809b08ee03ca548c1fb150129de14c8a75831e0632525c18f0bbd1dd6975860b0c321dd474b8e6f0ef608143a9896902c2292662e8a2d827629da3bac6190c1639bc74b8703040a37944b4847b0e423172392cfcb1d250aee3fa8e6905763992363cde5231e3a4a35ad2eb1536182c30c82f5249a29ba196c18f1fb9086e097812d02ab069409d937901a61b1c33f865681ef11ec4d6408782aa08bc07b80871cf239d47228e5502861dac73b89c51cc6185c1568ceb03ee00241b641c58c2a0af4133826a810f03dc0aa822f010e07147278e5f1d2200340a1876b1d2a109435a8e830f6629d473641c5810e03dc0aa821b0ed60cb472e8e5b084a1c9472981c5260a395a392c4250c2e0ab40fb81fb19ce4c941e2872510290cb610d876b065a0034117877483fb08bc39f91bd03f91ece006863d845e185c15681f706db07ec5ef432d801a3a3c2128a49054708bc30b82ad201e07dc0fd8069078a1efc83f87a7031e3e348d2818c83b7076c807421b9c82392c4c4876b1c9a28e46e9842506ce313411781fd088e4cec1b682f723e1021e07b8155045e021c7278e5f1d163a44006861502860cc45ef812d03f61d943a887b90f5a09ac5d182bd1d05021e07b8155045e0a8c006876b0436396472e8e5b0c2a0cc4340808704d6394c54682050dd62b6409d87b2810f0cc400682671cae021c6b48255878a2b4210dc15501ee0a8c3b58255065a09ac31e821b1d1118f65468ab6865b055407b82a30ed609542ad800d045e0ab40fb81fb065a0f1431e8bdf1d0d18f62ad82ad03ee07ec0aa800d01ee08bc1338bdf0ab60ab40fb81fb001a08bc73f8d7115920f4c4b28c5702761adc99f8ddf11ae118c25e8be684ab0cc4744900f04372b0456241db8c120ab40fb81fb050a18f44e6821b0d5a0be41078105097a06340ed818f0bda3f741e787590f960952151ce491c961854151826b057a2146723866599ca0c6e1e28050854733946b383c50016099c5688e4684cf0ab41988615057a23b499f81bb11ae21840d040f782aa0c6c07b8e451caa39e41518e7714de04ec4e282e31cc503de07b8e4f001a0a8c4e88e9481ef21448bf8267045e1584807826b164a199472980f71cad19962b0800d0cca115c5168abf0fe610944a68c588faf1094143c00d0fe5099e8bf8561201e0ba453788c9050e0e5c3eb826693a310943f948c586de263a428c2a315450c6e525831b0c0b444472c431b82aa2144006822f22220a8c74482e31cce08144b2813b14dd0b8e30b902285471584888860903561aec36e82ed2252099c15181050c0a14142e788c5209e16ca0aac2e302aa3a0c7278e5f1cf2003418d8e9113a23a2c3f9841d084a06ac74a49d1803a39b430a83750ed6157c74a8835906a08143ac8a588637393c006831b0fe610948bf8e948fe70edc3d2431ba2223a2a0aac2e302aa390472a8e570636396c1ba87f31cb2205c5488e5c8fe7395c72a8e5b06ea185400e8e530ed63974340820513f6274456c813b1baa1ece35b8c4e863739048888e590092394c07bc4570ac217ec18d8e5d040a205c07b836f0e6b19fc464431b83561aec20e87350b9d05560aa87b31312012418d8e751ce2398c0a188f5138a39da18dc403001a2b1c22b876b0fe608ec96b92cd157e377c18d8c568fe739a43f98e6a958f39fc7328143138a1dac740498f8276457a4c4ce451c96391c22b89888f67) (ReplayFast.packedGroup 6 0x31724b7ce5112b3086c3fb801891d73e347c886cf025a04ac11781a509aa26ac2f848b9843600642b78958906b25ec72347d1843600643e88e8d0fef183c44a47d18032086c3d9c61111291d5e309895b24951ad60248751045e23aa336d1511899196610d801906ba096c32c90c71cde3a5c10293eb18ba0e844448cf702761f42334c6fb12ed196600c821b04b63942241c3a122bd0d7600c821b0c26225212dc5652055086e10d835d0906096c73d4483a6620062151c48505464cd45ed80b3078f1c9c580425b878e3942079c0c704b60a9c5bf9093090603ca2d0c205084a150a1e3c00d13a23a5a1aec21b1cf6086c00c85a11d1a086c00c86112662157c1438e5106ba3a5c7378e850d6a3a4a1aec00d1d0a3a4c1e3835c8b433a3429ac61120450a1e23c8611132d086e00c821b050e19b431d8e75028614d473193311cee1cfc52b453582860ab467580091f2e07ec82942a3890a23c496542878a6a006410d866d001a183c32c828705461ecc0a186690b420f143ab842519e51d5e1ba800d076a1dca334ce65154e3a043ac87570fb61e043fb86688f67274474742878356107414346598c1e157c99882a30fae196212ec48501be28f4260824f04b919660068e8f02861964378922d14790a8e02487b3054610947474735897a228a336ce4512de1fcc1b6c41d084a06ac726421b803214d410d8e731c923a1c006836d039f39f41ba82d91add0186030825b039e23622d0c37501a2249c3d383cf0fea474c839436d9d0e050c006860f2662157c744836d1cce25fc1028ddd0dd608bc51e436d9d0e0124156822f06da414a10dc5350032168410d83310cda39d40a18e710c1e1b3c5e18689088e11a41e783ed0b7606944b8466d803214d42d0821b0cd91a9e3a889cd009119b6006860f06624cc43678bc3088e11a423e8689079e16ec4b881a50d4e18f433646a79cfe377c87a822f009222e2336c66d0dd116ee2dd83f303421a9a344c60f0d111ad61ba88348c7b18f4024466d801a1d943ae87b90f5a1d4c5d18aa686bb0d7451946599cd641644c645a19c8a392c307855f061221422b1c3c5244514d631d80188a13121406f85a109810d36117847d09a9086e00c81c986120cc2043c5632055006610d8e610436397c2848e59069a021c29a8e571c82396c4a18e5d0d0228d46278457112a185c72989cb039200246ea85211ad20dbc00c45358436021c29a8c4f0c5315ac46d45358436021c72f85091cb2250c72e834d1cb639040ab86810ad6225430b8e53040a24544e587550eae37543fa87f723c618a41b7841d10a623341a4836907961962284c21b010e26e4730434d8436397c0438509189e0bfc1d087171cae10741a68e591cc2115c2b28e4122da40a47298e5d040a10243e987ef0e6a18a2284c21b010e0d3472c8e5f1c8200145968e5708ae4ba46b4434d8436398435a80868437086c1a68e9887ff2c3c849434d8436021c284834d08060ffc29a861b112914d629a866d138739bc7428e930476115c8ab814310af270c47b466d8ade236c62e80051cde28e474945358cda3a1429a8a5118b914d67378141128a13461b784ec87ff086c1a68509010e134446a83ff0a6a27aa255cb7f21261484255885693d7317474b8e851d26115c0a18a4d10060dbc6f2852183ba148229ac1411d2e3a1451f8e9287ff1424268808704360ffc46a8c5d1d2e3a4c994838d088e28dc4018de487ff1424268808704362354007817d0282003c74b8e930d0235dc2a28cf707fe4a2c02d888289a30d34284821b010e14d42688ae518b927761de906489a300140a0800f165a3a5c74289eb1bca13443ba836f239a1ec43dd87530dfe44b4088812b031e07ec0d28a7c8eeb40d44648889087e466229ac8d5010d0d36284821b010e0d343ba89dd1d1a14d421d8e6f18ba3a5c749909f12fe0f2c6f28abf815e27ba278c36308f613c483649dd8a12021c10d834d13ba3a32290cb7f2126148452e49dd93ba186421d8ffb249618cc235847709a6152460384f5069643741d749dd8c320d8c21d8ffb180e492c23984d28eeb086c7468bb5010d0d363ba834d1d1a14d44ee8c5c8e1b029438680268a6b00140a08e6f0a6a3a5a1a6c34d1d191dd62b28b8f1d19142610d8e5089e74c648548509233110e621c8531179e13cc5ab434d8c162efa10dc087069a086c3ba8e9112863a540a188950c2e39b41028cf50fa300247cb4775810e0d3410d87751286225430b8ae9157e18bc575814315de27147328457149a1f441b78ac51bad2bbe7358e8119e6455c00486f095d739a47478cf104760814568c00922812afe30b8abf02862b4434089c51cca28d46284ae9810e225430b856b069a086c4a188db02fa2afc0a18ad10d0227146288ce91ad6016c2a2928b07fe220a2a2c56b0a892afe62b8e69157e3a3a3bac21b069a021c3ba88950c2a185c7438e89136e399a3bac943010d086e1a6808704361dd2573c20527d51dd68bf916d1d2a39b410293eb18b60e8467a800922823e5c4c784a08437021c1a6877522fe408c8b6821b15cb1c5c1d0843f15bb22248cb88c884372b7462c8c510f8208ec3be8f8d1036086a56ec14115ba27145684add82822cb47328457154a35ac13a83d30f620fb43a981a514ea44b2568ce6b18b22b260a0800512a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c1fd8c511ad60014974415181ba1fdc00c80dd165a05442d786048ccb06e44e74605837215ac46d89ce8aaf250c74782052322155c9b741fda3224dbc117813b03fa32ea2abc22f027607f467841518032155c06e8943165a05440dc856b0cf503fe06e8335003203fc50592d881ff03744a18e4d0032393c30286651c961a6472380ff1ba6359c1e9897881ff18144a18e4d01fe46446b3822f0ccd03fe30281e31286392430a80fe8d330cd450581b911b619ee49e81990bfe232c0c686d30b5a1742333c3d316bd199606e8e4f0c0a15941988e490032359c4a18e4d165a391c1e9893916bd181672185af8c2e225222ec56f09da110c167835107ee2c241d7440988ae41d21d9c5fb0ba1096e337896284b310744814151871a46d49948b2d015e00b445b848108b903fe5df892881d3185415e40dd81fe39ec07f8e4501d2054400c80dd1ce2260c6ec84590cf503763078e4501ba27f412d8e6282c31cfc72240ff84b2058400680ff01d200641d980911d250ece0dc91910ac24de42fd8c0d0cce16bc1e7840884b30064074816104b203fa1b6c3cf0935096631d8259001a1b3c0dc936f093625c409d83cf0be64b6490f860482c3394407f80e90c76199472540ff8032054407480ff02c23a1405d880b1cde20bc74b40ff81d20584006801904b203fc1d941619c8e394407fc01901d2054420192d90d9e1e2c8c888cb01fd03a60a880e902c20db473c84570cf735b4675853980124ba21b6c36d1d32003422b92e91aed0db600c836d19ea19641e280511d2110261b7920c86db003422b92e90cb235c41ba9305102e10740d58d7282c303a40a88e451c9e058472841b1854a169a0b0c36d08ae10243ea8f9104ea359a074c15102c203a47388e85003206c400683b39cca076e8c8936f045e04ec375876b040a3a020d8c00d1d06155c0248ddb03b608b474040e982a200640748e79036239ea0c2c205030906c60d88e630ef2265a1cac22f027607f600486ea8363155c30b83b3055a37640fb825103f633ac0048f97110204ec25e8539036227d20c2c00522ea2092074c1fd02a2061400c8699080600347379263037246449b78861045e288409d86eb0936232c0fd80e9127a19ec016839500fa01e427d8b688d3305440c280191d322b1c0068e97037233dc4ce83c5142e37920fec1850f5600620e7c1b91501061600c81510cb21de40c281cf02a2006432c8185001a1a644178e6923224dbc09d81fc8d33054400c87790cb2061400684031cd6498c0dc919126de21844a9822f02761bac0fd867b149e240a33dca71139e428c5804185855a40cc85e81b90a7206340c285510cf50c0e1e2818f2241073e74a882f1cd905860a88e451c8e058472580191ca2393c3bc8e4d23224dbc672813b001607f20b0c0190cb23942018c397006105460a881611ce6392400686991d0e0c0c0e7438784c60e1a181c161003205447398e4926be399c00683031c911a6631d8e8c860702ec4c68e8882c3058473d81610032054436583031ca222cc30886990abd22ce1438e8486070c0c00c46cb8a6a05420b0c01902a2058412c8e631c8a4b6412dc25b040a2a0a12dce450e7e29820b0c53500324b6412c858f02c2003412d869982620034302425b932a2db212cc2590091058629a81c911f64b620a8c0190e6a05847398e491d0e3a340a88e7d1ade096c67745578c2e095c459911c82a300343b58e8902a2263473341518d96403c1568251217a33bc0fd81b9078a1a6429c81510aa231520b0c55702c23a62432ca210bd505862ab8e7b0e6a155c728800d02c23a4c7428cf704aa35da302c5690c0920062b4841708ee27ca0b0c86500321cd42ab8e511d2639bc0dc883f26de464474b813b144208142f581610be62002432c0190e6a155c728800d17e22564551841d1d2637944328e8492b3186400c855717a6234e2af8251048a06e49b7815111a5109e09d84268aaf00644ac8e4f1cf2155c73686150ed63a542af82051355272616c8d749357003453049598e6a00643b5855712b2398c72289979cee4dbc675813b130b002452b49598ed6155c30a855f034223ec006860512b226541ba8997040a26144fd49979ad60f4c91083c500d52656732898d840a25ee9b7896f939246424acce81123a35ca47dce4b1c8e359c1ba82d91173002c03541a18aae06e40d046059d1e29947344557855a1d4481981b9026a06260c4818c834318542af855708e623b415e9017139e21844a98391034209a435e8604915f0814043430796d20c1a41ac1b926de23ec2f547d18c16265239ac0190e6a1eae10d90228e6b006432cd0230bf646040dc8aa50922254c0c6819f0209181681c86ac84372a7c8c84087847a450200cc21b1cc2006430788950c0a086c72080870032196472e8e55084a39040068aa88cb3395405d8e5706ea06ac35d841d22161eac7e987350815181610d80190c1e396444a821b1c82021c00c86051ca918de31b84c08c0b0cc41848d6919ce395c12dc3d3115d021e10d8e5b0032390412d800d0c0a021c555425b84b639521aec56f1139086e3e8865900320d7445c895904363a4c41a81431cde25bc3ac8cf712ef002437d496f9d2e0814088800919ed086e4ac88b906ba196410d8e9312de2254737855b11b631748d38e97122a) (ReplayFast.packedGroup 6 0x19343f5888917d9270e37d8783097a131c69a83c50f4a462420e836f13863c9c5458f650e721c0c9f58f971c46263c64d49c391ae185c09382ad009207dc35680e7050a07ec249826d27d6437464d49b9847244e24d5c003244d2676001805b06f605344424997847243d24cac23b16bd262696987b092e715948404963950a00824acc57905c5117e1bd845e92a33ae40ac8dec929b183c91f895b161124a614c80e691f735f40058cbc91eb3b040058d0691c7053450648df8006341a343c23f08c623da202c41d080a1a1a086c18f021922fe11d914091670dbc2ca48578f721f6c4134851981e3332413d1db22b2473240ec14112a10136006814112660ddc02648178f4a47cc875480b88c61b9a400c8bf1f251fde79a8e0d0f7f08fc4b947b38afa23aa15ac0010de21ffc15a47a9801a0024696473f801a1cfa3bcc36f23c51d2e20e85f68e7f1bec7cb87358eca07ec096822f20c103066ce8d5b018236ea373c23f22711a6600c818300ca0adc33683530aba3944746857d1d32253473d8e5106a63a644e184571d26049c34188d513d51a0e0a1837b11c6491c868466d8afe3a1229cc57d0b02397a250c57f1ce10aee2bf8e7c856f0aec032818300321a0c15b84a10cf614e42be85811cbe115c6b492e90012339a29cc5811cb1128634180190306019415d82b7094214e4336857d02861a941a986e70d323f2c3b2897719e91a66093822f04721a62373c00506f62722352c45722ae08ec42b46999bc612ac62d466d80ca060c00c82bb0d060adc2508539028615742be8e8b047647f43b1878103d6456c14c86dd1d1114e6733857d1cda115c6b5853919d1128634180190306019415d82b7028615741ad82550afa3a0c4e28e8123fa1d8c3c084a11f690d6e2bf8e64856f15647248e430afa16042bf8e4f1c82391c4c4845722ae08ec3be87d51f6a476c14c841d056e0d6c3db866c8d070aec03281830032392c74386cb1cd215f42bf8e911cfe23d457545dd94ea043a250c2990db90aee15d82550942019400c85811cb2395c6738d690afa00243698e5e89430954032818300320aec2508143009218f41178009025a1d946778ced19761ee42be827519e912fe35d81ab17b23e62250ce871cfe15f47488457055a01241178d7104ea0adc3db42bb84aa01940c180190aba39247258e470afa0ab40248e4f0dba08bc22b8d671c9a0f4c96142b78aba3f4c40e4065803215f40328019056e160473042b7803215742ac801104aa037415d814300ca060c00c855d1d323a1473d8375056e2b4c84686811bca1e9c74b911310010aee0328e5084ab15fc00c40dd83063a4c032c183003215742ac86a500ca058412a858101b9095600685810cf635a412a8ce682c300642be80650032060c35281610576050c2ae85590d3212840088e788943156411d812d0ec61e040f382051716022c73b42bb8032060c03286a502c215fc2ae82bb094200340a1812d097e1d945608e82897f00340a18ae323fa08143b287b90f5a3fe40458e808943049c11d88df09423a0c006808b1d2a0814141868314e6316a15dc00d1cda399415d83750f4e177419e41618ea207ec00e822f0d4a050c2ae8559097e00440b08964897f07ec117814315bd019600c81830aba156425f80650d97160472d40658afa15fc73f86a50aba3a440328e690476003419a808b1d1e08144b4896518ae04ec73f86b71bbe118c9748d7080cb0ab400e8751045e07ec6b88cf107a60f140328447249605fc20e84bd0f521efa352c6a50e963912352ce4b0afe214234cc55d0ab20044731467b8b0215fc72b44bf802239d215bc375001a050c2ca86e70ff907be35281ee830715d400c40ff828247f206ec0111ca9022e21e81aa80cb0f4c87a808b034a29d47ee4019803203fc0c184bf01ba0adc0dc806519ee37947428e8d0ccf002496b466584c6242c03240dd8e6a060c07f80dd0032202c0dc936f2322097c31488670642075c2abc2af031912fe06e87b3030510e610282e5927245020c1c0ff01ba00640c1873505ca10e40f181b90cca04d40b3919104d20bb417c818d0bd615ac44a85c527c6186a21cc2e50e6a060c07f80dd0032078c0e38895059e186a172c18301ba006425f82e50872078c0dc919112a609a417682f9031a126c2f5862f07ba171428f882688730b9400c818303c61cd433242e581fe3a6400c80dd0aae03fc0c18735097e078c21c8e5119ee2dcc5bb8e851d2e3a4c9b78009040a04ec1728447143d155e39a80ff0032071e0dc81bd127a49cc46581c7262512fe39a818303c6037400c84f10c090ade07f8e50830703fc73782b70e6a03fc06e80191d32060c25f8de51d0a3a5c6bb8e932322118c1e98681045e43ea25fc60d1129060e12b8139026e4edc53d89d9015e060a15bc7350032037407f829f93f246420fec46325d103fe07f87f701b9076e1bd82d882a3063c7c940ff82a203fc06e80190cf6199c32c89430d3208142ab86cb03b646441178ad119e9076e10281fd03b6002467683d304ea3fa45af87b10f6e12fc11b87ef0f02189c0f482b7053d076e0ed86d388ae4ba2365d191045e2b4467746999d2a3a247408d7308ae4ba40048cf28cf726e406e4667928626e42d78e651cda39ac73384570cce39a434091911ad608bc1e990fa8ccf)) (q (ReplayFast.packedGroup 6 0x1ba47cb810f1b4a08c411a81bf0402079449a88370f2e032422880ea89071c1400087dd098e10241db8da5125e107424181ab1b99120e1028a2f27d636c438b8c3a876f15845d7434980621bec00086f10f061eec3e683e909064ba41e9827505b2131c223836f07760ef41db841d066e15140d58349092e15f447584d5028608bc8ad8f56892f125c78f45458eb215140d583491eb21ae47ae4545a1b63c8a1a4c56b0691125e0a187b2890700c41f480010f9a1eec37d878307a609d416c84c706de0eec1de83b7083a0cdc38286f10ac206ac1a48f5d1e4608148ad85750bf63e5c094920887d31bec3b28617055a01240fb83e1845e07ec09781a507c1013e5178dc6807715fc44a4031807600c402787150c061cec1f4856b0df61d643b284830afe236c21a91fd1eee3dec48a8ca8886b049c0a0843489071ff479a8f311e6615fc0a191e306de15121f4c60301ff15e4060c5fb09e5013e0278f270df61e0c54b8f650e721c0c7cb93eb1c4604ec0a18c9b09063d8a027c56b0c2e2ebc24b8f62807700c401d856b0df61e0c3fe80c10c061cfc521873b0dee3f4c37d87fd0f0624bc41b841d22f6013c07f87c1040a35244dd8c2481ff348469281430c99013e37d8765009e348a060c56b181e34ec497841d035634e43e08d1d175e0d3c69b836f0fbd00ee018856b0076030430184c70e2a2a5c39f80ff0afe236c48283e90bea36945738c3a8beb1bec83a87fd088e478c2c8c36f10a50fa66d089c51b9103fe6d18dc71b9a15fc46d8a391871030601d80310ad603fc54b8c0f1b3a36e41028127018236ec00089c50fba25a409d88370e4a30ca07fc03b01fe0f0e31e8db6841302bc103c0c5075a27c207fc2a3006100ee018856b0df61d943c183c30c06131c38a873f01c200ec83a892f083a45ec02787c1040a3e5c9f58143195d013e37b8743009e3e0407f8cac80771bdc39f874316d6131c37687090df61ff43b2856b0ca224bc20e917b0076050c3748f970352069c10382090c4216542c883e90dc617d201dcc870282016c01d80248ca31ff43b28f391e7e15fc0a19075025a194445985448e7f24bc20e8bf88e2b15ac52146038c1e160c44a43d5828647f21e1c6f71fa61bec3fe87830eca15ac26383c307aa0384301840d125e111c20e87150f821c0c1028f97028638944a68f6a8e2b3ca460781431e5a19363bc834e8c073cac7b48c0f028647f47b743d58df61d9430b82ad009207dc11781fb025e21640d28a7487871bb438486fb0f061d942b59081054624bc20e871703560efc1e187c1040a4fac65043c39906050402d877506de00921dfcf2b1ede03fc64f42a38ad62eba089c6090db9013e0a18f97025a07ec0f284048063013c0188f450e763d440898f1d040a3e5c8a0814304763d3c3828f528227185c4ac84971e9d00c602780311a5200cc37d878301c2290c6078d2f1a361f046984031809e044c6d480311b5a050c39d8daf0c7a366c102897f138a4fac6ac8db111e230c2018c57912b215843318d9b210236bc1028db127d62714618813b0061044e02786fb0eb21d943c187fd077e131c1e180e107aa0a8c24a849d0e0608140898e1a893b1bdc3a18f1f1c121ba489f8a95034a29da24acf571e42252c70e42a38dee3f4c0938495081a111c151820522b63e5c117909308550a8e78f857f0546214c0a187791e4512567ab8f21028615fc15191fd1eb90f5607086f71fa615848408837088e1c841ea8495040a1f049f58c96892b2b0c64043d5958632521e1c617177a0ab402481f703f60a1442c818f041e06321dfc6fb0f06131c1df8f1b20ea24bc223841d03563d24102870322b64fac70b822f2126323a1dfc617055a01240fb822f03f62f7c9758f4683970dbc20e859883230c3c9409296809f013c0e583bf03221bec68f87830e763504102870322b64fac66d823b183e23c46a143bf87aa0efc1e184c700661bec39d86f70eca1e0c3a18fd316d628bc58d8a43181e348c6a69075125e47f48ef8fb5092a114c09f813d04020a743d041cb8396013a20fc8010dd9072e1e283d5083e072c6cf86fb0f4a46243ac87650f0610741b781ab1b8208143818a591aba36fc06f849c83970f141ea841f0df61e9437691890eb21d943c187fd083a1c241b781ab0c06193438a81430dd20df452c92350352069c1028207041218845e58bc70396164238ac1271e62081438193eb1c5a28dc652464d8df61d940938f751e66252c4718e2f0a42329a301c1ab23120dbc2b090811192222445d8295120512762bc918906de0dac3018ac5158632a43e08c84883f2ef420f449782860ab422781f6883f185c156804903ee0a140fd820f07c329d47c943d5898e1bdc00091891fa61f341b7840d238e0eea1c1c1fb0333069454041918066290a062c2ad033206cc0c6404f8df61bdc00087590e861f344e180c5009e34d46da8be9078a1e948c483bb083a12741f083d503563d9421487e90f7a06440fd82050a663c9a0c8d3eb14b20e0a027c6f71fa6013c5178d3901c30ea40d5404f8dee1d0c06280010f9a3f4c37d87650eb20f1407091890776107c21083e114fe143424b873f1f2e48d409582b90322013c0968b3705c209cc38a404f818a48bc1708273009e1e8406481e51789125e28683e106de04ec0a18141092e) (q (ReplayFast.packedGroup 6 0x84e30a8212832700c430a81930ce21274006800905dd19d61de8be685df0d4c68d82ef0021127601881930ce2013c35c804f0c2a000437892e905b23e34223836f082e106c3f2841d097a127433a883a8d73194c30a80af0f4611dc4f785cb25924b942a086af15fa1c9a02cc6530c2a02bc3d189ef0b9610f41d184dd22be0164579813b0ec2111c0d288f7150208bc81385de8ceb0dd41e28d208ce3064c018861501321d44024822f0ca6087c338800d001219d41e9804f0f5211dc0a18cd711ee1a1c22387571a6119d630a82808ce30d240184347878a2f9c1dd84470f8a105c7ce83468beb0f4c9c5426f873e09ba2dcc463047e438a2a2c463047e1cc223bc127267615142908477073d15161a9812726762dfc35b84470a4208bc9ee44cb888e4cea1f0c36f0ce1064e0188193001a002426583e10e3e346a265c615050234a20f7c43b03dd064e01880eb0326132c2a24213a01623b410945458c2a000437886fb0f5e3e343ac86530e3e15140a186e9021e3e5c0d2818f03f6063415293832762084e30a8213201515166908f1f0c2a0f143cd900b06de23b45b491e8899700c41f0c12701320ab417b895f267e235c26582a2876f05ec4c843ad86422b2c9c1419381d600c41a48f2902862f145e086150de21bec7cb8f8d0eb21ba4096810f1a3a06940d481a704e6063c0c98797031a210414c92e51522382c33a823f16b23cb436480390d9e25c4936887886931d4402482ad0de23e341f042ff8c2a3e3c23d80af05ee133439342a38546290a17bc47b26750a8e4768213820211cc1c841758d12303a075c031009f185497540338ca6185405783ad02ea4cea018c0310012013c663804f0062001400480331821015e0028009182100ce019804f00620024075810d042633240a186a500ae2142109c4c700121c5c2b2841d2102102c1a48ccc821b00240068cc281d700cc0278031001200340938cc301d62a5c6628a45197233244bf8cca81d70bfc4b983b68067013c0188005001230440278031001200340198cc301d60434660420994b61d7c8fd410d8c2e01241178cc91f961d943ed8a5b041232e2075c2a3198100ce0278031001200340938cc3198a0bfc6608617055a07dc10980330b71013e01880050012013c60f810d009e00c4004826105ee03ac1e98d3f028615146a18057181d151611d868723fa336c3b182cf0f02456c6a040eb8aca0e8484084ed01d512fe06d897481d735046a182050476079c075877c85ef002409382f7097e0e342898a371a7e35044bf8cda897f002469a42f785fe34d2130c009001a34aa086c04f006200140048c1f00620024027800d1a56098468f8617055a01245de81f7045e0a1469f81fb1f96083c3ae818d0ea60432130c56507424204103c4ed0ee9031e7f793ce809f00c40028009024e013c13083d3098e3fa41e380c71fce111c24b8c2507a6002467081e300120b3c849933b1a9a2c9417b40c7878e081c25f80c7182512fe24b8c8a818f0ab40638c24840f0f1c1038cd50c2e11446704207840e0ffe24b8d24840f02bc30b820685ef0bdc43591f114c50fa60c681d7270909860028009001a0fa41e984c724a23f9c7f48447183634c426a822f19ae4cec13080d924ca24a43a243e98012003468d82ad07a6131c7f483c71a62031c66b43c787a64942027c0310012013c1f4857f078e250c1ff80c1097e15142fa902b04ba194600280091842304c4bf8c228beb00140048c248a8b00140048c21136e308a25fc05711b503062bf89430a0e183c06043ff8afe18a44ef43c78afe131c004800d1a360f1c698902b0012015a1e3c005001200341a483ff081a111c22d8c1b0afe4cd43fd8cd7015e0f1a1ffc005001200341a4840d088e1c8460d43e9809e00c41f4823107fe125e30784518afa22521ffc231098e002422884971a7600141a4840d0816111c22d841d07fe32744db8c9e87ff002466c80af07fd125e0048d3b0ade131c1a4840b083a0d3c241c6bb24fd11460048d1c87d3001400482310a0e183c68e8c1d076f131c0048717083a102c69d83498fba1e143ea8f8d23fa042c8ef423180120034694404f80620024027857d0066403a027c6170062002400683b7009e34c401d8d3a809f185c15681f703f6012414284c7055a185c06286dd0066290c6948d371a722ef494d820f020a10740c686d521ae1aa2018c031009e08c41f48d9f0dee1bc43c083491b8615f447581430e0a36fa1a4cfb50476456c14c81131b8108d630b8569097d08c6118803106a61bc49748f8d088e1c142be86cf09aa1304117812f034a25c42f883f300960f7428b88a281d715841e98f9101d60dbc9e7423187d200c402783d30dee1bc416c87811f1a0dbc118848308a208d430491fd0476050c1a444838de23e340938f771e6a489c7e5894b1952148432144518062013c3788f8d04621bdc3c082351f6a47f411d829902861b741a4d15b1ee908d6018804f07d208c416c836f0dee1cb409387f71a3e3cc44ce8521190908c616c836f0de20f4c975855b0c1203ae2ba8353111223242fd82950d2648245a591c0819304ec363404f80620d2424180c90c1e00043ee86f1125e10740d5857d11d622540a1804f1b59032637b874316d61bec3b2875900021f7426384091b922cf40a1863d1f96) (ReplayFast.packedGroup 6 0xb641b7837b245e263c63343eb8062360415b83d301b616e2120c41d0481082620e86f28153131c22c823f041220dc054894081a30f1406843e18eca1ff425243df88b647ec3af88368787131c15b43bfa09a06b21d1cc0f1e450d3645d80d286930f1420f40c980021ebc7c980c91f2d0b0622b84591c3d0ad61e292b284fb111c1b780ac84df1164974413f981e3282075c3d30fe6000416c92e90f9a0cdc51240ada2be4744849404f8472013a01fc3c5007e48d202cc18f0b1900c601882b6809f11645014033952e3d92018c03100b209bc01980eb015a013c09f42318d020b0209fc0050282185437d80010de21d943dd813f0876105c22391510f6636848fe8dc8827f001437881411b5a0dec15a87b31b6102b630a8377000a000481787af088e47dc509404f800a050437d873527d500ce02c80310066003400486150326330a019c03304de0164018804f015a18540458231181e04fc5e140ad806201641378033009e218c056863d0c4636b2056c6fb00021bc431e876510421ebc3958d5f1b8e09f40568dc9181e1d5c09fc689088e2172056d1fb047e118c44f813f0cb6024c056873d24610bbe2318802806709bc02c80310066003400482ef0d723042177c615177e330a019c033006209bc02c804f0ca618543d185cb0a82049c37d86f10eca0d2448287b305dd0d26057852107c22302019c0310ca61854137805901320d240068009006611dc60840338c2a2efc0198c30869300c430a80990ca609bc02c804f08ee18f461b42ef987630bc48291fc84df0164018826f05de03ac15186b5000a1854045823108f20d1e4ad841685df0bbc35a8d9c85df4fac10282ee84df0164137800918220024006805900620d1c0f78cc2868f0024662426f80b200c41378c330caa241461b82a3185218f482c8c2e854715fc074426f80b200c430a826f05460d1c17f8349168a08c61a682310df641643c181430e06371a1a6cd571abe358c5588d608693022c01843478ca618546ce8db7028641646ad80af0f46172c2a088c108fa36ec11d86eb03f6081403e843d1b710a8e137803100b219546ce82a31ab61bec3c1870305df022c6dc42a38c2a2efc6d48653015e1e8c4f785cb198a107421e83a3078a36e48af820502762682137c0310ca60a8c0758059078508c66d28da11aae03c60a1834480b300c430a819300b203c4006848a832715ac00840f180b200c400086f10f761c2c7c6819301e2013c118804d07a620c49e79227088e0dbc2c587e527d608147ab42318de23e3400087bb0dee1e0430a8831279e111c1b784170b161f944ad8231047632bc2fa8c9684633f2c8ad8cac81e3064c0f186f11f1a0164018861501d603c40a091fd046215fc15e855f27d608143c9894b234208bc7e8808b10ed08c63788f8d028247f40f186fb0eb2194c11889150dd246840d2822f04de15f43678c0f12e2135441485f108ea0fcc3c6426f81160efa118c6151ed615f417786cf0f4611f42c5867c81e31bc47c686f70f021854137857f057a0cc40788143129647f41848c4881e308c4078426f8de23e3464e8143129647f40968c47069a3282118c23b22b6286a0c9c0010f760164018819306a6013c41893cf088e0dbc3f282310d6a21a2118c353069221c20c9c6f11f1a00043ff80310ca61854027819302821ad4118857f057a0cc4184826f11da2da48b084a484df383c8fd8f3a8463050437d87590de23e343858f2913761ba489781fb034a063c0c68d1d054a016c4b141938062016402786f11f1a18540c98c83190e15fc0a182bd066204b4621823f0612322a0c9c1270c7a32742bf810b9486012418481c481e3185464e8caf0b0611e42af808d882e18dc4ad4059806218540c98653011a0034004805901e20f4c35c810b046210ec7fd8417097a1334223826f17cd08c61e986150462036c11c90e3088e105c2c5895b1eb225fc7ae423187a6194c70d8e1f028608c4223847508d20fb408a81a505031b3c2be884512e108c630a84170b16256a085c3d306a6185432784bf19ae10ec7fd8417232a12f4223867481e300c404686150502194c109823080b3002400681e3001e18542c48bbf068e0f4c02c83eb0836036c11c90e3088e113420b858b083a10cc2cd83df021604b43b287b90e3a4f3c39480f08217003409d810b092a15dc88844959eba297c2db441b8c2a2efc66b43eb87a612fc66b43478c2a2efc32a8230811b064c0f180310c2a049c37b86f10f023e3402783eb25d20b64223836f082e162c3f2849d0a42023424a895b0e06387a046c61525d2111c20d84bd082e0f4c2fa8347011a256c71b449d86a61bc47c686f70f0208ec8fe880b22b63f2c09d86b71c690fae0188193009e1bc47c686f70f0200043d78653024e127433883eb04261bc47c686150d8e252c1778f6a8d8f0a0470b43eb8ca6084c1f544198b06157a1f5c6f11f1a1bdc3c0841919b21c0c4a583ea8833185400087cd0ca60f143d2841d0832105c4f784bd099a4ec41dd848f079e05d2338c6530c2a0bfc05787a30b9614842a0836f0736230423e8f4b067a0f1469d449d8ca608ec8fe915b0286084c1f5c08b1ed1023616c83d30de21c6437b872d01b608e4449808d203e014c0d383ea85df1bdc3c086151c4a26e438186cf0afa303c22393111ed1)))) (q (q (ReplayFast.packedGroup 6 0x4b542698c07134501062c385730e3e279480c843b06c63f84426807a8027004c2c78013008206842c382fe8a6308f489c41a1802601041c5858703410106009858f0081107e4b787868083004c1c58041083e161c792856b11b6109c0e38604883f0104009838b084e107c37d87830b0e06e48c8822f144207ac4658299127a0634344818f1d86447c7af40418026109c0204455878a1612213c56d033a06e455091908083004c1c580c70082107e30584548083010437d88210ffa161c7a18f4105cb1e1c21391908083010420f82e5040a091c6fb441f9c7a091e23d80dc80831bec2c380411dc2091c7c340418df620843fe878323de0a6411e858700820cfe98f88fc80833b7c0dc8d4f031a063c1a4401380820cfc00984018b064f6a1a3c611068d0cfe02085830c2203dc02080010f5e184423c858323ee1c8c19f42ff8c2a48ea020c04100260b1e30a82bd8ada402a020ceef0082004a0e4c7fb118101061c5804103920a8e2b8857f108507262bf856d1df6236c53440418df601042bf8a0f10421ff478c856d00021ebc78b819d1a320f1419e836f0242241c09d8e07047a23f2020c38b1e25004e02080130b0607220e2c615151a0042009c1c500821854009803b1d39004e020873b071601040e282a30c2a004c01d8ee280270af478a8ef9040a26ec63e838d1f2e04ec2bf91e90026279446182c6857b185437d8783102a0af41028fb122b645f431382990d621aa417f822f25923fc217fc03b1bf50af601d8ef685473a8c7748f111dea0a8c30f8f0e838b01041c581c51b1635e46c98d97057a187430a8fe320150af630a8d95040a1a0456c8c2d057a0bfc6aa42bd840a08f48be877d0ef6206c55e882a838b010420f84011d361cec7538ea50d0218541c586fb104215fc80582bd038a2a6415b8de701b608f487f8981088e1e54347440188021cec0204401883e01042988eed1dd61bb4200821318e114c620f80410a62111c233847308f61ae437d87590f0624548ad86530d8e0e4462046c7872221d235ccf151c0608f489c82b68a6318543768417083a1e941e28b6f1a29084e3298212883f01041c58ea31dd23c4439d838b1e1e0a8e102808705463802020c577008103de44a8efa80833c6420f847b018e03dc7548efb1dde01042988c7f1e2e1ad610289ba81ef031c20f847b1d523bbc2bf885301ee0dbc78b8205137627ec5188c7e883f381c35a8569083d1ad6805860b083f3bbc78c823d1d521b7c78b438b883e4afc20f85670af20cc41c5841f0ace15e48838eee8717107c95f841f0ace15e419886b50d7215e4363890707163bea363cb2d1bf51ae635a80010f5e15e47038d19120e0f1489346b58a6a1bdc3c086f1083e15e47308d991e3208f48f791e70d170a645c8441f8b12195420f46898b0e18a22ddc58b143d142e30a85ba817b142c05e467580162832338d335160110d608384348323002c0c8466f8016238a32cc57b0cb114262bd883484bb142412e463d8c1e256a030c61300c100562b080148c770a84502463791ae27d2253c61311cd0a4e14984a6861f002c18745b98af618ea279c57909e515de3088b448a6b15dc29a45b794da2e4a245c88d091516d62c189da8b0b001c94b428d851a2372290c3f111d1127e24f868a8a1f161449b44a5820e00c213dc00b04f50c3614a830c893b15c45e444778c222f0a23ac5870b1e1812123c2051049031e2bf841f018e11ec15e86111e2603763fd857f06d64dbc0e380291181031e20f824708ea20fc23b84472322037411780c6892b15fc8c88a21093511de08093091e7a38e476d8f83115e3e1223ac57f083e091c7748ea31c0211d49358f0e88eb1bdc3c0917d050e3c42234c38b0aca2e648cf441f8b6a107a226cb390af219bc279435787161594300916b08e60d5a20fc247083e3bbc226847b0af226b420f8efb1d523c5c10280c8889b091c20f85791dde381c75486f70fa21e0478b917d050e3c62219c57903724dbc8c885ab10c9107e2bc81b92322163c510937885d306147af4247848e0ba478943eb8b0e234a174c58717a608bc40c8bf1088e031c06e42478c3215e481140c79c7244e46e54045808a2a1c01f40ab818e00c42bf80ab098610cc0ffc24718cd051e2878147052d02ae01883eb1da6031c1748eaf0afe1cec768841f18ce340421983c5015608ec91788c5231102ae1e2868104762e246f788bf0df648bc8c487a520ae080c0ff8821028e0df41bf842921fe02ac32b44339d762a3c46d441f8476053440f8b208837286463343eb8062303c1f584c3151d0fae01882e91d5e031c60785890e7609746f7901305321e2a174c031018e049c52182ad0f163b4c02490bd050a34042bf89af151e1cec2b580c50d020f1417483eb07db094c4f843eb856e36046f78a9904da036c46b87331345031e01880c71d76130c01880c71d763b146c083d324420b0e1e28d00848f000c68040c78062091c7578ec507d63b4c11d8d8107a6031c63380311d5e3b4c11d8589024e2a5c768868112f243ec6f78447015e424c50c8b25094e0b0c54040c786f6031c8d043eb80620cd45478c0e87d3138c32b42478062125c7698ec507d637bc1f68049055a091c1298d010006319c5de89f1041e0fa21f6c0311d8a125c76983eb1bde00c40248d81045e) (q (ReplayFast.packedGroup 6 0x1d42009c0410c32004c24585770afe084c5a1846708e60e448ce843709ea01ec03f80b50432402c10781d10bd617c4936835f005e07842cf810504e2094410541c587260dfa020c041058e07140f786150ca610ec7fd91a90c5a27bc2339069063e3f82163c2c704260102163c40f058e0102133c069066101062bb804082c33b0c0028c98808301040b0826713260d8c0094247865631cc0018d0c82c301040b082f7008211ec390824685ef11ec17b9093271a28620b0c041151a0584207c48b00250fae1f5800d000e31821f5ceab000a320207ad15d01e90efe4b3840e86fb137c61880031985057e6bc800d1b19043608688fa80af015c615800319790106009815f00820df466a800b0e3e38221becc4300063352020c04102be004c38f8e210016338a046c5c11bf501060af808d00260fac2b98041077e0df4226cbd1047638fa217c23b17a10106009804107d711b466b800318890efe620800319a5057e1df815f00261c7c693800b1e490efe0af8013191a000c6934393800e002c60c438b990e000c690437f9902000c68d415f811a351c0af437d88763e947c58faf12ce01ea1b1c3631932002c61343638006001c699433d867a325c0058c2482bf02340af857306c610ec8bd436382be0234009804118fe0d5e0018d18865b313c0018ce682bf0234196835702be3bea1abc0130016057c68c432d80260cac64c80031a650cae003832c82bf057c19585872452481409b433d8006001c698432d80162d7460b4317a4723b02165c00d05950c2606382ff9d860b6e0058d0881eb46ec74e40c7801a03d2046c013011a0b6c06382ff1d6d031e2bf80c70ad6236c12dcd09000631ba063c25b018e1c7c32842ff8e3e277a16dc013011a096c06384751d52001438f8c7e8597002468d42a3801a04060058cfa811b004c0468ec301eb002469940999d3a0024686408d8026002c0068d0880bb002c0068cf8802715fc0468013024e15b480583310c16040404c80f50afe02342b683312016182c6b2847b10a64cd402e87fb048903d62bb808d05460b2c0468401002602640468d4701ea369216ac2990fc10b2e04c8013011a351c6d342bd84762fda04cc0990c2a0af404640998aee026404682a38026049c143c61904ee08742178a8d03ea0bb4136831f142208749c14267951a058639784f0813315dc04682a302c215fc04c808d1c2a11ec99a890700ba1fec2788245918212e43208029076106a61e28cd4834306749d292bc82c315fc04c8013011a06842b6816109e2042c7b041a18afe0584483836f23120f142b6896b047635420b0c56d1c7e042e11d896a81eb1be407a4101833a15b42bf862511b62cb42749396813315dc046809900261bec7a1876501eb294c8fd40e98442417204cc013011a02644dc84470202430204cc013011a15b480f81fb0df61d9474c8b7b23f5023604c857f00260234093810a811b02642bf80e9002612940468d53066235ec07a83091b0d03d62528b2b164e415c45f90592026070416d82b104f20efa046c0990afe004c09381a1011a099c0d0809901ea02362bf83310c2a11e404640f58342004c04c857f01d2129407a8de91bea37c437d87651642084c61f40f580260264252816101ea111c4dc86e71d69068632a809881eb15fc0808330813315dc04c40f183f60cb204cc0991b1202646e88099002609140d4857f133e359411f86fb1b961d947e540998352026412281a0813306a404c803b8c3200ea04cc0991dc202640d4857f133e004c16a8df6813306a42bf899f048a004c04c8e3f0c320a1c11781f503f63e5c0a18f84813306a42bf899f048a186400980f120160b5471c8e2102861a0407a809918962d0c47682cb08e64b5467187ad072207441e284d9180e0cf44d18abb06fa0dfc31c42d5847e0a1e2bf861900ca44e42238b4281e315fc4cf861920161e4c0788e3c848b06a430c92ea835306a4305857f2491087e3c9855e835315fc143821f0352004c12284f11d6e3cf4483836f02863d0c7a091e30ffe1bfc8e785a4848b3adc79e81431c2a0d147a141a9843e004c0d484f1120e0dbc1228ec31a120f148c44245848a081416a8bdf045e169216ac8bf1f090916483836f1f063d7c7c3814323fa1d943d692a91a9d06a600981a91aca372c6e7897f1b1106a60d48e3f1bee38e45588e3c835308e480f90130df61bc4158876510421cac958905920ae09e40e081a9048a3b6c7708edf0d0243fc32b8461052d09164a582051f05087e29a821f00bb41b43b6847b0ac217ec5b487cf10da49c42e782d500ba255a10fc21f1c2a087c0098245047637dc71e820512d225945168c4a848b17ec2268df510ee032470f421f843e004c7a186fb0eca208411f917302aa47ea10fc0130df61d9411c9059025e04ec0d2888901a64de460683930d260f6c18b86da818f0d5c279407580ea2022009c0c70026087c2c3900f0c3241e412282511032119c5de8653020a2da4447421f818e004c30c858720f2163c1f541b5820a06d42d340c78aee004c063857f04cd068621e858b08ce18642b48b61043e45ba07bc0692015031e06380130afe267a063c5770afe004c30c80f70026186491d8013013218641c580c72492157c6cc80650c3201ac1e28f191c0e3c5c3d280db0d021074925936b08e6) (ReplayFast.packedGroup 6 0x109451782b50fa61fbc69291491a4106a62638f3f0c82348c09d800b245e0f7c83a83410d6505be0fd84c71dd23bb4115816f1dd503de01680150ada07247924097805a00540098f1d012e160c9ed8f36812f004c2b686e51dce3cd43208d1f0276002c1e283451c1a004c68f800b2312072c3d2402d802a0f5c04b84c701ee0564016858312324f6c95c8bdb072215240d48e3d056a338a016c01501ee14ec0fd8097005a09148d7864102760bda1a0c4470e0d0bde2638bf704760bdc2128a2f0a861f5414c8f8d0e921f8217bc159098e30246058d4d00160f14951885520ea46243e6842106aa0eea122c1fb02b2131c1eb822b048a109415a8d172536344a122c56d1c06345400583c524a6107486e90d50926411c953416f884a4a6a07bc015005a05bc122858327b62fdc11c80f6848b160c9ed8efa82df09142b682bd0c8206745fb816f045e22f470f90d5041e177a122c56d04473bec0e4c641272205bc86a80bb820a083c15587e0812f0054016809712322f6c1c885490026160c9ed83d701762fdc11c8e33227a091406f41a981be121412240bb80263c3204bc015002600b41eb80bb045e09a40538096817714ec0fd856d03ce1df43fa881b12d615fc0098f071e163c3439d864107263c2204bc90b0fc100b64b680158026005404b802d13ae02ec75b800d033300043ee8a2f1e8214bc7a190751102111c0e48e148177004c79b402d812e005401681a90332056405d88f11bed02ee0068159125e109447880ba8333025c00a802d035205641118ea91bee3b8411d82ff0df622fc3b281fb033204ba111c1a9001a0564263822307821c82111c00d04461bec3b29075088e072471f83d51c71088e0068e07068215a468c83c524a6107405790dd044627bc24984ff076e17fc2e741a980263b540d48583001a004c78686fb00021e0c3d78d4526620f147be87a50f361c0c20e836f0b3238ca134d1670c8637fa0d4c00d00263c347bf86fb117e1d948fe810906923512016c097002a06a40ac8269005a0e1c6fb402d802a025c0d4826902b200b46fb426982b2161c4178269070e02ee05d8e3c84d30564263802d001a46440dc8787092a338c117813b079e0f1413480748353004c0d48ed4854708147be41a9801a03768c881b90f0e08bc09d86fb00e9025e009801526f6025c7928ec301ba3bec2978f5f03523d6c390839725d6197c46441a992fe03de4788e2081bb03dc7b08efb047634cc0049075245e111c0a187211eb5025e009801526f6025c7928db3070e161c71091910372036c117825f0b4e1d140cf8a3a812f005407b8f2500264dec0168e21035236ca016c58714f246440dc82a3144217ac93680dd012e00b2151c4950a4203720d4c0db168e3d8207bc0131ea900560d482f708c210dc60789190d9e131c30780f7002a0a8c1e040f782b223c4263852f1be60ad407b4437886e118417b84c7035224640098e9d1d56303c3c582990d9e303c297801504ba111c7e78dea83630aac0d8446188c2003421b84a505ee131c0d48919002611b46c58c0f0d9e1e2c14c8acd08ce37e2236c46105ee10dc25284c70352004c0ac8c0f0f160a642d088f10a5e380a230c437094a0bdc0d48ee3094a363426389190026303c5ed83910f161af414c88a309ea11846fd873b04b9118689f87410efd10de0d48583002610da17bc1a90c1e160c81181a90b06004c17b8ecf01563a8421bcc0f086e1e2a17bc1a91232004c2528c0f17b61b3c3c5839105321af445184bd08c20bdc6c8800d159a37fc233c485002911862c18437a07206c60dc81b0881f0f1403441a9881e0e5c0d4876d1f922b720e4c0af0391103e20781a8868300341a0840b24a61f4c1e28d1516de344a15ac00b0569103e2bf876b05ca0e56057837f875a0db619f83b686831074057807d12062b2c19fc29313210b9644d81bd036a06e41528a2885872e841a042698f960eea0d4c01303521c842bc8397173e12b446441a98e760cfc1618269098e0a8c1728e1103524aca172c4c71262220479f426982b2131c1348df3084a28bc3e98cd11f3a002c7cf42698afe12941348425105e0814700929b1c0909a6252800d1c0646440dc8787045e254c09d8cdf04d201d41e286d50f960db41dd42c3867e1cec2bf801305863ccc7578f311e6a003425280011dce1ffc41182e48587004c1618def1c5e00342528205083e37fa161c01306fe3b447698d811d9e08f406d80ab0e623a84223831106de130c161918883830704271437f8afe004c00684a506fe3c2c4c68f7a86ff08f4457837f1e110cfe39d8013067e3c747558e091e463c7c6cd8f21094a116c06d8ee312721cc219fc33f081e37ac1958e1d23221e1c102839519ad103e263840f086e3b0475e8d7d08b62d6a21bc57f094a081421b89cb1df234c4004898c886f3bd43d4897a881f36bc4e08f5c867f15fc0098ebb1ea63d3c70c82f71ea245f411e877d0fea206c19f4393827623f21bfc6fb03721e1c1afc13b00e90cae6fd84a51bd50bde77984a51d750b1e7548f1311fe31fa143c277038909c624c91a08433303438088aa84271c042f4420b9fbe3a5a0f7c9d91fc107868db8fb480eb1d643c1810f14ee07aa020cb3b0b6100ee89c912b0e35004e020803b0082004c2bb861904ee01d414341d1843a))) (q (ReplayFast.packedGroup 6 0x26ec376892f03f63454384841d00fa016c408406380c6054601681e30216054463f8b2d053d0546016802103c6042c1a98151165a15fc39d856b18f2052c63d887b098e272c94d8c41083a0d4499183cb060d05460f180e58216161c59680cf8ad6157c0dc8787127a075c46586a3031900b601680e5001a033c0a886fb02aa1d643b28ac282ab0034252858d27d6000437d86ed05721ebc3ff87590e1200947c24151894a078c0858cb6819f003440e802102a2003425281e302161fcc2128cb5019e060a0a8c00d103a078c085800d094a1bec3b283d51961039601684a51ec2078c085802d01ca207401681e30216129464c40e5894a0582016c0e503c6042c01d802d02a231fc1c785611b32055468c415181ca078c085803b01ea00b4010866302a206bc4e88d94835f16243f984250f2634541c78155860606420a8c57918fa2ab463d40e5807600b477d81e3021603d43318ef7040a0e3c2b08151032100ee01680210076003407281830ff2111c219831081cb00840068183098e00043fc87cd088e499c1e783bb077a06e42ed40cf80021f3426387f9088e41c43fd82fd079e1b041de83ba807700ec031c00501b900ee016803b0af216240f1810b083e081410f8c950c12326201dc1e30216122a016c1e3021600ec07a8063019e008401687f3084a3c4c39d8f0e819f018c01d8ef50afe26ec1028ef70ed63bea031c1e3021600ec07a8c7918e631f40f1810b004215fc63f873b18f621ec14d403b83c6042c24580dc805b00148ba89bb00021bb43ac87fd04021ebc3848025800a055c1c0912f0b0a00942c980e50ede0b9a010c021002600b40318b2d0075018e0108b2d002600b475081e30216018c0098ea103721e1c8c8886703be097c19080ce80c7004c016802100c61bec41087fd0b0e3b4c7678ed50f0e46444a1813b045e23f47684063805a004c0f1810b03fd0086009802d1daa004c0168ebb03c6042c238802100761bec3b288210e0a004c0168ed3047647f40aa812e8077025c76a402d835e018c01684a50af216240f1810b00260b0c3b2803b02822b9c8fe821f1efe181c7be42c38df645d40068c90835f2cb401641918bf64e8c4364063805a2cb4010402d802600b40318185894a3de2016c063002612946e280630026078c08584350076061400284a5024e00b4573805b1efa13444424185894a004c6e284a500263d540408d448077004c0f1810b0075018e0f1810b0026018c0c28c771e0e00140ab802106ba295c784418580c6160c0f1810b03721e1c8c8893d04be0c8493980cf83ae25c42ab406380c6033c0098f0713760814786873b1e11033e03181e30216161c0dc8787232224f411781d7031a0a649f381ea81030f140c8406383c6042c0098c770b0e0084031829f128610e465340638026078c0858009183d00860f1802080771294655402180260054161847106a6052c0108ea118ee34446c883c5002600040c8912123121ebc783818f06de15e48118f0d06d62324304870522c60ce2010c013002a11c40108c671a020f1400980010f5e161476a86591d9d00862c38013004200ec66388e506aa36fa01dc013186900862c3801308e20d040c2917500021d643c186f10dda1ebc406870b0e2207ec04087930abe06bc1e2805b006214b43d2804306de04240678311236a00840318447079e00ea0d7c587002634fc6a0876b04350206378870b22ea1d641c08157225e16140d7830f0f22063c1de841d00d2029404085d68683161c0098471068232941aad0230cb2086a1a0c5870026162420f919103720814430893d194e4b74465876b09c24922161c015002632447798ebb0586004c7a78587030a3d444d490290f550b0e00282bb82ae45d48c881b9045e01d200ac2bb068215cc46d810b002a0d4c1ad42bb802a042c1a082bb1cc60f5c083810b002a0d4c7348ce9078a002c737835b143a3fcc815853b1cd639b40fd842505850d06085801506a60bde1ad80188577004c7334255a262424a105c0af09ba0da41fa921a83330e3446d83e5033106a611e845b0dee132484a410b8216082c17b810b0352082e2b9854c83330e34009932903320da20d4c353002a052e33d80188217052c08580150352095415d87f3084a067410542bb801633da122c66d003106a600980151d19052e0858341048a00540a582bb0df61fcc3c1841d084a351c1aa80af11e206a21aad1171bc10aee005857f27b62fdc11d8cf4835301f40fd822b23be3a520a5c01306a633bc00582bb035240ac576814a8683091417bc0150d31042e122801506a60bdc73d83530ada1284815810b1cf10bde2508018833314745cf854f0331091617b82450682160c00a902b1cc10d0617b8341048a005472f8ce700160e1c1aa8e5a870f0f5c0c1435586a6398433d82b700263964814853b1cba07ec14dc5e505350d0617b80151ca90bde1228587002a1b9400c429b902a4c92122c0150351072e00587f2835315642b68018833312bc2a3880482df07ec312414ba45e47748a041478b0e20ba07bc001104608ec0f0868123fa43fc14e829b0cae052c0a34015802a02ae2bf8628812f02ac2528ece8063002c954402d9a2200c46a24015802a00b404b84c701ee14ec2bf816f27b606640058d2682df07ec2b686e507ae05bc11581a9098e) (q (ReplayFast.packedGroup 6 0xbde00280090726131c1e98fe9184a0acc61342e9800a00241c9892d18250aee1bb88e1076a483210fc6530c2a10ec5da8b8b177e46a44f78559116e27649d88fe080f70f4c00087cd125e131c20e83bb12420b6201bc3531c6e31241fc9226806700dc03d80331d99051e1c781908217000c67d407b802a004c01b80331b123b546848c6f00061e1c09d835b019e24243fc406387f610ec5da88b70b7500de01b806300663cba031c033006e108469e403b89720eba01bc03b006e00cc6d3403b806e00cc01d8b2d1e4a349c00a8c8d000a004c79b83c50b12161c3d284250436087a01dc033006e3cf400a8c8d1a4e055c00280131e6e02047928e6f00f6033c2688f40806f00cc01b803b22ea003402ac1b923221e1c117835e8077004c0858587024e0d740a38055266232d201bc063006e00cc0858c990b0e00ec86382e880c7008401b803300c6051c15d800d0b0e049c02a86fb00021bb43ac87830ffa1ebc384880d04020094044c79301110aee0858127196a14bc02a40638216326400282bb1eb500de5968033021600dc0028587024e015437d85b500c61d643c1880d03f623345ed833300f900de01b82cf8012309a01bc12700aa00dc21c8cb4851f1074212839083ab2da458f413582d229bc65940e18bfe1742067c05b110901d675e800b1a0500ce0198075019e03847938d9d1d5a3c6c09a8c830b0206e41ea8229036246443c381cf83aa06340b1819f049904d668e808105ce3ca2070cead1e36003407081ab083a215468e40e19e5610944978e64819f00cc03a80cf0c463c9a067c03300ea033c0d48f2a819f3ab46ce80e11906001406740e187f63ca47328581045246441598e0b045e278c79640cf9cca367426386f120ea1c2c223858124c606e424b8f2d1102382c04e8135014a04ec58c8d1c80eb00cc03a80cf1b36038432c8da081c300542c380e10c3a3f9481440e1985e35ec0ab80131b3e368c21285e708663692067c659002a004c0678f1d06823cc464280811a3d033e00a843305ee00541f5858724c606e44e791d90b0e0c4418792ca80f7055c00284c7125e1bec4dd90750c421ff422388330b2901d62c38b2d002a033a035c45b0a6100ce01980751afe01ec75c80e11d8a0adc0358cff001616040dc83d5045246446f681d5045e039689c844708ed01ae6328b5d00d60f52070c07500f63ae407085811c8e08a44a840e196ba00043ee8e47125e28bc20e832080d700043d78a0708aa01aa03dc07500f6188c762407b80ea35fc03d8e470b0208a426382b31bda2704765407b8b021964067407581ca161c085848b037246443c3822f0df61e0c0f58299031a075c32c893c8067038403a803301c210c403d8397087234e40d4c581128501ee1fd8d371a6a16044a18d3904520acc66c89cb1a7500ce070803300eb049c30180548067038421880090872073c15b80330352002403d865908ba327c7b4815700e901ee23384c710de24bc065841d00f601fc0fd828f14c225820d4c009035210e40e7ca971b7106a615b84c707f6002423081cf08ce06a4437892f0196107403f81fb14c24b641a784831edd073e26380af059e10dc0fd81ce88cf2a5c7134461801210e221bc009075a264409d8167022225744814033801210e401940e1886210840708015024e10da070cd351a5200343eb8d3901c20ada011c41d00fe01f406580a500860cdc011443780aa10ce30786cf03721e1c2848a9c80eb464411781b9083e01d41029175193d08a60dc9263115206f40d885a71502063411490248863108413341d5802623bc24881d5114d10860dc800923221e1c117813b12ee01d20eac1d524dd099e2c0826687eb024475843e5878a48921ebc8950bd613842f643d58b020cc21e0c4c705690e5e004800518390e4e0048005183d0e460d58f2a871b160444a40fb81f6385a1c3c3c511c100ee093803b1e490d760108f3686b7160400c4355881a1014205434180423aba020c0410b650ce62b681a30ba50c860d58ec8861f12e404e430780ba3a72181c4570ff10bf63dd87af17050b9e2bd9110858f4dac94a817e858711f42f042b38ad64b6214dc8df18d9098e5da843b015e27fc86e89ef0ab613fc1a8425f8006016c4c586f0846f000c0a741ef8876427a0d7c14d147d0586218859a82ab1f74413415186f605420a9c0db0a8905463428358829f0dec8174089a0561f1a031c1ef13b2098c458850e805b00b45968055094a00b40f1810b0026018c7c28cb70ad6402c30d89bb03f60222031cac9094a078c0858cb1028647f43b28977184d01560168b2d00aa018c0a78f111e3215fc3b586b51e29053e2c3802d03c6042c067829e80c7015401681e3021631f42c380cf196d01560168b2d02a2001437d8759029e018c01681e302160b1c789805503f63c5c044c4d10111053e031829f0059022600281570f2202944fb40638112018c0168b2d00ab0544016802106a601540a584c7040a364c0ab8915253615ac3aa841d0fea193202ac2050c3a0544002802d00420d4c4dd808700021bd437693e91f2e45047c98bad176238043ee90070e120a640a9814f045e08dc0c782b3031a44540a58a7b1292069441b892f014a016c21180230a6e0152044c06302a200b459680050042078c0858353152e0224787814b1b2a) (ReplayFast.packedGroup 6 0x4e602a8063026a360409c805500c6067e0e78d88827301540318d7d026a36040318055043e362209ac05500c600cc1ad8935098e354c20489831b0d018e0cf8139006601540d88611026a018c0008ec302c614d476d41b1836206e409a8a49232106c609a8063006601547618d0903530c6c76d41398272067e09a806300aa0bfa09cc055026a3b540cf8983027204d402a835b02b237da0cfc1350066015481e84091dc104e602a813500c63b0a09ac13905ce018c09c8135033e073c5ae419f80c604e40198055026a185400087bb0f5e058c5c181cf18d1058e3d787bb15a904d60198055039e122c09a413980aa018c0b18ebb0986058c019805500c604e475d80010f7615842fd83d30b020b64499836f260e319a0b1c13902c6067c1ea8b5c833f058c075803282c700cc02a806302720d6c1e984c71fd216e4760413982c6018c019805506b6067c09c8ecf07a6131c0ac8fe91be2199476c413980660154031835b033e058c09c84c300660dd41ad83d3098e4f3c3da87b70f923f4c1dd833b0f85067e75d83d3098e0f1c7f38fe91bd6111c5a98ec0827300043ee81390b023aec52d82e51bd5058e031803300aa0d6c0b18b5d1d760f4c26383c71fce3fa46f5844716a60c5a0b1c03300c6015409a813981d6024476741359d7a076c631406380c60fec09a4063806601540318139026a2ed42b593091db63b7c77083d312f2098c6fb406380aa04e4031878706b6058c0da903d232208bc0dc81a9049a067c0c682990e8a036c6fb41a9837216048c883d7071a23bc30d82ed031a17148454139821e04d609a8063027215ac1c693090b02086c0e34139826a018c2b5838d261216040dc821b139d04d610f806380aa018c0ff825b00c600cc02a83d30ad6303c0d4829a80c7018c01983d300aa16046848c6f04be489c76d838d034a2a6c09c406380660f4c02a835300c6319c680825f244e069476785db181a4de41e48a9280c70fe4019405580c60154086806300aa002409a8cce80c7015403182cb0362018c02a80090c56349a0d8c03300c601540048d1f1a4e0d6c1e984c71fd20ffa0b4c44712aa4a0a031c05502d2018c063800904cd018e17b83fb02d2015400480330c5616040318bb507a606c46a58d4f19c625e46a841b180d2171a0b4c16900aa00246a2816900aa00cc1e980090362260c1ad84c724a2338a0d8c3d300120d6c2638fe91aa105a60198055026a0024006826100d205a41e981a99fd2131c1ad4169a5b234c20b3c3d3125504d617b810f835215ac96c85810f0e06e40d8822902ce06344779025033e12449c185c50052436a081c0af06862b1206ec3d321e101560b4810f1b4e00cc17b810f01ba05a40818db30b0249ac09a80550f5a0d520b4c2f7039e0376198810f05ee00cc06e8da70b021e1c0dc81b1027605a40c68da1031e0f946604355883e081466580d11b8d0cc6087810305ee00cc6b68db31b56160417289351ab1043e1aa80dd05ee00cc41f8135021e0e3a0e7c58106621e1c0dc919105ca06c40e7410f8df61d642c08787037204ec087818f031a06c448e8f3c871f0bdc1aa810301ba00cc41f81350b024ba42238f25068e3c8c23182e51c110d5606e803302060bdc1aa835a836b16040de889b036a06e40cf8a81058a06321aac0010f5e0e3c1aa8f370cb2347c0688f30871f1eec78e8391098e0f1c1c74135a5d605a465981350cc2034a1eac1690f0d040e08180dd0ad60f546cf85810662369a1eac03305ee0374081835b126a355c6d3858105c90ace00081548207037417b81030b0215ac41f83d5261246443c381b902760f5c2f983fb1e821bec3fe8f3d24163d0a081c35b05ee037401983551e6e4644117858105ca0acc70681031e690d563c3813b0372160437d80010dee3e5c3ac87dd0e8607ec087818f031a0a640d889d706a90fe603d835a87e71e0498b439786de081a1c7c9831c1105563dd815485af17ec43685d1248a48f416b8a2a86bf37448638dca866f1804295430fa5d6372a17bc2f713be0d6c187803305ee0cdc8ea8d9b23120f14660433785ee00cc19b8d9f0622369a19bc4c7126a10246ab89831b490c3e17b8033061e0d7c19b80010f760f4c1c7922712663c947e48f1e866f0d4c00087bb066e0e5c4c183f31c2a3cdc4eb888687e706e42c086090d9e25c424d83f307ba145c28f88a3119e012c339439787a624cc1c8cf1d04ea3c8a19bc3d300021f346428c81098e48341dd83370fe50d7e5da80010f760f4c1af922703523cdc79e82750af64cc47a1435f83523232187c03305ee0c3c1af8001071e0e4417e8f2487230f4c91380010f5e1eec5c182e71e3d0e3e6408c8d07aa288c1e28c1886bf0c3c17b803306be0f4c9138581112a185410d8f3c86bf3234188c61507190c3e17b8033061e00043ee87af06be0c4478e83770062347a188c0010fba0c4441b845708b20e3c4c18be5125d0e3e5178f2286bf32246428a2f19010c3e17b803300020c3c1af83d3244e3cdc32c8f3086bf00cc17b8001061e0d7c4c182b3098e221c70a435f80021eec13a87cd07a6131c4979227077610744ee8f3a862300043dd83d304ea489c79f8f410e0a3ce2187c7bb190a09d449a8c8b191a10b462142f781ba00240028c11091600cc06e835b000a002417b821f184d))))) (q (q (q (ReplayFast.packedGroup 6 0x37d44ca8df28203017c1e9856b181e0a6c11d827516be3e44682916918d5017e00e805f1daa3b0c16d80ea810b093c504405f80be0404019801d010a0f4c75481390aca4c6c09a825b021e082438b413982020f4c0198ea900be04e40a9c23908b21bcc18e892282733b6c02f80331d5234244ce8c6f03c60e546fb41358de217ec2be81352419043e0878df6826b0dbc90488c9034a19749bc410f81ca096a080c01d1da903de0ff80e58c5e0e8456240859daa3b7c75483d3132a3b8202fc01d00be039476a8ec30afa0f4c75b8edf084a101c37984471bee2364964808481cb15ac99b8eb6813f146445540638666244408a405f803a3b841e9903d1fd23b5200ec05f0c46007202fc06300bd024e1bd8ad680c700742b58b8b003a15ac984806300663aa4770823b00230f4c2b5843b002207bc867855d077a0f241e5836f279e43cc3da81a50f920eec25e874d0a3e251a031c01d0ad62e2c2b58b8f1d6d00de25e83ba803b004c01980371d3e03dc29a801d1d5a024c72386150806402436781750a5e2d2c285834712e2111c23e81a50aaa018a00ec0f7002600dc0498e471d72100c04f801d00c608bc67f800b01c903de0098037012600cc74f8eb91d96040475680131c8e18545c292eb19fe3b1c00583c521f21e943b2841d01ee0c82080c013006e024c75c801319fe0f1400e8751050a08bc156861500663a7c97580c51d8e18dc13884cd18ca0edc90b80af00ee123c9254093806e017e0098ecc806f00dc009803300be303c367810f1d3a0f4c0498eab02ea11dc5a5850b088e11f44b881010655024e15b86cf181e00cc04f801d0d4e0cac12480db0125043e01b805f07a6303c23b8447117243aa080c1a5132d024e30a857d0d9e4bac0b4847680bf00dc30a80130066017c0f180931d3a3b041e98065097e37ac9758ebd19fa2674631808b0d6e02bc14983ad076d024e02f8033006e019430a92eb01260f4c0f180130202002c04588f51a06122c11d84bf06ea43cc66881a515021adc565829302f504061e9861525d6000404890eb0f9a111c8c584bd231a0eea049cea300ba024202fc0370c2a00cc02f8e9d1d823aac00e82ad00ca4bac0628ebd01263afc0a983ed1bd5017e01b861500664bac1e9805f0202002c67d800b0c2a4bac009801d0ea203141428ff511ea01d4245817b02ca1adc66841018066185497583d300be0adc08083f507a61854975801d018a0fb407841019016024476c40f199a2158c6f8405f9d46017402f8cf881271aec35486d5042900de76180370c224bac80481a900d100de7618ee1006a00dc1e982ff1a1201541e28df7127e31bc37d920d25d21d9413e4037806e3ada02ac23b08c6280a01bc6191d864bac76d8375279e1ec47ce80311a1100d67548033820200cc01b803500aa04d401940639bde004c6f6405580664d7c0198055006a362401a8033021e100c0318035006603c401a835b00c640f422d80db081a1f543958939012504d602a8ed4821f015477040f1827237da063cc690006340a01bc055006d00d6019935f006600d403180378b022fc430c80130372031c31980372495031e009817f0a3e0b1a01bc4d709de134c28c849a806b031c01a80631b8900d60638033031204d401980c70312043c01a8037001a00cc156835b11261bec0d287590a6603c40c64189818e06240318033027238ca0c4c035006e00340fe4135a6be04e4718410fa6be3dfa063c033018e043c0318134821f043c01b800d126a0d6a0b3c88107720c12087c0c7006e018c2c08033024e052c66784c7056a2b1c6e740c780664d7c01b800d018e09bc087803300c604e471f40c7821e00dc019800d26be015437b8fd30b02049c0a58a2f018d043e0878037001a1b4a087c037001a00cc09380550272052c0b38e2b00aa06e42c0864f202e28844a982511196043c0824167898e220209ac1391ac900de0198035006e04d46d5935f04c2059c09c8e1882cf07f47a94135806e04d40318db2826b040401b8167026a00d4004937d07a63fa46984167806a00dc01982ad223a0d6c1608166826b00d401b813526fa10247b0413580660ab488e82c125d100de01a8037031204d4019418980ae00cc09c82e906b500de01b8035006601546e2813900aa4d7c71980010f760f4c8808f7e806f00cc01b8135a3221e1c0dc82510aa2043e1508a28806f00cc9af803500660d6c087813900aa06e437d8759006e141c8c8878703e204ec2ee403780021eec65b803722a23e12087c13900aa1b4c49a8d64818f2b1c7c3403788b200da01ac10f006a002401980551a7900d601a810f00660154063403580662cb401a8055053d043e031810f1ece00cc9af810f00c600cc09a813984ae464209ad3a11ee62204715410f8b02018c019935f03721e1c8c8813b04a228842f58999054206340c791b082034d7c01940638066015681981b9055a1e1c0c48532806701540318135020201540318eb7006601540318d7b026a043c1e982e71d62017c67d413580aa018c75b805500c6043c1888eaa821f01540318eaf006601540318d7b06b60f4c2638fe91d6a260c1e38de880c704d402a8063197a067c087805500c60f1401988e1185504d602a80631b02043c19a8063021a04d2087c05500c635f409c810f1b1104e609c806300ad) (q (ReplayFast.packedGroup 6 0x5e283801d01fe186c00b816502fe0e8438b841d1e5e3dc471581899192081452f417f81fe3cbc7b88e2b05ba328a00bcbf9087e11045b4801708fe197c23490cc82cb007407f80e5165a3cbc7b88ae7194503fe0b880ff02ca15940a982d706de063c0c184c70b1a250462540ff81fe05c61d0815281ff05942b2933701fe328c02c82d682cb03942b2933702ca054c1b7816900120014613416985660b646e8416581ca2cb46de8ca302a6050469e836f0191057e0ee84aa82a715ac99b820682a30dec4d58bf5079e0f820a5c3c90732436a01ac4431fbe13b45c9908b0456191c2e680348293000c1594145843a2ee40fb41399ba235941ef8d76821b15f40a840a99fbe2e4c05481d7163902e62b990d50216018410e81f30bf24e0c82380b905d5042e8479373238618d2080c01306b903c60f1826881d3004c5cf40cf872607fa064c003019d01d63d48074813300cc0af405d80ba0262060c6130c7500b6083802c815308ac4fb408580663a82030c17101d1017e005834880af00340644035896e0c3200ec01d006a015c6c086150326007402b8d81006a18540098d7f25d6360c6be810d0121015e00e805f1afa015c01a81ab083a215465e405f80ae2a5c01a405780c200746c280571afa109402f8d7f1b0e115c51392fd18560dbc1ba8d8311922b7465e8737096623441e28ab480c300746c280571afa10940198d7900be35fc01a83c30e0a1b3c2be8d8306ea4bf44a084471aa6130426a863d11b20a2c1178a090ed230aa02bc01d00be35fc0198d791b0a00d4593856b181e361c22b808500ae35ec11d885716be1d943c1882107a204b409781e703d6070432d4057806600746bc8035181e361c20180c5055a01245d783c31ace18dc6c18409015221ac26780571aa6145499d405f803a361402f8d7d084a04343f9405f806a180c2b5801d1b0e00cc6bc857f0182290c0cc8d831af630ac02b8a38806b362400ec01d00be00d476280331d4201841a08959012d018600e8ed5006b0184019803501e2017c39d8e9e81e301840198ea501e23a742128307125e3902078c061006600d402f8e9f01e23a6c00a8c5f029633e4001892f083a180c2b5808526461b347538b69163e01ac6f340f18e2a3a7a01ac0610069031e2b5808480c3017c06380611d9a2a5c75c86ab035610744978e46818f018439d806101e2031c00a825a81e3031c00a861d0a5e2e6c5cb8c6f1d6e3b840f088bf0df60ac43b2869923fa0a740a440c78afe2b1a030c0f100be031c03086ab1d71018602f80c700c203c40808ead1c8e131c24b8ecb19fe000c632862f026a27046f6410180be3b240198617055a2ef472381f9217a131c117828519fe083c15a8003031a3ae463281010a0e3b2c763828d13c64e146f640f180be031c7648061003a042c0788eac8217017c0638ec90216274475c410b80be018406386fb10421d947648b851c8e24bc3fc84971d96078411d88bf08a647f40978621034e0fa2078c617055a2ef472381f9217a24bc142841d084a083c75c818d0ad6021486b8695099e1ab2063c061018e03c400a848b0df6000437b87650f0620843ee87af0e860adc497883716d610741898447021604e42c8803082733afc7558c631d82477c0f0823b08a647f4310827904060a740a282970cad042e00a8c0f0982135412e88f30516240a080c60f0d9e2b3c60740f784ba303a078cbbd055a42f40248285055a15fc521820f031a03142df901b0209031e030857f018203c400a86030ad6021407b80c70536040411d82b7021631ac4f18c3f021f233458f81d507b60e24589410b8476000c0a68b21103e3412080c10b18c103de2b5808500021f7415b892f106e1074223932316d241c2078c71500c3018476f8ec3084a0bfc3f94085879611041a8406180c20074684857f207a15ac46d8c6f04b645a40008f8d0fea1f74205841d213e2fe41a7932307963b6c1b789a680c33b3402fc01d0066017c0308ea11daa3f2404b406180be0074030808507a62a5c1e18fe91d8223d407540858a5e017a030c52f1dc20f4c81e8fe880bf0074019805f01ee01847508ebb07a6025c2ba80851da615848078eaf04760adc25f8def1a02130c1e292e9245e24fc223813b083502167508705012d018607b803300c23a7418380ea80c301842b0810f01e1018602f80f7020201841e98085021e3b7476c842506ea23d43b940f181ee017c080806102c9021602f80f7020201840878ec080c30f0c1e387050d9e15f41e9808500c203c46f5408587a63acc7558de91d6210942038375088e1dcc26a863d010a0faa080c0f707a604040a980eb001604e20a9cebf132a3b02080c3d300be0d4c00e83c31fce111c6078069020216243c982b512750406367857d0c1e19f444585471696133c44c40f780be040400e80331d42025c2b28baf1d5e420476983d3056e12fc07b839705b103de07b8dee8203040402f803307a6125c7538fe9098e3902080c10102a6043c2b58164821f017c22b810f04e905961e9805f1d6a341c5d780c5055a3b6415b84c7009218dc4ce83c71fce21ac63684cb1be9054e24b805e821f1edc7e98837056d0406080805f00f60ada080c1e300be04041e9856b0c5e303c09a8153021d04e668289951a0d04d601980af158a0eb41d0836c821f) (ReplayFast.packedGroup 6 0x3cc479d838b056502fe00884a5003a049c05f80ef01db15cc94e85b700c643549c8820f020a0aac36a810b04d603b2077c0bf002e0044252801d0ae64a742db801121aa4e440818104817f005c00884a5003a15cc09380a901de303c05f8135186a370c6df80931b8104d64038c3b199a37246e6814d046e000c5fa837b13561434224892f110a1ff421185a908bd03be00884a5003a005c2b98c0f01de04e409a82bd195104e615e8f7681df00442b98c0f07a6049c40380ef026a316c2638625033a19045fb83c71fce08840c081df03a608bc6248447063217440c680a30d3647c42f7413587a60dec44b93cf034a18940ce87b707e60632077cd491d2232bc001807a81db0c0407780ed0aba4982085c0af10962a044c890270319040e15585730c1e1b443578a41099e14fc28a862517ee240487e410183f608840f4820f05a902fe6ba88071add02e60d1837280c7185c0a240178022129400e810b0172018c0088061073a0dbc2b990d501560414155835320b6005a05cc011094a007495d8206813f13b42ce8b9280c706744364017818e19043f080d7180204ec0d282fb05ea04ac48980a28023004400b843b002642d405c8fa507ee018c1d7809f148d02e600b8011087642d406385010c81027e21d801300761f941a7834b0ab6154c7fd4011802e1e7c00e8063002e2ed421d8013024e031c0f783c9219e004409a8ab7075d0046031809f002e2ed40098183002238547a08f3d05de3d0a008c017176a02e411d80111aca372c1778dce8173005c6e88e3f0472004204fc0170ad6171a031c01723360e640638063177e157421d9065002617ec424874d21c2027a00bc017235e005c09380b90ae6435432080c70c4a067441e83c9052602fc10e9245018649b4107810503021f8400a84b502060bc44be82f30d2e045407f861b091a48ec2ec852881ff15f428f867681e706742fd92448173005c2b990d500c202e405581050a0e083c30d86d926f102ae0cb816c802f005c00e80ab01e615bc27688d5113a0dbc07f8f791e6e3dfc0a191fd0eca1ee49e78dc481ff13b41b7856f113a23541a980ff0286117409c93cf05b21edc004872d19ee35443df8ce281ff3cf46018f8508ae251411d8857239a04f43c188210f6e477c7da865b1fa60b7c5d4846481e703fc0558017003a049c7bc8f7d01e63cdc4bf8e33020204d46554101840a001414140f3803a005c07f8f7902863df40558101195637141e980f31c661a1c0a58f7e81e700747bc814306a6049c07984ab1efe08bc0ee86811f960dbc3b34101828600141bd8d4502ca371207fc0ab002e007407f8127020204d40a881531a4e3854004826f1b4d054e0a1815325ae25fc0048d4e82a7338c4c28e3c82a3352c3338e388203054c0a885590afa050c0808c8d0d4a32da0a8c153003205446138c3d001201ea0a8c00506f6054416c8cce82a73cf40b88cb081ff005c00e80ab01fe054c0a5856b018e18bc0bf8189098e0acc0b48fe88313050c74b82ef149a37941b78ac482ff35446e8800907a60c1471f80af13de0ea474c416980120f4c66741539a96372c00483d3060a38e4079856b05663e1207fc0ff029615ac0808cb7184e00241594101800a0dec0b440ff9962001474984c701fe10247c240ab802e0074055856f113a040446a8f2f1eda3dcc0a1823b1a7a00249174101815600742b7889d005a2354276836f002a32346d381410192349a055c10102a602ac7b3410182a605fc0808f6682ff054c7b3801d002e10d42b580c7266e043c0678e33068a3dfa0a9c017003a049c0a9817f002a04d40c1cf2f1eda3dc44bf8e2a826b04d42a0839b14ba07745bf417f82a6005c00e856b266e05fc0938f6d1ee63dc469e814324fa00247158839095505fe2bf819882a7005c00e81530306186c2b5900b02fe327464f8c83136e32820c1c153002e00742b580c7030632346518cb51962043c4bf8c4a830705fc2da8bdb0ddd05fe7978ae71ee105c65738f8282a7005c00e814b02a615ac0638ca3196a32c465b810f028649f46254153803a00140a08245125e4fac378841d03f63e3484f807f0256411c0d288c68297184c22840ff898e00149f5892f0dea41d40fd874120a60a64202401781fe005c2218717003a32ac2768399018e018c07281a508860dbc0a540ff802e007407f84ed07320dbc22187170a0e18348638589018e018c07281a502a6050409587650f7247349e7835e82a732dc6468c3d07a60c920a5c141000a2acc09581fb0eca1c3403e40ff802e110c38b8bf90a0e1834863801d1ee63cbc5648ca281cb30342919378802f005c00e80e501fe0e8438b841d02e23df479b81891c6503fe0728017003a03fc7be8f371c660b7465540ff81ca005c2b2801d266e38cc7bf8cab047e05040029187031e0b5a072c017003a039407f85070c363df479b8cab040a2acc0d28a55018e052c03140ff81fe005c00e80e5195637140a0800502a635141b7816580b626249e740ff802e2cb47b340178a0e007407f861b0aea159400b816507421c5c20e8441029617ec46480630cba295445581a5079e48240c187d50f8505960b280c70296018c36b8a55030622ac0d284c70fce0f3c9288c4a82cb15d42b280e5018e052c2fd80630dae295445581a5079e48243f382cf0de1))) (q (ReplayFast.packedGroup 6 0x15b403880a7843a0732030c0612705027e1108293024501c62b681cd045607ec070929d0186435403880170022190409d820f0fc20a6417680a7017e4e8404f8e651c160f7c79640bf81c2030c86a929d002e08ac0ce9373041e1f8417680a7053207ec03880f3017e0dd40b48f4081e706745fb81e9085e1e0c87c87f081c307340388017024e08ac30d80d584560674320924503be157c2cb813c813f150c21280fb02b23a02038c0ab002e004409380f30ab2156c2b8856700f203840388187023a0cbc409809f00fa4e0c06a8b3324a901c607f816b0ace15c42ad855902320c549c180b710260c2c17682f9031a19cc08b848900e20e9a08cc16b020a09940cd809f0592063207fc31f016a4e0a070c5670ae2156c2ac8221044a046408d80e1031a00ac7dd881281c325f407082ae80f302bc07f807d00f22a04254853f241e4cea07fc0af0232046c01585df12fa0632079c1cd0156030c00b822b0376067432092450fc225f4179857d0be217f45a583dd070a03fa070c2f3250502ae2b681cd0ada08ac00b812714ce005c11580f281271bc437b8f8d0f0204e2031cdb31c424d1473d40618d1a17e2013c3810cea4a040184017802e07442b680170026004401380611e3634741e28b4f1e5236740e48c830cde4a042c24061804e018405580170026194c86a80d70126303c0e480631a6e34e469d8adb1839018e1e2800b002e004c00080630f5e3dac2c2813e80c3009c00b80130022054a013c0170ca6435406b80930c2a018407080ab02960f4c6608da11b46303c0e4800b06ea058c6d28027185d052e32990d501ae024c0088c0f03920a1c0818d231a4a3064690837705fa009e387802682070f14911893f190d038603080170026004468d80ab1e3e366c0e48c8110b607140a6816480c3005c30a801100c202ac60781c90206137c0708091076a238461b4103802e185400883d301c300dc15e8d49067a024201bc00b078a4a8c40b87cd006d024e21e85a280c3005c30a8011024e02ac6078061039203846d68db11b5e024c61840e1857a00447ac8d31033a26745fb8c97045e08e40768e1e81572d3c00b402786ce053420e8bcd004d018e005842f117e063c0fd814a80c310f42c5822b0c9212748738fd4802f48442b680ab00c6004478e90d5002e402c0ce929f041e1f84155869f01c2041200bcd1f078a002c86a8f271b3e0f4c9108f3100c2083c00b40aba42215b403181030156435400a8011024e0674320853b253e472410785ff03424a82055c0150022071486a80610156041415586410fc204ec0b841038ada05b4031801121aa46bc320829302fe040c6ce8da11ad6368c660837500163f5a081c06302da040c68e828f10a9040e031816d235e02fc320829321aa083c60787e102a2040a05fcf39017e34820bfc13b015605cc08281c505561f840b8c1a501c505b600880631b3615b478d83d31cc6131c7f483a282d3049c4cd92fd088e115c7098255267501b6202883680c701b420081e3002a00442b6819d024a07ec320813b085e018c3b28783027304ac34581e8820f01a4472879280f302bc169807d00f213ec92a406d8272041c0368d471c4501b6083813900da34d47b180111e8a002c1e2819d0c8204ec8028c9b107203b2083c13900da0044083816902e246bc0b6417199b20564676416d8016190409d90591c4e0f046ed41699a8e385a083c10702d246bc0ce816d1a7210945fb84e5045e03b460e416d878a4014005819d0ada04940fd8bf7117e08bc076813e82d334dc05f866a820f041c00889bd02a72fdc11d8c0f1e95054615580c2827346bc09c414b801609ec376413d8526060209cc06d002204e409e814b1a8e078c5fb823b0fe20c6c71b414b9a8e0af470f413d8c1e070a09cc06d0022049c09c856d033a19045fb929f024a08bc11d81fb01da060403181d30f064c543f0413980da0044093856d033a19045fb8125045e07ec07691c903be074c95e85d10fc21cdc34d8299120207a433b877d0f06111c7c886fb10620df2076c0af14f6177a061d0d527224a7408240bf884a072a05dc6cf0c1e0a042f88b4b07ba147433e409f80fe01e45998445061602bc48b867880db00442b3806121aa067432080ab26e604ec082908105561f840d2812b0eca0af4031c33d0df5005e2fd937901ca303436a83dd07de0ce2008c011094a005c5c585730039005e00884a5003a02ec00b857f0ae604d486a80c70c4a2da4466822120e20454107851e802f15cc00880bf024e018c00b8f27181e03b400880631e52049c04f8f2b0ae6303c79686811b3a347486a8c8300b618940ce86411cca088403691c9098e1a4410780c311421a843f04135887e4c8a05fc0bf0022018c00a8127165a15cc312819d0c82472406181d30ba21f8434f900a821f031c08740bf817e004409380ed017e02ec0938573002e18940ce864103f608845e881810476074c6508d3b0fc226fc4d840bb802215cc03090d5015602ea05fc0110ae6303a04fc609013e02fa077d385024102fe22185b70939005e00884a5003a15cc0938c0f01da0044252801d0ae602fc607801700c6049c05480ef0206367c6d18c2f035e3692081c103190a267468f410b86f60592081c10304ea115c3db8fd3106e31440d78e6a820734944ce8c8a81df) (q (ReplayFast.packedGroup 6 0x1d42ba805d02a212947bc815100ea15fc02e811d024a12947b380010f5e0342092c4a51a89047600b84c280bb01d400b801d00ea129408e805d0afa15d40988f84823b017403a857f0afa005c76584a51ee5017603a8017029601d400b812500ba00742bf801702a615d40b18aaf0239058e2bf85751eda005c0a98f2f028620e45b04153801a0072092c07500ba115c092837516a2451c3d8841d0ea61fb40a88a59028607ec2ca867f1765054608c8074824b01d400b81250297129400e412580ea005c00e800d0aea115c3fc8e92823b005c09240758afe16040a58d8f00ea052c02e867b0b0215fc2be85750c3a15742ac84c71e0a047435d8113083a0a641568ab91dca036406d8543011a07ec3258645023e026a0a5c0750afa16040a58ef908ae395441b87d51f2220c46c6414b80ba01d40a8814b02a615f42ba8581046a39820a9c153055a044a0a9c57d0aea160478983751e32115c41b87d31f3a00c468c415180ea054402e815308ae14e20a9c1530b02058c0b2831b1a3105962c08ce700160f14545902082c715d436541538b0239520a8c57d0b0201d402e857502a23be422b88370faa3e4413a8d8c82a315742ac84c702a23c4c1ba8f1908ae10343ea87d31f223e748d78ba502a63aa20a8c15106ea3c4422b81ab1a26107400583c52041054e1da879a82a3131c0ac81ab02261aec20e82990f862ae42a187d501b207ec7c886450c964f3c08f8d93260a026c702414b8afa15d42c08ee31dd23bb41ba8eef048206aa03ac581029501762c0807500ba052e779909d0b0215fc77e85751e0e0dd416c8d9080bb01d40a581510afa160477c84570aea3bd477b815318e6058c02e87f91ca9058e2c085590445054e22b8231147e294c74e41518afa15d42c0815102a616042ba857d02a2058c0b2857d0aea16047888375130e1e9c7c893cf1b2d059622b83c516c5058e00581539a2609fc68b41518afa160478a85751e1e0dd45a887b11f3a00c468a414b8b0201d42bf8ef11e0a16042bf8f01084a15f478185751dfe052c74f800d115a31d472b822d1bfa057c1b78fd6829716042bf8f010afa3c0c2ba8eff0ab2072463a85e723ba4f1a03ac57f00ea052c0a6c0171d7212947a6414b80ea005c0a58ebf094a3d7a0a5c0750aea005c0a58ebd094a3d6a0a5c017003a01d42be84a51ec2050c25285810aea15f42bf80750296005c17781af149a0dbc710815f1931052e00b80979d7612947aa4075802e01d404b8ed1094a3df204bc075002e15fc04b8ec9094a3dc209cc84f0141025e00b857f0afa15d42c0855d003a025c1ba8017094a050c7c3894515a6115c7a08e3d259a1a0c11784ab1969025e00b8ed7094a3e0a03ac0750fae046203ac57500ea15fc2be8017012e3d9c00b809706ea04e43dc87ad003a00347fc4139802e1ff476a87df1efd01d603a8575002e06147674075802e15fc2ba8075024b3b1c2528f6c80eb005c2ba857d00ea3b642528f8480eb15d400b8075084a0492046c1e31bfa04e409f8dfb011a37f40098dff033a334c1e28dd5098e4acc7ef8e02827f37f47038de71bf6078c00a80131bfe310439d8e03005a1094102870511f2380209ec21d0c4904e609c8b2d1c0237e400a8c410ad6031c09a8e070c062da4702802d19a6379c8b486410fea04ec3bc91e882732cb470188d50a2615bc6fc80a91bce04ce01686070831049e3ff8592824b1f648ed4123883a047678081ab1e0904360a1810c8237336415a8e268233005c00e4117802e0044761410da45e491c7cb40ff801a050c0b1875b0dfe211c08840fba5d632c2079c0010f7617ec295852706de04ec1ac92f101c503be2fd857511a2212424340e9800a4fac3a7922e81c318c41d940d5833a15c432081252392077c113831903a6141415787e081a70f1491183d31b4d030600086f10f761ffc7c6810c817f04142ff8338816f4d9434d85ee80930be402440ab8552094c81840958ada067404a8125042e024c15381bb0fc1029e2b68a68812b084494c40938ada04140d1938e80f30a440694061853219a200bc061002e15b413b40178ada005c008809300f23c92049c09300c2004c00b8f2f012602ac00b819d26e6349c028c3c500a23cf2049c56d00f302ac03090d5253a01e4320813b2612083c3f08299017e067400b844c80f343540618127015e03bc425938302e60a340c682ed0bbd018e1618fad08fa285490940618ada029c030801700223c9400b801100c201e494e80c321aa06749be820f0fc20a6417685df00c501e603c856d01e501e62b68061002e00447928011002e06743208125027607ec1b1809280c3005c008812700c20874055816b01fe02542ad81f703ea0a9c060807904d9025605380618ada02ac03080170186067409281fb03761f8414c8f3700c2005c334800b1a8901c60ce91af0c8203840924061802201c406a821d00c205ac07f80950ab607dc1538132812b087407f84a721aa048c0f98fc3270607dc05b80290aba03a2030c21d01e615642ad856703ee07d415093830512428c03080950ce103ce10e90d5013e07cc03040d58ada01c400a8017024e435404f80d500c208ac0ce864101c349140ef85fb239103560388015002e049c0ce91af0c8214ec92280d503be186c8e485ab01bd02fe11c891e80e3) (ReplayFast.packedGroup 6 0xcfa024c02f0066031400a804900f33bf478381311de501260178033018a017400a80790ed6005402440799e063be403c8d96818b0adc019856b1716303c06280e51e163a9c09c80e780f6365a072c01d152e15ac5c58033181e00bc09c80e51dce3c241028f932282063c11780ed01e103962b58c0f006604e45c582b3018b00bc019856b181e0adc00a8e9f1e063bf4263810081470f4c09880371a2501de7748ee5123a362a024c6cf0c1e017480480bb03162244073402f855a40c430b81f7050a00cc062863702f60edc90b8bbd00ee04141078049031a1aa40ec85c90b9a170c0178a43275a0fc42f7407d8066013c63c807d0066317c60b8009056e185c15680a300ba31dc0898895201e131c63d8c73081e4aca051c6170066317c00980a3032631ca03ec03318be31c4019804f18f201f439d80a318e6250c30f806080fb00cc0278c7918f621ec03e80f518e6028c4e88020814704c463a407d985a31e42b58c0f18fa00b409c8c7525d219a47cb80871f26011c8a0844705322494620818f045e462c0c693550145013e019804f0aea052c62f85610e0a44448078c7d18ee31c40168c7508ae30b49748009182d01e600680ea809f1c147e48ae50e0a15d42b0900f222217ec03183a50052013c03c402980520d3203cc90300fa05dc03c404f888a13dc02740e38c3203fa044c15b034644ea036c61502c2105a031c88911922b740b98177096612ea015c017029600aa027c6bd0b9d011e22b92ce805700ac023804e80bf0ecc91e886c80ab039436d9378808f005c00e8055040a00340fd805f06360f1442a80010df61bd44709189083a1f343ac87650e260dbc1b880470212038c82c91fd034a018c61e8a811ac9018e00680010f9a03ac1e992e90776111c25e84151efe01b47bc4047a236011c09d80f9111230146e583d325d2136c1dd405f80aa08140068131199e352c6a780eb0aea49ac6a24055802e0074098800d1f2e4fac02b80010de2450409d812919621eec3d7871926420dbc6e5802f07a6253a027c02b0112005c766800d009e3e5c02b81431ed9013e69e80171d9a00343788f8d040a3dc402f852f021247f47b9402b811200ac0088f4c8057015400b80111d863d842be8063009e04947ad802b00ea0c2496b402b802200ac7af811701e500ae00b80111d86081457380a9015e045c7cb91411f2604ec117802b1495045e00880170611018e00b80111d8614d49358f5b1ebe25fc573807500c602a202ac055022e0024060c0111a65015600b801d0df61e0c7da829904761bc47c6812f034a48bc09d8141015206340488055270a01d2044c0170042004408c802d03c6005406e80130c9e013c02e83530a5e022464c8ae71ebd022629789d11b9e022402b81fb001a1bd438986f10e1612947b88015196a353c02d80a180462152036c00d094a005c0108f6701e60a8c02b404f809e005c01081e3002a028406e87f30286129437d80010de21bdc7cb922f0eb21ff43ee87af0e161d0c0fd820103ca00940368c5c8143078c00a80dd005a050c25280a9245e08bc050905900e9028624280df06de1e4405280a0812300446d9404f894a005c02e80910182049402780110611013e0a184a5002236cc0a6804f1f2e038c1c18074824b00447aa40c1894a051400684a513a204c40924091894a017406e80c1094a02440a2cdc50bea3d9a048c9d1012204965708f72818302a40088f610182053206ec4a5001a0014054c011193101d60088e2080bb0174008806180c200742c085750afa0174054807501ba04e42bf812507a64ba416c879d08ae0dbc788922718fa18bc56241258b0215f40928d968273002454b8948824b017403a8061015203742c084570afe15f42ba8cbf1b2600240a78167185a049454b8d94824b35546c982b7106e1f5440d80c7015e057c87f839f045e04e206ec05d00ea018405485810afe343c06e8e9f0afa3c0c2ac83c30203343c00488811bfa040420e835107962afa080c0090bed03762c0857f1b1e15d42bf85811dfe3a7c63a815700121564064836f069e0f0c3a540a98afe1604782857d0b023c6403a80610b023aa422b8d190012025e9748d9880c3025c030857f0b0215640e48f04812f16042be80610ab2025c0e48f18812f16040308559012e0724730409780ea115c41b87d51f2209d403085810ab207246cc406180c201d402e857d0aea16042ac80971e2231e40a48d12812f160402e806100ea025c2be85750ab202a463e81550f0a189486a810081530dec06e80030152252206ec2b305b2365a030c0970b0215fc02e8c751a1e000c31281fb044a088410780610fc1025e02e857f0b02157404b81451dc9025e2c080750afa025c7768e5301ba362a08ec3d31fd1025e02e855d0289025604a8eee80eb025c2c080750ab20474688800318ee0724786411d8b0201d404b80850012344204bc58100ea017404b80850aea3c1c2be8f0b0afe3bf42ac80a91e121bec3fe8f0d0c82072409d91e518ed02a62db80a8812f160403a857f1dfa15d47838d911a22025c02e857d0c5e0b64974836f158a1e72055c0ab018a27c204bcc77124a042a03ac01100bb01d400b805d012e017403a80170afa047476084a51ec1047602e80750afe053403a811900ba01d4252937d1fd203461e98db280bb)))) (q (q (ReplayFast.packedGroup 6 0x64402f83f7116a2222017c009001e15b4038402380460074006856d013e067486a820f0fc20aac01780bf0bfe4e9405b402381560054004800f001a091c0118ee31a16362c04080351dd23b942b086630aea2d3c7758a6b1dcd008e00a8009001e0034123803b008601046878d8f0dda215402d80810e121c440118eff03f6015a021c0150012003c0068247057500ee00a8009001e00341238d0d1b1a010477883d305b24ba44d5887306de111c77a80d911923f2438288bb013900d600483871a1500663fe8510802b01b42b68032801b00542b5800d0066027c89b8323005e06dc3f0400d80320f2c1e48015006a00442b5805d0abe303c021800d00c60ef4004800f0dea1f2403c8e571a1e363c263892f22420eec20e818f079e27bc86780650bf600ea03cc2b301ce397a021c00d002200641e583c9002a00d403183bd0ad6002403d80791dfa2eac60786ed0dea364478587110f92016c1e992e905b221cc02183bb08960de405e407b802200641e583c9002a00d42b5806d1a210036008801907960f2400a80350ad60024007800300f6033c0068d1080f715ac0318011001200140018089001e005403e84c700f50226687800d19fd01f615b800d065901ee008801500320ef42b58079181e32fc68b84571f4101b60068032806b172c235806c802b004403c8015033a15ac004800f006a435402f80a6802b002400c80791a320ef46cc805b00061bb48908711031e010c00a80cb1f5e01fc786936d0e95005600a81fb00f215ac00e807b1e26141c070805e80f726ec004401580f2018c782856b00120b3416883b30ba200742f980051e26055c00a4079806615ac00640198ad60d4400c80791079006603c8011083a002400c80331d5200140f7892f1e1901e6311805d0ad601f444a90db096201e403d407d90da061c2ed407ba1b600240078063075d01e61fe83f110bd018e2b5810e801b06f4031831f001a4a22031d137037a0414125806280cb178c2e840638b0206f40ad813680a702cc23788c080a31294004805b0056369a027c00907020ddc7b640418e7603dc016403786f63d6a014c05d201d0056004837b0002049a006c56d0111002e142935880130024006807900563234613800b0032005430c860d195632d426382b501510056004800d00f200ac646800b003a037408680fa8013013c0058019003a00340158037002a349c6d38f2f00120f4c03d8f370082004479280d31e7a14d405a806306de00a412c87728083349c5da926b1e4a15d4028401980ca017400c4037809e002c00e800d00fa014c1a9803700ba35146e28ac707a604941e28927016a3de42b085fb266e01047bf80ef02761a1c71980af2676230496485250bd100de027805300160074006861925d600dc6a580e3018100de029800b003a013c04583d30c324bac0068009021a00dc0088f5a811718640068ccf061e0024086405380fa00340298dc5002636f2029c00b003a003403e808b0012013c0298f670c324bac0868f6c80a7004c008857f1eaa2b1c7be8013078a2ffc2bf80010de221548c487cd0e321cac214836f041647a41b58e33079e111c06d91390776014c0478233098a0332045cd3d0026351203ec04f00160074006840300ba2b1c045807d0122353c0088d3306122742048c40300ba131c00486fb20ea00043fe84470f9a02441e282b5077646b47b84091812200447af4091898e002483a8447125e00447a6872106d63d6c1b781430b2a18847cb408b898e333c6e782b5012101f6027800b098e007400683d31fd201ec03493371aa101ee26383d31fce111c1e380090df6000416c892f0eca1f341b7841d0776433c1e280ad1c41013e005801d009e003468c800900f601f402e8f0d26da2b1c78b82b51df615ac99b88db1e321024782407d801a013c68c8d990026186478292eb07a63c4c0c985631df501ee005801d001a013c68c80091b3200547778f0505b24ba41b7844700f601f4786407b801a013c7308d9901d601ec77d407d8fca162c77d8f170262081402b8f128017005c2b680790116067400b80790a7607ec2b6929f009e003414c82c501260a9c00a80951b323c141e981e90cd21df43c1800b1f221f2c31f93cf10620ef41b7844707761f949b64079809e003463f404f801a109c019400b9a32002c77d400d809e01e4006404f809e003403e8099033a15b43f081210366083c0c086bf076502662b6808b8fc206ec061407d801a0a941558093001a013c152802f032e0ab41558299002e31c42b6853b017217fc60781fb18f203549b28c7d03d231ec358877b0fde189a03cc56d013d013e006804f00ef0574320404f801a012689b802f03721f82017c2a5123500360a58033009e01f40178015056e0314024808b072a00346fd8ef11dc636341e984bf1df215f423b80bb088e06948068830801b022c30a82b7002a0e5400e800d00ee0dfc05280791aaa028c09f4079801a01e437b80991b1e1cb420e80db138e105a04cc07910aa343a03cc0a30262364a024c0c5005e0054019801d00f200bc00a82b7018a00740248033098e03940068099023a3bc2072c2b7006600bc00a80c5003a012407283031de1039615b8033005e0054062801d00ba131c024864f00ee05643b5837f015e1e7434e8e03080e046a05ac327016a) (q (ReplayFast.packedGroup 5 0x4400a802b001204640a084a5000a0d1491793eb045e07ec00b8f61278a3c9200bc00902320014376871127d607ec378870b0056129400b8d2700a2028200bc119001200542c6818f0282450c3b2812b034a06349f582b9000a1bc438580010ffe1ebc3ac802503f648bc11787dd068a12940749301278a0a9c7c3805503d90056015800902320504252800b001e005470a8ce31aca00fc013818f1c7215842ba8f9b05ad005608c84a5001601d2006c2bb0011002e0118017003a008c00480590046005c2528009028200ac007800d091600d4005801500360f74292851d0df61d945ea812c80370f3c0068009001e15242fe83ef0ba617542ad856900d21b149d4933d1e4a040c79740158012003c00680350016006c0118017002a05f425281410056122c04180130afe037c42983d907b6111c03786fb0eb21d943fe912d022204b409582b9045e09cc17081a5031a415495581bf01fa026c2f5811f0be628043cb86fd0f3244543bb878f0ee21e2441681ad04860654106805b2416220c7bc849f2129006e1d58361114a0f6c02992ca801700d401184a5001a0024007800b075615fc3a3907108de12041d883fd042617b2005c009001e008c00b8015006a05f40a084a5001a122c005855900d20da400d85bd0bda069409587650f5a00c40a68db302163d6a018c04f0061006e2ac836900120504252800d00360ed44e9804f01a2053200dc141094a27844ea840f006e0532005c009001e008c00b8015006a05f40a0800d0076175c2e9849300e6012c0058503003627844da887f121e27b44ea803d07ce0afc27586e10946203a00dc5030012050425283b5077221f44e989e9136624344f383e30dc2128c01c851b09ce333c6a58d3308222692005c03b0ba617f4004800f00e6008c00b8015006a05f40a084a50016045426980b300360ed41dc89e6801700ec2e985ff0bae124c01180090d8613e400581a5041e2acc05892fa8077008c006800900760f3429e84ff09ee13f42e885ff001606947d98ab28017008c0048141094a00ac007800d002e122c0c6905500fe47a40fd800b058a04440828755054e3e443858f8d1b4e3c940268f2e807715042fe85d1007606342f685ef0afa16b201dc009001e008c00b8141001a122c0b840358046005c00a800d0012003c2b085fb10da06449d283f7181a222446481b3052a05e2011c015001a00240118d19005e3bec754803b031e00d46cc856901023c4c2fd886d03224e942a083f7066e086201dc00d1df60f14004854b1e263664004805b008900d600a8023005e3aa40068efb1a3200240078d9901023c4c2b0886d0766) (ReplayFast.packedGroup 4 0x8c7848f070df613941c087590031008e0048015020d006e00b873b002600446078029005a3b9c00a8eea802f004c006801100363c14786857f0046007400b8efb002a3c5c2b48133158e3bba00bc011001a006c7828023003a005c00480131e1a366400087dd0afe15ac68c8135018e2da45968f1302ae03241b790cf0fc60d92011c01b005d004e00680110026008c00d8f048047004c00680110012185400f92eb1dfe008c74f8005137645d400086ed03f61d643fe87af0e121d448978ee5057224540128f01152e3bc2011c0130022003400f861525d63bfc004856d1a1e23945c58ef0802b002400389d0801b002400a80070019007e01980770091005600a801b865200ca00ac0110016005400d801f25ae381a00fc01b002a0044005801f25ae37ea00fc56b0022002c60792d7008e381200dc0150022002c004800f000a000c00b8cd300d2343467c845921aa04f40638625181e342c06b89671a2e08f420940158022002400a8003002e34440348b8b1a19005e004801106ad0056008800b002a381c77d8f0d0ad64c2478c8463012d0056008800b002a37fc3118dfa802b002400880151de618549758ef500020dec91387bb079e019c0ba8ef8802b0044004856b0c46018460780290ed63c2c7738f09003e021c0b780848023))) (q (ReplayFast.packedGroup 3 0x3e004800f000e004c02e801700223b8c156921105c642f400e842b089d006e0048015000e004c02e801700221bec3ac801b080240ac3018705003a2a2448a8ef4803700540058009001e00b400e801b20960efc312401b800e00446c68ef900d6395200cc19d0ada2cb40a34015800e005c009800d0022002c0048efd1de215ac6078d0f0f3a000c3fc8e56800f004c00680110012001c00c8efd002a048c3f94019866a005c009801100121cec00c801d0ada067401481470036342c4728ee88037004c008800900363c1c4728d108037002c008800d011a00540ac8e5c8033005c39d8009000e004c008801b0ac2) (q (ReplayFast.packedGroup 2 0x540038017002600440008ef30ad6180c0148f0b1dce021c0b780208007005400b873b000e004c02e801100120014001801d1a1a4f6c00c89488003001c008800f125e395400a800f125e005c008860300021f749008e5e801f005400b80130022107400d800f0ad6180c0148eed0002116c3ee88371ca5) (ReplayFast.packedGroup 0 0x5c00f8001000e004c02e8017001a0044005808d1bf616bc6fc40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39502 : (runProg 6 (evenMask 217) (s39502,get4 s39502 0) p39502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h37 h50 h51 h53 h57 h69 h74 h85 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u37 Z2687 37) 49) 53)
  have u55 := (R u53 (R u49 (R u37 Z2693 37) 49) 53)
  have u61 := (R u53 (R u49 (R u37 Z2698 37) 49) 53)
  have good : Claims4 f s39502 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3823,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1312,Z5416,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R Z6652 u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2872 119),Z7326,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4794,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1431 32),Z5679,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,Z6829,Z2233,Z2233⟩,⟨Z3054,(R Z7458 u77 77),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5068,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1624,(R Z6058 u70 70),Z1624,Z1624⟩,⟨(R u112 Z2390 112),(R Z6952 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,Z7602,Z3333,Z3333⟩⟩,⟨⟨Z1040,Z5255,Z1040,Z1040⟩,⟨Z1834,Z6359,Z1834,Z1834⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7088 u71 71),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3559,Z7840,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3856,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u74 Z1347 74),Z5466,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2141,(R Z6725 u70 70),Z2141,Z2141⟩,⟨Z2962,(R Z7361 u61 61),Z2962,Z2962⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4895,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u85 Z1497 85),Z5727,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2255 48),Z6854,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z7494,Z3141,Z3141⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5116,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),(R (R Z6100 u61 61) u70 70),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R Z6986 u70 70),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3393,Z7694,Z3393,Z3393⟩⟩,⟨⟨(R u118 Z1134 118),Z5280,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1860,Z6408,Z1860,Z1860⟩,⟨Z2668,(R Z7122 u71 71),Z2668,Z2668⟩,Z3619⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨(R u74 Z2180 74),Z6766,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2992,(R Z7398 u77 77),Z2992,Z2992⟩⟩,⟨⟨Z634,Z4947,Z634,Z634⟩,⟨(R u32 Z1534 32),Z5943,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R Z6890 u70 70) u71 71),Z2302,Z2302⟩,⟨(R u118 Z3201 118),Z7529,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z992,Z5146,Z992,Z992⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6234 u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7019 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3445,(R Z7731 u61 61),Z3445,Z3445⟩⟩,⟨⟨(R u32 Z1206 32),Z5347,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u37 Z1928 37),Z6497,(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨(R u118 Z2774 118),(R Z7155 u71 71),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3658⟩⟩,⟨⟨⟨Z365,Z4757,Z365,Z365⟩,⟨Z1405,Z5624,Z1405,Z1405⟩,⟨Z2208,Z6795,Z2208,Z2208⟩,⟨Z3029,(R (R Z7422 u61 61) u77 77),Z3029,Z3029⟩⟩,⟨⟨Z738,Z5006,Z738,Z738⟩,⟨(R u32 Z1577 32),Z6008,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R Z6930 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7566 u61 61),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1019,Z5202,Z1019,Z1019⟩,⟨Z1797,(R Z6306 u77 77),Z1797,Z1797⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7065 u71 71),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3501,(R Z7768 u61 61),Z3501,Z3501⟩⟩,⟨⟨(R u96 Z1247 96),Z5382,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6561,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2823 119),(R Z7304 u77 77),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1325,Z5442,Z1325,Z1325⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6701,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),Z7343,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z522,Z4838,Z522,Z522⟩,⟨(R u96 Z1445 96),Z5695,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,Z6836,Z2237,Z2237⟩,⟨Z3077,(R Z7471 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z894,Z5072,Z894,Z894⟩,⟨(R u32 Z1632 32),(R Z6066 u70 70),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),(R (R Z6958 u61 61) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3351,Z7615,Z3351,Z3351⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5261,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z1846,Z6373,Z1846,Z1846⟩,⟨Z2628,(R (R Z7094 u61 61) u71 71),Z2628,Z2628⟩,Z3564⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨(R u74 Z1352 74),Z5474,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2153,(R Z6732 u71 71),Z2153,Z2153⟩,⟨(R (R Z2970 u50 50) u57 57),Z7368,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z588 u10 10),Z4910,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1505,Z5742,Z1505,Z1505⟩,⟨(R u112 Z2269 112),Z6867,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3153 u117 117),(R Z7500 u61 61),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z941,Z5132,Z941,Z941⟩,⟨(R u96 Z1653 96),(R Z6114 u71 71),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2453,(R Z6992 u70 70),Z2453,Z2453⟩,⟨Z3399,Z7699,Z3399,Z3399⟩⟩,⟨⟨Z1165,Z5298,Z1165,Z1165⟩,⟨Z1866,Z6422,Z1866,Z1866⟩,⟨Z2672,(R Z7128 u71 71),Z2672,Z2672⟩,Z3635⟩⟩,⟨⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1390,Z5589,Z1390,Z1390⟩,⟨Z2191,Z6777,Z2191,Z2191⟩,⟨Z2996,(R Z7404 u77 77),Z2996,Z2996⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4960,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),(R Z5958 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2318 u61 61),(R (R Z6895 u70 70) u71 71),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R Z3233 u55 55) u61 61),Z7536,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z997,Z5160,Z997,Z997⟩,⟨(R Z1759 u97 97),Z6252,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2478 112),(R Z7025 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,Z7738,Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1215 32),Z5353,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1962 118),Z6506,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2778 118),(R Z7161 u71 71),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3665⟩⟩,⟨⟨⟨Z379,Z4769,Z379,Z379⟩,⟨Z1409,Z5642,Z1409,Z1409⟩,⟨Z2218,Z6800,Z2218,Z2218⟩,⟨Z3034,(R Z7438 u77 77),Z3034,Z3034⟩⟩,⟨⟨Z748,Z5015,Z748,Z748⟩,⟨(R u32 Z1581 32),(R Z6028 u61 61),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z6935 u70 70) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7582,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1025,Z5213,Z1025,Z1025⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6322 u77 77),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7069 u71 71) u77 77),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3509,Z7784,Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5387,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6575,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7309,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨Z152,Z3843,Z152,Z152⟩,⟨Z1335,Z5447,Z1335,Z1335⟩,⟨Z2121,(R (R Z6713 u70 70) u71 71),Z2121,Z2121⟩,⟨(R u113 Z2933 113),Z7350,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4846,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5701,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,Z6841,Z2241,Z2241⟩,⟨Z3100,(R Z7477 u77 77),Z3100,Z3100⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5083,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1640 32),(R Z6077 u70 70),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),(R Z6964 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3372,Z7621,Z3372,Z3372⟩⟩,⟨⟨Z1107,Z5265,Z1107,Z1107⟩,⟨Z1851,Z6380,Z1851,Z1851⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7100 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3868,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1362,Z5480,Z1362,Z1362⟩,⟨Z2164,(R Z6738 u71 71),Z2164,Z2164⟩,⟨Z2979,Z7381,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z594 74),Z4926,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1520 32),Z5746,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6873 u61 61),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3158,Z7516,Z3158,Z3158⟩⟩,⟨⟨Z967,Z5136,Z967,Z967⟩,⟨(R u96 Z1657 96),(R Z6128 u71 71),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z6999 u70 70),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,Z7712,Z3430,Z3430⟩⟩,⟨⟨(R u85 Z1175 85),Z5306,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1870,Z6427,Z1870,Z1870⟩,⟨Z2676,(R Z7135 u71 71),Z2676,Z2676⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4735,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1397,Z5602,Z1397,Z1397⟩,⟨Z2200,(R Z6782 u77 77),Z2200,Z2200⟩,⟨Z3009,(R (R Z7410 u61 61) u77 77),Z3009,Z3009⟩⟩,⟨⟨(R Z694 u10 10),Z4982,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1558 96),Z5978,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),(R Z6918 u70 70),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3250,Z7549,Z3250,Z3250⟩⟩,⟨⟨Z1002,Z5178,Z1002,Z1002⟩,⟨(R (R Z1763 u66 66) u97 97),Z6270,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z7036 u61 61) u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3465,Z7751,Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1229 96),Z5368,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u37 Z1988 37),Z6525,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7172 u61 61) u71 71),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4775,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1413,Z5656,Z1413,Z1413⟩,⟨Z2225,Z6807,Z2225,Z2225⟩,⟨Z3045,(R Z7444 u77 77),Z3045,Z3045⟩⟩,⟨⟨(R Z773 u77 77),Z5058,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1601 96),(R Z6045 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R (R Z6940 u70 70) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7588,Z3319,Z3319⟩⟩,⟨⟨Z1030,Z5226,Z1030,Z1030⟩,⟨Z1819,(R Z6342 u77 77),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R Z7076 u71 71) u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3531,(R Z7795 u61 61),Z3531,Z3531⟩⟩,⟨⟨Z1293,Z5398,Z1293,Z1293⟩,⟨(R u112 Z2061 112),(R Z6599 u61 61),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7314,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨Z158,Z3850,Z158,Z158⟩,⟨(R u74 Z1339 74),Z5454,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6720 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2939 113),Z7355,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z557,Z4863,Z557,Z557⟩,⟨Z1466,Z5718,Z1466,Z1466⟩,⟨(R u48 Z2248 48),(R Z6847 u61 61),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3132,(R (R Z7488 u61 61) u77 77),Z3132,Z3132⟩⟩,⟨⟨Z924,Z5097,Z924,Z924⟩,⟨(R u96 Z1645 96),(R Z6090 u70 70),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),(R (R Z6970 u61 61) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,(R Z7632 u61 61),Z3384,Z3384⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5271,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1856,(R Z6398 u61 61),Z1856,Z1856⟩,⟨Z2662,(R (R Z7106 u61 61) u71 71),Z2662,Z2662⟩,Z3615⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,⟨Z1374,Z5494,Z1374,Z1374⟩,⟨Z2170,(R Z6745 u71 71),Z2170,Z2170⟩,⟨Z2988,(R Z7387 u61 61),Z2988,Z2988⟩⟩,⟨⟨Z616,Z4940,Z616,Z616⟩,⟨(R u32 Z1530 32),Z5799,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R (R Z6885 u70 70) u71 71),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),Z7522,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5141,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1727,(R Z6142 u71 71),Z1727,Z1727⟩,⟨(R u48 Z2469 48),(R Z7006 u70 70),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3436,Z7720,Z3436,Z3436⟩⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),Z5324,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u53 (R u37 Z1885 37) 53),Z6442,(R u53 (R u37 Z1885 37) 53),(R u53 (R u37 Z1885 37) 53)⟩,⟨Z2680,(R Z7142 u71 71),Z2680,Z2680⟩,Z3649⟩⟩,⟨⟨⟨Z353,Z4746,Z353,Z353⟩,⟨Z1401,Z5613,Z1401,Z1401⟩,⟨Z2204,(R Z6790 u77 77),Z2204,Z2204⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7416 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z724,Z4995,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5994,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R Z6923 u70 70),Z2348,Z2348⟩,⟨(R u119 Z3255 119),Z7555,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z1015,Z5186,Z1015,Z1015⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6288,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),(R Z7058 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7757,Z3495,Z3495⟩⟩,⟨⟨(R u96 Z1241 96),Z5376,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2009 119),Z6534,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2819 119),(R Z7297 u77 77),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3703⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4783,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5666,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z6812,Z2229,Z2229⟩,⟨Z3049,(R Z7451 u77 77),Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5063,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6050 u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2386 112),(R Z6946 u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,Z7595,Z3325,Z3325⟩⟩,⟨⟨Z1036,Z5249,Z1036,Z1036⟩,⟨Z1825,Z6350,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z7082 u71 71),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,(R Z7822 u61 61),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5407,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z6646,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2866 u54 54),Z7321,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1314,Z5433,Z1314,Z1314⟩,⟨Z2083,(R Z6669 u61 61),Z2083,Z2083⟩,⟨(R u118 Z2878 118),Z7329,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z512,Z4796,Z512,Z512⟩,⟨(R u32 Z1432 32),Z5684,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2234,Z6830,Z2234,Z2234⟩,⟨Z3055,(R Z7459 u77 77),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5069,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),(R Z6059 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2401,(R Z6953 u70 70),Z2401,Z2401⟩,⟨Z3335,Z7603,Z3335,Z3335⟩⟩,⟨⟨Z1041,Z5258,Z1041,Z1041⟩,⟨Z1843,Z6362,Z1843,Z1843⟩,⟨(R u113 Z2615 113),(R Z7089 u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3560,(R Z7841 u61 61),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3857,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u74 Z1349 74),Z5467,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2142,(R Z6728 u70 70),Z2142,Z2142⟩,⟨Z2965,Z7363,Z2965,Z2965⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4904,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1499,Z5733,Z1499,Z1499⟩,⟨(R u48 Z2259 48),(R Z6855 u61 61),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3144,Z7495,Z3144,Z3144⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5122,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),(R Z6106 u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),(R Z6989 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3394,Z7695,Z3394,Z3394⟩⟩,⟨⟨(R u118 Z1139 118),Z5282,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1863,Z6410,Z1863,Z1863⟩,⟨Z2669,(R Z7125 u71 71),Z2669,Z2669⟩,Z3620⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3881,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1383,Z5561,Z1383,Z1383⟩,⟨(R u74 Z2182 74),Z6768,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2993,(R Z7400 u77 77),Z2993,Z2993⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4951,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),(R Z5951 u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u37 Z2306 37),(R (R Z6891 u70 70) u71 71),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R u118 Z3204 118),(R Z7530 u61 61),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z993,Z5147,Z993,Z993⟩,⟨Z1749,Z6238,Z1749,Z1749⟩,⟨(R u112 Z2475 112),(R Z7020 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3446,(R Z7732 u61 61),Z3446,Z3446⟩⟩,⟨⟨(R u32 Z1209 32),Z5349,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u37 Z1929 37),Z6498,(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u118 Z2775 118),(R Z7156 u71 71),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3660⟩⟩,⟨⟨⟨Z372,Z4760,Z372,Z372⟩,⟨Z1406,Z5627,Z1406,Z1406⟩,⟨Z2209,Z6796,Z2209,Z2209⟩,⟨Z3030,(R Z7434 u77 77),Z3030,Z3030⟩⟩,⟨⟨Z739,Z5007,Z739,Z739⟩,⟨(R u32 Z1578 32),Z6018,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z6931 u61 61) u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7578,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1021,Z5203,Z1021,Z1021⟩,⟨Z1799,(R Z6308 u77 77),Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z7066 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z7776,Z3503,Z3503⟩⟩,⟨⟨Z1254,Z5383,Z1254,Z1254⟩,⟨(R u48 Z2039 48),(R Z6566 u61 61),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2830 119),(R Z7305 u77 77),(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1328 u10 10),Z5443,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6703,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z7344,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4840,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5697,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,Z6837,Z2238,Z2238⟩,⟨Z3078,(R Z7472 u77 77),Z3078,Z3078⟩⟩,⟨⟨Z897,Z5077,Z897,Z897⟩,⟨(R u32 Z1633 32),(R Z6067 u70 70),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z6960 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3352,Z7616,Z3352,Z3352⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5262,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨Z1847,Z6374,Z1847,Z1847⟩,⟨Z2646,(R Z7096 u71 71),Z2646,Z2646⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3863,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u74 Z1353 74),Z5475,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2158 u10 10),(R Z6734 u71 71),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7369 u61 61),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z590,Z4915,Z590,Z590⟩,⟨(R u85 Z1507 85),Z5743,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2273 112),(R Z6868 u61 61),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3155 u117 117),Z7512,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5133,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1654 96),(R Z6115 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),(R Z6994 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3424,Z7702,Z3424,Z3424⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5303,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1867,Z6423,Z1867,Z1867⟩,⟨Z2673,(R Z7130 u71 71),Z2673,Z2673⟩,Z3637⟩⟩,⟨⟨⟨Z309,Z3886,Z309,Z309⟩,⟨Z1394,Z5590,Z1394,Z1394⟩,⟨Z2197,(R Z6778 u61 61),Z2197,Z2197⟩,⟨Z2997,(R Z7405 u77 77),Z2997,Z2997⟩⟩,⟨⟨Z671,Z4979,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5966,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R (R Z6898 u70 70) u71 71),Z2327,Z2327⟩,⟨(R (R Z3235 u55 55) u61 61),Z7537,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z998,Z5162,Z998,Z998⟩,⟨(R (R Z1760 u66 66) u97 97),Z6254,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z7026 u61 61) u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3455,Z7739,Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1216 32),Z5357,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1967 118),Z6507,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2779 118),(R (R Z7162 u61 61) u71 71),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3668⟩⟩,⟨⟨⟨Z398,Z4772,Z398,Z398⟩,⟨Z1410,Z5646,Z1410,Z1410⟩,⟨Z2219,Z6803,Z2219,Z2219⟩,⟨Z3035,(R Z7441 u77 77),Z3035,Z3035⟩⟩,⟨⟨Z749,Z5016,Z749,Z749⟩,⟨(R u32 Z1582 32),(R (R Z6030 u70 70) u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R (R Z6936 u70 70) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7585,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1027,Z5217,Z1027,Z1027⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6324 u77 77),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7071 u71 71) u77 77),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3510,Z7785,Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5389,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6578,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7310,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨Z154,Z3847,Z154,Z154⟩,⟨(R u74 Z1336 74),Z5449,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2130 u97 97),(R Z6715 u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2934 113),Z7351,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4854,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5711,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z6842,Z2242,Z2242⟩,⟨Z3101,(R (R Z7478 u61 61) u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5085,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),(R Z6078 u70 70),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),(R Z6965 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,(R Z7622 u61 61),Z3375,Z3375⟩⟩,⟨⟨Z1112,Z5266,Z1112,Z1112⟩,⟨Z1852,Z6390,Z1852,Z1852⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7101 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3596⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3873,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨(R u74 Z2166 74),(R Z6739 u71 71),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2984,(R Z7382 u61 61),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z595 74),Z4927,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1521 32),Z5758,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6881,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3179 u54 54) u61 61),Z7519,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z971,Z5138,Z971,Z971⟩,⟨(R u96 Z1658 96),(R Z6130 u71 71),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2464 48),(R (R Z7000 u61 61) u70 70),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3432,Z7715,Z3432,Z3432⟩⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z5318,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u37 Z1873 37),Z6428,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2677,(R (R Z7136 u61 61) u71 71),Z2677,Z2677⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4739,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1398,Z5603,Z1398,Z1398⟩,⟨Z2201,(R Z6783 u77 77),Z2201,Z2201⟩,⟨Z3018,(R Z7412 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R Z697 u10 10),Z4984,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1559 96),Z5980,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6919 u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u119 Z3251 119),Z7550,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1003,Z5183,Z1003,Z1003⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R u112 Z2484 112),(R Z7054 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3488,Z7752,Z3488,Z3488⟩⟩,⟨⟨(R u96 Z1232 96),Z5373,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u37 Z1990 37),Z6526,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7293 u77 77),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3697⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4776,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1414 32),Z5657,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,Z6808,Z2226,Z2226⟩,⟨Z3046,(R Z7446 u77 77),Z3046,Z3046⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5059,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1602 96),(R Z6046 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2377 112),(R (R Z6943 u70 70) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7590,Z3320,Z3320⟩⟩,⟨⟨Z1031,Z5230,Z1031,Z1031⟩,⟨Z1820,(R (R Z6345 u61 61) u77 77),Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z7079 u71 71) u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3533,(R Z7796 u61 61),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5400,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z6630,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z7317,Z2840,Z2840⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨Z159,Z3852,Z159,Z159⟩,⟨Z1340,Z5455,Z1340,Z1340⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6721 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2942,Z7356,Z2942,Z2942⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4869,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1472,Z5719,Z1472,Z1472⟩,⟨(R u48 Z2249 48),Z6849,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,Z7490,Z3135,Z3135⟩⟩,⟨⟨Z927,Z5100,Z927,Z927⟩,⟨(R u96 Z1646 96),(R Z6091 u70 70),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),(R Z6982 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z7688,Z3385,Z3385⟩⟩,⟨⟨(R u85 Z1126 85),Z5272,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1857,(R Z6399 u61 61),Z1857,Z1857⟩,⟨Z2663,(R Z7118 u71 71),Z2663,Z2663⟩,Z3616⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨(R u74 Z2171 74),(R Z6746 u71 71),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2989,Z7395,Z2989,Z2989⟩⟩,⟨⟨Z621,Z4941,Z621,Z621⟩,⟨(R u32 Z1531 32),Z5815,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6886 u70 70) u71 71) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3189 118),Z7524,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z989,Z5143,Z989,Z989⟩,⟨Z1730,(R Z6162 u71 71),Z1730,Z1730⟩,⟨(R u48 Z2471 48),(R Z7007 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,Z7721,Z3437,Z3437⟩⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),Z5331,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),(R Z6446 u61 61),(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,⟨(R u118 Z2771 118),(R Z7143 u71 71),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3651⟩⟩,⟨⟨⟨Z354,Z4751,Z354,Z354⟩,⟨Z1402,Z5614,Z1402,Z1402⟩,⟨Z2205,(R Z6791 u77 77),Z2205,Z2205⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7417 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z735,Z4996,Z735,Z735⟩,⟨(R u32 Z1574 32),Z6002,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),(R Z6925 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,(R Z7556 u61 61),Z3260,Z3260⟩⟩,⟨⟨Z1016,Z5196,Z1016,Z1016⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6290 u61 61),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2508 113),(R Z7059 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,(R Z7758 u61 61),Z3496,Z3496⟩⟩,⟨⟨(R u96 Z1242 96),Z5377,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2020 119),Z6542,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2820 119),(R Z7298 u77 77),(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3704⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4788,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5667,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6815,Z2230,Z2230⟩,⟨Z3050,(R (R Z7452 u61 61) u77 77),Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5064,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),(R Z6051 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2387 112),(R Z6948 u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,(R Z7596 u61 61),Z3326,Z3326⟩⟩,⟨⟨Z1037,Z5250,Z1037,Z1037⟩,⟨Z1828,Z6352,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z7084 u71 71),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3553,Z7830,Z3553,Z3553⟩⟩,⟨⟨Z1307,Z5409,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6648,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7322,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨Z2084,(R Z6671 u61 61),Z2084,Z2084⟩,⟨(R u118 Z2879 118),Z7330,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z518,Z4816,Z518,Z518⟩,⟨(R u96 Z1440 96),Z5692,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6832,Z2235,Z2235⟩,⟨Z3060,(R (R Z7460 u61 61) u77 77),Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5070,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),(R Z6062 u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),(R Z6956 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R Z7604 u61 61),Z3337,Z3337⟩⟩,⟨⟨(R u85 Z1070 85),Z5259,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1844,Z6365,Z1844,Z1844⟩,⟨(R u113 Z2616 113),(R Z7092 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3561,(R Z7842 u61 61),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3859,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u74 Z1350 74),Z5468,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2144,(R Z6729 u70 70),Z2144,Z2144⟩,⟨(R (R Z2967 u50 50) u57 57),Z7364,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z565,Z4905,Z565,Z565⟩,⟨(R u85 Z1501 85),Z5737,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2260 48),Z6863,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3147,Z7498,Z3147,Z3147⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5127,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),(R (R Z6110 u71 71) u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R Z6990 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3395,(R Z7696 u61 61),Z3395,Z3395⟩⟩,⟨⟨Z1148,Z5287,Z1148,Z1148⟩,⟨Z1864,Z6412,Z1864,Z1864⟩,⟨Z2670,(R Z7126 u71 71),Z2670,Z2670⟩,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3883,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1388,Z5587,Z1388,Z1388⟩,⟨Z2183,Z6769,Z2183,Z2183⟩,⟨Z2994,(R Z7401 u77 77),Z2994,Z2994⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4954,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),(R Z5954 u70 70),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2310 37),(R (R Z6892 u70 70) u71 71),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3207,Z7532,Z3207,Z3207⟩⟩,⟨⟨Z995,Z5152,Z995,Z995⟩,⟨Z1750,Z6242,Z1750,Z1750⟩,⟨(R u112 Z2476 112),(R (R Z7021 u61 61) u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3447,Z7734,Z3447,Z3447⟩⟩,⟨⟨(R u32 Z1210 32),Z5351,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u37 Z1931 37),Z6499,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 Z2776 118),(R (R Z7157 u61 61) u71 71),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3661⟩⟩,⟨⟨⟨Z377,Z4763,Z377,Z377⟩,⟨Z1407,Z5637,Z1407,Z1407⟩,⟨Z2214,Z6797,Z2214,Z2214⟩,⟨Z3031,(R Z7435 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z740,Z5011,Z740,Z740⟩,⟨(R u32 Z1579 32),Z6022,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),(R (R Z6932 u70 70) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7579,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1022,Z5210,Z1022,Z1022⟩,⟨(R Z1812 u97 97),(R Z6310 u77 77),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2551 113),(R (R Z7067 u61 61) u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,Z7779,Z3505,Z3505⟩⟩,⟨⟨Z1255,Z5384,Z1255,Z1255⟩,⟨(R u48 Z2041 48),(R Z6568 u61 61),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2831 119),(R (R Z7306 u61 61) u77 77),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1330 u10 10),Z5444,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6708 u61 61),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2928 113),Z7346,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4843,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5699,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R Z6838 u61 61),Z2239,Z2239⟩,⟨Z3080,(R (R Z7473 u61 61) u77 77),Z3080,Z3080⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5079,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),(R Z6074 u70 70),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R Z6961 u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3357,(R Z7617 u61 61),Z3357,Z3357⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5263,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1848,Z6376,Z1848,Z1848⟩,⟨Z2648,(R Z7097 u71 71),Z2648,Z2648⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3864,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R Z2159 u10 10),(R Z6735 u71 71),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2973,Z7377,Z2973,Z2973⟩⟩,⟨⟨(R Z591 u10 10),Z4916,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1510 85),Z5744,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2274 112),Z6871,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3156 u117 117),Z7513,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5134,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),(R Z6118 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),(R Z6995 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3427,Z7703,Z3427,Z3427⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5304,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1868,Z6425,Z1868,Z1868⟩,⟨Z2674,(R Z7131 u71 71),Z2674,Z2674⟩,Z3639⟩⟩,⟨⟨⟨Z310,Z4733,Z310,Z310⟩,⟨Z1395,Z5597,Z1395,Z1395⟩,⟨Z2198,(R Z6779 u77 77),Z2198,Z2198⟩,⟨Z2998,(R Z7408 u77 77),Z2998,Z2998⟩⟩,⟨⟨Z679,Z4980,Z679,Z679⟩,⟨(R u96 Z1556 96),(R Z5970 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R (R Z6899 u70 70) u71 71),Z2333,Z2333⟩,⟨(R Z3236 u55 55),(R Z7538 u61 61),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z999,Z5167,Z999,Z999⟩,⟨(R (R Z1761 u66 66) u97 97),Z6258,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),(R Z7034 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3456,(R Z7740 u61 61),Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1218 32),Z5360,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6508,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u118 Z2780 118),(R Z7170 u71 71),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4773,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1411,Z5653,Z1411,Z1411⟩,⟨Z2223,Z6804,Z2223,Z2223⟩,⟨Z3038,(R Z7442 u77 77),Z3038,Z3038⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5022,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u96 Z1599 96),(R Z6038 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R (R Z6937 u70 70) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7586,Z3317,Z3317⟩⟩,⟨⟨Z1028,Z5224,Z1028,Z1028⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6326 u77 77),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7072 u71 71) u77 77),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3514,(R Z7786 u61 61),Z3514,Z3514⟩⟩,⟨⟨Z1281,Z5394,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6579,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7311,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z156,Z3848,Z156,Z156⟩,⟨Z1337,Z5451,Z1337,Z1337⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6717 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),(R Z7352 u61 61),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z544,Z4860,Z544,Z544⟩,⟨(R u96 Z1457 96),Z5712,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z6845,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,(R Z7486 u77 77),Z3103,Z3103⟩⟩,⟨⟨Z920,Z5090,Z920,Z920⟩,⟨(R u96 Z1643 96),(R Z6079 u70 70),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R Z6968 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,Z7630,Z3378,Z3378⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5267,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1853,Z6393,Z1853,Z1853⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7104 u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3613⟩⟩,⟨⟨⟨Z258,Z3874,Z258,Z258⟩,⟨Z1371,Z5489,Z1371,Z1371⟩,⟨Z2167,(R Z6741 u71 71),Z2167,Z2167⟩,⟨Z2985,Z7385,Z2985,Z2985⟩⟩,⟨⟨(R u74 Z605 74),Z4931,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1522 32),Z5796,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6882 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7520,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5139,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1712,(R Z6134 u71 71),Z1712,Z1712⟩,⟨(R u48 Z2466 48),(R Z7002 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,Z7716,Z3433,Z3433⟩⟩,⟨⟨(R u119 Z1181 119),Z5319,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u53 (R u37 Z1874 37) 53),Z6438,(R u53 (R u37 Z1874 37) 53),(R u53 (R u37 Z1874 37) 53)⟩,⟨Z2678,(R Z7138 u71 71),Z2678,Z2678⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4740,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1399,Z5607,Z1399,Z1399⟩,⟨Z2202,(R Z6786 u77 77),Z2202,Z2202⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7413 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z716 74),Z4985,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1560 96),Z5986,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6921 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u119 Z3252 119),(R Z7551 u61 61),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1004,Z5184,Z1004,Z1004⟩,⟨Z1770,Z6282,Z1770,Z1770⟩,⟨(R u112 Z2485 112),(R Z7055 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3489,(R Z7753 u61 61),Z3489,Z3489⟩⟩,⟨⟨(R u96 Z1235 96),Z5374,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u37 Z1992 37),Z6528,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7294 u77 77),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3699⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4778,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1418 32),Z5658,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,Z6809,Z2227,Z2227⟩,⟨Z3047,(R Z7447 u77 77),Z3047,Z3047⟩⟩,⟨⟨Z777,Z5061,Z777,Z777⟩,⟨(R u96 Z1603 96),(R Z6048 u70 70),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R (R Z6944 u70 70) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7591,Z3321,Z3321⟩⟩,⟨⟨Z1034,Z5242,Z1034,Z1034⟩,⟨Z1821,(R (R Z6346 u61 61) u77 77),Z1821,Z1821⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7080 u71 71) u77 77),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3534,Z7820,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5402,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z6642,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7318,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨(R u74 Z1341 74),Z5459,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2136,(R Z6722 u70 70),Z2136,Z2136⟩,⟨Z2946,Z7359,Z2946,Z2946⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4873,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1478,Z5720,Z1478,Z1478⟩,⟨(R u48 Z2253 48),Z6850,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3137,Z7491,Z3137,Z3137⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5104,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),(R Z6094 u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),(R Z6983 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,Z7690,Z3388,Z3388⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5277,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1858,(R Z6400 u61 61),Z1858,Z1858⟩,⟨Z2664,(R Z7119 u71 71),Z2664,Z2664⟩,Z3617⟩⟩,⟨⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1376,Z5502,Z1376,Z1376⟩,⟨(R u74 Z2172 74),(R (R Z6747 u61 61) u71 71),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2990,(R Z7396 u61 61),Z2990,Z2990⟩⟩,⟨⟨Z622,Z4944,Z622,Z622⟩,⟨(R u32 Z1532 32),(R Z5879 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R (R Z6887 u70 70) u71 71),Z2295,Z2295⟩,⟨(R u118 Z3192 118),Z7525,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z990,Z5144,Z990,Z990⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6163 u71 71),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R Z7008 u61 61) u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3439,(R Z7722 u61 61),Z3439,Z3439⟩⟩,⟨⟨(R u119 Z1192 119),Z5342,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1924,(R Z6448 u61 61),Z1924,Z1924⟩,⟨(R u118 Z2772 118),(R (R Z7144 u61 61) u71 71),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3654⟩⟩,⟨⟨⟨Z357,Z4752,Z357,Z357⟩,⟨Z1403,Z5616,Z1403,Z1403⟩,⟨Z2206,(R (R Z6792 u61 61) u77 77),Z2206,Z2206⟩,⟨Z3026,(R Z7420 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z736,Z4997,Z736,Z736⟩,⟨(R u32 Z1575 32),Z6004,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R Z6926 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7564,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1017,Z5197,Z1017,Z1017⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6294 u77 77),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),(R Z7061 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7766,Z3498,Z3498⟩⟩,⟨⟨(R u96 Z1244 96),Z5379,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2025 u71 71) u101 101),Z6543,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u119 Z2821 119),(R Z7300 u77 77),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3706⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4790,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1426 32),Z5671,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z6816,Z2231,Z2231⟩,⟨Z3051,(R Z7454 u77 77),Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5066,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),(R Z6052 u70 70),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2388 112),(R Z6949 u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,Z7598,Z3327,Z3327⟩⟩,⟨⟨Z1038,Z5252,Z1038,Z1038⟩,⟨Z1830,Z6357,Z1830,Z1830⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7085 u71 71),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3555,(R Z7831 u61 61),Z3555,Z3555⟩⟩,⟨⟨Z1309,Z5411,Z1309,Z1309⟩,⟨(R u112 Z2073 112),(R Z6650 u61 61),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7323,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6672 u61 61),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2921 113),(R Z7331 u61 61),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4821,Z519,Z519⟩,⟨(R u96 Z1444 96),Z5693,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6833,Z2236,Z2236⟩,⟨Z3061,(R Z7468 u77 77),Z3061,Z3061⟩⟩,⟨⟨Z883,Z5071,Z883,Z883⟩,⟨(R u32 Z1629 32),(R Z6065 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R Z6957 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7612,Z3339,Z3339⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5260,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1845,Z6366,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z7093 u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3563,(R Z7852 u61 61),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3860,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1351,Z5472,Z1351,Z1351⟩,⟨Z2150,(R (R Z6730 u61 61) u70 70),Z2150,Z2150⟩,⟨(R (R Z2968 u50 50) u57 57),Z7367,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4909,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u85 Z1503 85),Z5738,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2261 48),Z6866,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3152 u117 117),Z7499,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z936,Z5129,Z936,Z936⟩,⟨(R u96 Z1652 96),(R Z6113 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R (R Z6991 u61 61) u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3397,Z7698,Z3397,Z3397⟩⟩,⟨⟨Z1154,Z5293,Z1154,Z1154⟩,⟨Z1865,Z6414,Z1865,Z1865⟩,⟨Z2671,(R (R Z7127 u61 61) u71 71),Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3884,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1389,Z5588,Z1389,Z1389⟩,⟨Z2189,Z6770,Z2189,Z2189⟩,⟨Z2995,(R Z7402 u77 77),Z2995,Z2995⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4959,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),(R Z5955 u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2313 37),(R (R Z6894 u70 70) u71 71),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3211,Z7533,Z3211,Z3211⟩⟩,⟨⟨Z996,Z5158,Z996,Z996⟩,⟨Z1752,Z6250,Z1752,Z1752⟩,⟨(R u112 Z2477 112),(R Z7024 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,Z7735,Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1212 32),Z5352,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1950 u54 54),Z6505,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2777 118),(R Z7160 u71 71),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3663⟩⟩,⟨⟨⟨Z378,Z4768,Z378,Z378⟩,⟨Z1408,Z5638,Z1408,Z1408⟩,⟨Z2217,Z6799,Z2217,Z2217⟩,⟨Z3032,(R Z7437 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z747,Z5014,Z747,Z747⟩,⟨(R u32 Z1580 32),(R Z6026 u61 61),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z6933 u70 70) u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7581,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1023,Z5211,Z1023,Z1023⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6314 u77 77),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2552 113),(R (R Z7068 u71 71) u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R Z7781 u61 61),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5385,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6574,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2833 119),Z7307,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨(R Z1333 u10 10),Z5445,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2110,(R Z6712 u61 61),Z2110,Z2110⟩,⟨(R u113 Z2930 113),Z7347,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4844,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5700,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,Z6839,Z2240,Z2240⟩,⟨Z3099,(R Z7476 u77 77),Z3099,Z3099⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5080,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1638 32),(R Z6076 u70 70),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),(R Z6962 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3359,Z7620,Z3359,Z3359⟩⟩,⟨⟨Z1095,Z5264,Z1095,Z1095⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7098 u71 71),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3866,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1360,Z5478,Z1360,Z1360⟩,⟨(R Z2162 u10 10),(R Z6737 u71 71),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2978,Z7380,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z593 74),Z4921,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1515 u77 77),Z5745,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2275 112),Z6872,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3157 u117 117),Z7515,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5135,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),(R Z6126 u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2461 48),(R Z6998 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,(R Z7704 u61 61),Z3428,Z3428⟩⟩,⟨⟨(R Z1173 u55 55),Z5305,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1869,Z6426,Z1869,Z1869⟩,⟨Z2675,(R Z7134 u71 71),Z2675,Z2675⟩,Z3641⟩⟩,⟨⟨⟨Z320,Z4734,Z320,Z320⟩,⟨Z1396,Z5598,Z1396,Z1396⟩,⟨Z2199,(R Z6780 u77 77),Z2199,Z2199⟩,⟨Z2999,(R Z7409 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z680,Z4981,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5974,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R (R Z6900 u61 61) u70 70) u71 71),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u119 Z3248 119),Z7546,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1001,Z5173,Z1001,Z1001⟩,⟨(R (R Z1762 u66 66) u97 97),Z6266,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7035 u61 61) u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,Z7748,Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1221 32),Z5363,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z6510,Z1977,Z1977⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7171 u61 61) u71 71),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4774,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1412,Z5654,Z1412,Z1412⟩,⟨Z2224,(R Z6805 u61 61),Z2224,Z2224⟩,⟨Z3044,(R (R Z7443 u61 61) u77 77),Z3044,Z3044⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5057,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u96 Z1600 96),(R (R Z6042 u70 70) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),(R (R Z6939 u70 70) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7587 u61 61),Z3318,Z3318⟩⟩,⟨⟨Z1029,Z5225,Z1029,Z1029⟩,⟨Z1818,(R Z6338 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z7075 u71 71) u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3528,Z7794,Z3528,Z3528⟩⟩,⟨⟨Z1284,Z5397,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6594,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7313,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨Z157,Z3849,Z157,Z157⟩,⟨Z1338,Z5453,Z1338,Z1338⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6718 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2937 113),Z7353,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z548,Z4862,Z548,Z548⟩,⟨(R u96 Z1458 96),Z5716,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z6846,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,(R (R Z7487 u61 61) u77 77),Z3104,Z3104⟩⟩,⟨⟨Z922,Z5091,Z922,Z922⟩,⟨(R u96 Z1644 96),(R Z6089 u70 70),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z6969 u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3380,(R Z7631 u61 61),Z3380,Z3380⟩⟩,⟨⟨(R u85 Z1122 85),Z5269,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1854,(R Z6397 u61 61),Z1854,Z1854⟩,⟨Z2661,(R Z7105 u71 71),Z2661,Z2661⟩,Z3614⟩⟩,⟨⟨⟨Z260,Z3875,Z260,Z260⟩,⟨Z1373,Z5493,Z1373,Z1373⟩,⟨(R u74 Z2169 74),(R Z6742 u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2986,Z7386,Z2986,Z2986⟩⟩,⟨⟨(R u74 Z606 74),Z4932,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1523 32),Z5797,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6883 u61 61),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7521 u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5140,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1723,(R Z6135 u71 71),Z1723,Z1723⟩,⟨(R u48 Z2468 48),(R Z7003 u70 70),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3434,(R Z7717 u61 61),Z3434,Z3434⟩⟩,⟨⟨(R u85 Z1185 85),Z5321,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u53 (R u37 Z1879 37) 53),Z6440,(R u53 (R u37 Z1879 37) 53),(R u53 (R u37 Z1879 37) 53)⟩,⟨Z2679,(R Z7139 u71 71),Z2679,Z2679⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4745,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1400,Z5611,Z1400,Z1400⟩,⟨Z2203,(R Z6787 u77 77),Z2203,Z2203⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7414 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4990,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1561 96),Z5990,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6922 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u119 Z3254 119),Z7554,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1005,Z5185,Z1005,Z1005⟩,⟨(R (R Z1787 u3 3) u33 33),Z6286,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2487 112),(R Z7057 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3493,Z7756,Z3493,Z3493⟩⟩,⟨⟨(R u96 Z1238 96),Z5375,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),(R Z6532 u61 61),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7296 u77 77),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3701⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4779,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1419 32),Z5665,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,Z6811,Z2228,Z2228⟩,⟨Z3048,(R Z7450 u77 77),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5062,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),(R Z6049 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6945 u61 61) u70 70) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,Z7594,Z3323,Z3323⟩⟩,⟨⟨Z1035,Z5247,Z1035,Z1035⟩,⟨Z1822,(R (R Z6347 u61 61) u77 77),Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R (R Z7081 u61 61) u71 71) u77 77),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7821,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5403,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z6644,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2865 u55 55),(R Z7319 u61 61),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨Z161,Z3855,Z161,Z161⟩,⟨(R u74 Z1343 74),Z5463,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2138,(R Z6724 u70 70),Z2138,Z2138⟩,⟨Z2959,Z7360,Z2959,Z2959⟩⟩,⟨⟨(R Z561 u73 73),Z4878,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R (R Z1490 u21 21) u61 61),Z5724,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨(R u48 Z2254 48),Z6853,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3138,Z7492,Z3138,Z3138⟩⟩,⟨⟨(R Z931 u81 81),Z5110,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1648 96),(R (R Z6098 u61 61) u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),(R Z6985 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3392,Z7691,Z3392,Z3392⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5278,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1859,Z6406,Z1859,Z1859⟩,⟨Z2667,(R Z7121 u71 71),Z2667,Z2667⟩,Z3618⟩⟩,⟨⟨⟨Z265,Z3879,Z265,Z265⟩,⟨Z1380,Z5537,Z1380,Z1380⟩,⟨(R u74 Z2177 74),Z6765,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2991,(R Z7397 u61 61),Z2991,Z2991⟩⟩,⟨⟨Z628,Z4946,Z628,Z628⟩,⟨(R u32 Z1533 32),(R Z5895 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2300 37),(R (R Z6888 u70 70) u71 71),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨(R u118 Z3193 118),Z7528,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z991,Z5145,Z991,Z991⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6166 u61 61) u71 71),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z7016 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3443,Z7730,Z3443,Z3443⟩⟩,⟨⟨(R u32 Z1203 32),Z5343,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u37 Z1925 37),Z6494,(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u118 Z2773 118),(R Z7152 u71 71),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3656⟩⟩,⟨⟨⟨Z359,Z4756,Z359,Z359⟩,⟨Z1404,Z5619,Z1404,Z1404⟩,⟨Z2207,Z6793,Z2207,Z2207⟩,⟨Z3028,(R Z7421 u77 77),Z3028,Z3028⟩⟩,⟨⟨Z737,Z5001,Z737,Z737⟩,⟨(R u32 Z1576 32),Z6006,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6929 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7565 u61 61),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1018,Z5198,Z1018,Z1018⟩,⟨Z1796,(R Z6298 u77 77),Z1796,Z1796⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z7062 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3500,(R Z7767 u61 61),Z3500,Z3500⟩⟩,⟨⟨(R u96 Z1245 96),Z5381,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6546,Z2030,Z2030⟩,⟨(R u119 Z2822 119),(R Z7301 u77 77),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3708⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4791,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5675,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R Z6817 u61 61),Z2232,Z2232⟩,⟨Z3052,(R Z7455 u77 77),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5067,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),(R Z6057 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2389 112),(R Z6950 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,Z7599,Z3328,Z3328⟩⟩,⟨⟨Z1039,Z5253,Z1039,Z1039⟩,⟨Z1832,Z6358,Z1832,Z1832⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7086 u71 71),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3557,(R Z7832 u61 61),Z3557,Z3557⟩⟩,⟨⟨Z1311,Z5415,Z1311,Z1311⟩,⟨(R u112 Z2074 112),(R Z6651 u61 61),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z7325,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39502 ok39502)
