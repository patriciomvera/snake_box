import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s27517 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7895909104260166680592) (lf 2113540) (lf 2113540)) (node (lf 130304007577765) (lf 8855364992568851546158) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491851) (lf 1071965573770756166) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 945846092036341786) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849072136) (lf 8043555118842196099096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366241058964) (lf 9150666037728258162766) (lf 103366241058964) (lf 103366241058964)) (node (lf 8120901657) (lf 9395339272) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824415) (lf 127554758180906) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 119857371906203) (lf 8855274910680699322396) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685058221) (lf 17248124940) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 135255903027208) (lf 14967038111) (lf 14967038111)) (lf 3490077)) (node (node (lf 125356406538405) (lf 8043744273325080887326) (lf 125356406538405) (lf 125356406538405)) (node (lf 14430101703) (lf 747686059164614682) (lf 14430101703) (lf 14430101703)) (node (lf 9150666052579048063176) (lf 130851414065166) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408225))) (node (node (node (lf 40133852209157) (lf 7895963147455695224848) (lf 40133852209157) (lf 40133852209157)) (node (lf 61026049810447) (lf 9372026952319524274228) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436416017) (lf 141303754604618) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 129752707727386) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 117108525703317) (lf 8855401009271242670104) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825639449) (lf 16778535041) (lf 3825639449) (lf 3825639449)) (node (lf 121510733439131) (lf 891794094777597960) (lf 121510733439131) (lf 121510733439131)) (node (lf 3187075) (lf 8781695123058330501190) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 9371927859933582409756) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 115459526606862) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 945838394515308556) (lf 1810649) (lf 1810649)) (lf 3522857)) (node (node (lf 31338833174565) (lf 6862999535715749363752) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486237360290627659) (lf 747687708901818404) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9224444023324234301610) (lf 1125990076728508436) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408241))) (node (node (node (lf 95118293082253) (lf 7527091316375616405520) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703017) (lf 9150666024534118629430) (lf 3288703017) (lf 3288703017)) (node (lf 14631469267) (lf 1071984265468428392) (lf 14631469267) (lf 14631469267)) (node (lf 13872528070709319761976) (lf 1107996570014007332) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14429659287) (lf 7895918118056491204636) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 141300800765960) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 747687700647411720) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 129755928952906) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550798350) (lf 8043564129339985739806) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564849) (lf 1157515274120101908) (lf 1564849) (lf 1564849)) (node (lf 15638241445) (lf 135254024224780) (lf 15638241445) (lf 15638241445)) (lf 3350935)) (node (node (lf 1044931881915957412) (lf 9150548923247225389096) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12249124504285802504204) (lf 141301338390566) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 139104396091597) (lf 14094073876) (lf 139104396091597) (lf 139104396091597)) (lf 3375485))) (node (node (node (lf 1216014783430656015) (lf 8043483061248158040088) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8855234388183685070992) (lf 9150512912042392404040) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976631495) (lf 15973228654) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052309766652090) (lf 130853024677926) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 828750302635278484) (lf 6862972507520915324956) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126003273486385306) (lf 725164211797442572) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832738461) (lf 13288128520) (lf 14832738461) (lf 14832738461)) (node (lf 3178773) (lf 2015442) (lf 3178773) (lf 3178773))) (node (node (lf 1319071) (lf 8855274911780210950174) (lf 1319071) (lf 1319071)) (node (lf 15369674953) (lf 765700457405693974) (lf 15369674953) (lf 15369674953)) (node (lf 66528037642313) (lf 7453232281387094294542) (lf 66528037642313) (lf 66528037642313)) (lf 3195211)) (node (node (lf 1417261) (lf 9298086849239174463532) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 115460130742314) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 8781541974282720559126) (lf 69826438094895) (lf 69826438094895)) (lf 6420151563962208682000)))) (node (node (node (node (lf 1409392645) (lf 6198817656675055681552) (lf 1409392645) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 9150548926545760272430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439662223) (lf 141303754571846) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129856946281) (lf 91269800181786) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844559501) (lf 7379517368183718068248) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228309031) (lf 9372081009808703979598) (lf 4228309031) (lf 4228309031)) (node (lf 14564384921) (lf 738668406630367240) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099197104318) (lf 16510173226) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286173) (lf 7527172387765978988572) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 1157507577135939598) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 945833996468731916) (lf 778333) (lf 778333)) (lf 3178789)) (node (node (lf 1324087980348211239) (lf 9150566932148176764958) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 909815645750247450) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 7453160227091591118868) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 7527046280379342618640) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524510351) (lf 8855337975369133785142) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948559) (lf 141302815146088) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323383) (lf 7305658340891777351716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 116560313385109) (lf 9372026936926361485336) (lf 116560313385109) (lf 116560313385109)) (node (lf 8120639513) (lf 88520618311688) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356819) (lf 1071938082556772360) (lf 138003676356819) (lf 138003676356819)) (node (lf 3252619) (lf 129755660517446) (lf 3252619) (lf 3252619))) (node (node (lf 8117414157133615939724) (lf 6862945487022662680606) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 1062938032275816462) (lf 17114325167) (lf 17114325167)) (node (lf 1777873) (lf 7305676342096147333132) (lf 1777873) (lf 1777873)) (lf 3260715)) (node (node (lf 57727112241161) (lf 7896026211044618059816) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 1044925284308811812) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 7453250299084138692628) (lf 62129722466349) (lf 62129722466349)) (lf 3506545))) (node (node (node (lf 94568470151309) (lf 7600959357463881646096) (lf 94568470151309) (lf 94568470151309)) (node (lf 7583703081) (lf 8043681238323460374586) (lf 7583703081) (lf 7583703081)) (node (lf 1531274456747122708) (lf 135255500791912) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1153058410315055288) (lf 8781695104366632828964) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870386419859607) (lf 9297870667660967264284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3959775259) (lf 141303082745864) (lf 3959775259) (lf 3959775259)) (node (lf 8389369941) (lf 11006148616) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 16778870858) (lf 3178765) (lf 3178765))) (node (node (lf 105014032031887) (lf 6863008537417445982238) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548465) (lf 1157533965818052628) (lf 1548465) (lf 1548465)) (node (lf 16040927463) (lf 16509927436) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 1400875) (lf 9372080988917983051816) (lf 1400875) (lf 1400875)) (node (lf 15906480331) (lf 1071947981584711718) (lf 15906480331) (lf 15906480331)) (node (lf 139104127590573) (lf 130851816718356) (lf 139104127590573) (lf 139104127590573)) (lf 3473789))) (node (node (node (lf 13892722831) (lf 7379409281792660979736) (lf 13892722831) (lf 13892722831)) (node (lf 483383) (lf 9372026963314640552008) (lf 483383) (lf 483383)) (node (lf 135804116164759) (lf 137454926700654) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025498287898684) (lf 7453376411968333201450) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 1157518572118163468) (lf 4094124061) (lf 4094124061)) (node (lf 8523604059) (lf 1071967769371164680) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 130857453863016) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 7600959365160463040542) (lf 1351717) (lf 1351717)) (node (lf 15302557896) (lf 141301338259478) (lf 15302557896) (lf 15302557896)) (node (lf 1621357445551554600) (lf 1107978976351305742) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342667)) (node (node (lf 59926403964941) (lf 7896026214343152943150) (lf 59926403964941) (lf 59926403964941)) (node (lf 61029271330887) (lf 1071950180607967274) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192058031) (lf 1107996569074483222) (lf 132507192058031) (lf 132507192058031)) (lf 7895891089861657165840)))) (node (node (node (node (lf 1237135) (lf 7379409277394614468624) (lf 1237135) (lf 1237135)) (node (lf 8707709974640019669132) (lf 9372062977818008420398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297806) (lf 1044946175029739594) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 108861986488346) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 936845490254913676) (lf 9371765728147973521432) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 135801968320663) (lf 9372081014206750490710) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885001) (lf 1044913185854963720) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 8707773038774536716358) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025421) (lf 8043699236229295472668) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 747686058359308302) (lf 4228341791) (lf 4228341791)) (node (lf 1056857) (lf 6272559594774731063308) (lf 1056857) (lf 1056857)) (lf 3162407)) (node (node (lf 100617059377319) (lf 9372080983420424912926) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 1157554856941944858) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 84672327663636) (lf 15906726091) (lf 15906726091)) (lf 3178861))) (node (node (node (lf 15944059559941) (lf 9371720687753653223440) (lf 15944059559941) (lf 15944059559941)) (node (lf 105015105904783) (lf 7896134305132256542774) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 141303217799278) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371723958) (lf 1107976778804412452) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 47830836387863) (lf 6420178592157042720796) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 90170758299656) (lf 16711622839) (lf 16711622839)) (node (lf 138003407855819) (lf 765694402843820040) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 16778838086) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870935) (lf 6862963501421172195358) (lf 34636696870935) (lf 34636696870935)) (node (lf 516153) (lf 10805690382) (lf 516153) (lf 516153)) (node (lf 1712289) (lf 7453376395475658784780) (lf 1712289) (lf 1712289)) (lf 3506477)) (node (node (lf 97318121824421) (lf 8043618178033072422952) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593524939) (lf 141303754293284) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639378441399271468) (lf 7453376399873705295892) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3408249))) (node (node (node (lf 918828892453732493) (lf 9371864802941729341456) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702673) (lf 8855364999165921312826) (lf 11879702673) (lf 11879702673)) (node (lf 14295916693) (lf 1071986464491683948) (lf 14295916693) (lf 14295916693)) (node (lf 140204578791643) (lf 16510124068) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 31337759301641) (lf 8043537106642709839900) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911211163) (lf 2105352) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369885) (lf 909820588183601160) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 15570976872) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 8855256897381701435422) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 1157554856539291668) (lf 1515681) (lf 1515681)) (node (lf 16577847527) (lf 81373390077966) (lf 16577847527) (lf 16577847527)) (lf 3211591)) (node (node (lf 102816082665643) (lf 9371729710346070769708) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906513101) (lf 135251071606822) (lf 15906513101) (lf 15906513101)) (node (lf 8855504637150434525356) (lf 84672461881366) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3383707))) (node (node (node (lf 113811198828687) (lf 8855148807692109463576) (lf 113811198828687) (lf 113811198828687)) (node (lf 33538661720085) (lf 9371873843126332932172) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 2048033) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 8781559999676346351658) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 8043600157037493141532) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107765) (lf 1157536164304470028) (lf 8389107765) (lf 8389107765)) (node (lf 6375989279) (lf 129756465823752) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 16510713964) (lf 3522841) (lf 3522841))) (node (node (lf 1315075283132653572) (lf 8043699237328807100446) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 179225630408775) (lf 1157555956185153558) (lf 179225630408775) (lf 179225630408775)) (node (lf 128108608430249) (lf 1126010967047094286) (lf 128108608430249) (lf 128108608430249)) (lf 3539277)) (node (node (lf 97318390292645) (lf 8043618181331607306286) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 141303754342442) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 127553416003606) (lf 140203773485263) (lf 140203773485263)) (lf 6346382602065745772560)))) (node (node (node (node (lf 1630359) (lf 8855148803294062952464) (lf 1630359) (lf 1630359)) (node (lf 61026184060967) (lf 9297978767246163886132) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465169) (lf 1157555959674814538) (lf 5436465169) (lf 5436465169)) (node (lf 9445818464106941382832) (lf 14094123034) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46731190542357) (lf 9371864807339775852568) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 9372081032898448162936) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232909840411) (lf 693635708220506120) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105597) (lf 1044950575559278662) (lf 2105597) (lf 2105597))) (node (node (lf 86322065875085) (lf 8043744272225569259548) (lf 86322065875085) (lf 86322065875085)) (node (lf 8523341871) (lf 891801246435426318) (lf 8523341871) (lf 8523341871)) (node (lf 1827033) (lf 8559955859918876213260) (lf 1827033) (lf 1827033)) (lf 3309863)) (node (node (lf 12282355879) (lf 7895990182247599030312) (lf 12282355879) (lf 12282355879)) (node (lf 15638077641) (lf 17248239642) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 8560027921910960783380) (lf 16040943787) (lf 16040943787)) (lf 3244399))) (node (node (node (lf 42333143932933) (lf 7600842263873569800208) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959783715651750) (lf 8043744286519220420662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855378520966094717072) (lf 17248993490) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144050110474928310) (lf 1126008769500200996) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1252047979033067543) (lf 7379409283991684235292) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416524441) (lf 93469293232136) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675210) (lf 115459055894536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 8781695125257353756746) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 6715398556030482104350) (lf 52231030431771) (lf 52231030431771)) (node (lf 466993) (lf 137449759162382) (lf 466993) (lf 466993)) (node (lf 1925351) (lf 1044950571666964492) (lf 1925351) (lf 1925351)) (lf 3277107)) (node (node (lf 128104984289445) (lf 7896134297435675148328) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 1157533967026012198) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 111060607123476) (lf 139104127639725) (lf 139104127639725)) (lf 3506553))) (node (node (node (lf 43433863553039) (lf 6346382606463792283672) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 9298140900131284402234) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 141303754883180) (lf 1761367) (lf 1761367)) (node (lf 1144052860663447738) (lf 111061815083046) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 84628054252200188107210760) (lf 7600833263271384809500) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 855787295844155546) (lf 17249026056) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853149) (lf 909835981346619400) (lf 14832853149) (lf 14832853149)) (node (lf 3440913) (lf 135255769628780) (lf 3440913) (lf 3440913))) (node (node (lf 270367) (lf 7600896314765679738910) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 137449759211540) (lf 2105505) (lf 2105505)) (node (lf 16577781927) (lf 84671925010446) (lf 16577781927) (lf 16577781927)) (lf 3424585)) (node (node (lf 102266259734699) (lf 7600977387255553949740) (lf 102266259734699) (lf 102266259734699)) (node (lf 8707854109071898132620) (lf 891806195512819754) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1107975678353244182) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 26939175854089) (lf 7895963151853741735960) (lf 26939175854089) (lf 26939175854089)) (node (lf 846777897163456660) (lf 9372062994310682837068) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 8120901717) (lf 666609712007053320) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002892771967038) (lf 1062964972189745194) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 1270064576834289691) (lf 7600896313666168111132) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685107381) (lf 1157552656979132428) (lf 12685107381) (lf 12685107381)) (node (lf 17114587355) (lf 15570108424) (lf 17114587355) (lf 17114587355)) (node (lf 3293467) (lf 2048246) (lf 3293467) (lf 3293467))) (node (node (lf 125905692598437) (lf 8855364983772758523934) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 141303754178582) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 135254024241166) (lf 136905372803273) (lf 136905372803273)) (lf 3391835)) (node (node (lf 130303739125925) (lf 9371846805035894243374) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 115462009790534) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773255855) (lf 16510009366) (lf 140203773255855) (lf 140203773255855)) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 872488965) (lf 8043483056850111528976) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 9150512897748741242926) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1157555959406379078) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762097385646) (lf 8707601877799440515098) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82209907429036952849055752) (lf 7600842268271616311320) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 846777897163456660) (lf 9298239990318203011150) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384981) (lf 135249325555720) (lf 14564384981) (lf 14564384981)) (node (lf 140204310388927) (lf 1126027461600804906) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 981886983952629915) (lf 9150422815860589019164) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685058205) (lf 141303754096652) (lf 12685058205) (lf 12685058205)) (node (lf 17114587343) (lf 2015240) (lf 17114587343) (lf 17114587343)) (lf 3359007)) (node (node (lf 125356406571173) (lf 8855401012569777553438) (lf 125356406571173) (lf 125356406571173)) (node (lf 15503843527) (lf 1157516374034399258) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 16509943822) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 6420241635954756255760) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049777679) (lf 8043618185729653817398) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965201) (lf 137452510781514) (lf 7583965201) (lf 7583965201)) (node (lf 136905775440055) (lf 130852219371546) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117110136316053) (lf 9371909843336049639448) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 88520081375240) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139083) (lf 909808493555515400) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195139) (lf 127556637229126) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 9372026939125384740892) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325179) (lf 141301338193934) (lf 17114325179) (lf 17114325179)) (node (lf 1810641) (lf 945846091096817676) (lf 1810641) (lf 1810641)) (lf 3162411)) (node (node (lf 22542605918217) (lf 7822230227550390878248) (lf 22542605918217) (lf 22542605918217)) (node (lf 181424653697099) (lf 1157516374705487908) (lf 181424653697099) (lf 181424653697099)) (node (lf 1941613) (lf 8560036929110215540756) (lf 1941613) (lf 1941613)) (lf 3441009))) (node (node (node (lf 112710479126669) (lf 9371765723749927010320) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 9372026953419035902006) (lf 3288702993) (lf 3288702993)) (node (lf 14631485651) (lf 1157555961688080488) (lf 14631485651) (lf 14631485651)) (node (lf 136905775456473) (lf 1062964971787092004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282224791) (lf 8043492070646436053020) (lf 12282224791) (lf 12282224791)) (node (lf 4094124075) (lf 14094180360) (lf 4094124075) (lf 4094124075)) (node (lf 6241869901) (lf 765702099425329160) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 130855440597066) (lf 3383707) (lf 3383707))) (node (node (lf 86441664369572614550765582) (lf 8855220868584682405918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 747686058761961492) (lf 1564833) (lf 1564833)) (node (lf 1941733) (lf 127552744914956) (lf 1941733) (lf 1941733)) (lf 3375425)) (node (node (lf 1044936279962468516) (lf 9150666016837537234984) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027432139) (lf 1044926383820439590) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091565) (lf 135254024290324) (lf 139104396091565) (lf 139104396091565)) (lf 3391869))) (node (node (node (lf 1216014783430770703) (lf 6198817661073102192664) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 3959873589) (lf 9371873840927309676616) (lf 3959873589) (lf 3959873589)) (node (lf 135804653068499) (lf 17248927854) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 16510140454) (lf 2072701) (lf 2072701))) (node (node (lf 972865490711134356) (lf 7527055294175667142684) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998013082) (lf 747686058225090572) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353181) (lf 135253218344968) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 2048210) (lf 3277077) (lf 3277077))) (node (node (lf 1319069) (lf 9150422816960100646942) (lf 1319069) (lf 1319069)) (node (lf 15369674957) (lf 1157518572789252118) (lf 15369674957) (lf 15369674957)) (node (lf 66528037642281) (lf 91268994875406) (lf 66528037642281) (lf 66528037642281)) (lf 3244363)) (node (node (lf 33538124898341) (lf 9371873825534146887724) (lf 33538124898341) (lf 33538124898341)) (node (lf 43435743043599) (lf 1044928582843695146) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648379043718479918) (lf 108861718052886) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6715299469142098378768)))) (node (node (node (node (lf 2483134469) (lf 6346391609265000529936) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 9150666020136072118318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 137452242346054) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991998988336) (lf 945849390571274266) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 792721505079378060) (lf 7600878297068635340824) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 3691307031) (lf 9372026969911710318676) (lf 3691307031) (lf 3691307031)) (node (lf 14564368585) (lf 747675606019325960) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 16778608682) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15944730714125) (lf 7600959364060951412764) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 725164211931660302) (lf 16980091037) (lf 16980091037)) (node (lf 778329) (lf 8559928838321111941132) (lf 778329) (lf 778329)) (lf 3195173)) (node (node (lf 161631296618535) (lf 9298140884738121613342) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 115459526705178) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052578913616040) (lf 8781325800401094754324) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539297))) (node (node (node (lf 9740205152083120300036) (lf 7600833256674315042832) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403519221931) (lf 9150485880549023481910) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448465) (lf 129756466258028) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 7453232293481722200100) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 116560313417877) (lf 9372080980121890029592) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416639157) (lf 88520752545800) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 9932275720) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 130855172161606) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615890572) (lf 7379454321087469649950) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 1157554856136638478) (lf 17114325151) (lf 17114325151)) (node (lf 2105561) (lf 945849389631750156) (lf 2105561) (lf 2105561)) (lf 3309867)) (node (node (lf 57727112224777) (lf 8855256902879259574312) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314784459) (lf 1157552658589745188) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 945849390168621076) (lf 68726792233005) (lf 68726792233005)) (lf 3539313))) (node (node (node (lf 112160656195725) (lf 7600977371862391160848) (lf 112160656195725) (lf 112160656195725)) (node (lf 7583703057) (lf 8043699252721969889338) (lf 7583703057) (lf 7583703057)) (node (lf 14564368595) (lf 141303754850408) (lf 14564368595) (lf 14564368595)) (node (lf 9445854497302006923448) (lf 127554355527716) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 13745439023113) (lf 9371657643955939688476) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 130852689133576) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 11140382728) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 137455463907402) (lf 3244301) (lf 3244301))) (node (node (lf 122606218076303) (lf 7379517371482252951582) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 909815645347594260) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 16778362892) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 163830319906859) (lf 7527055302971760164908) (lf 163830319906859) (lf 163830319906859)) (node (lf 13758980237) (lf 1157555957258895398) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 1108016360149860372) (lf 139104127393965) (lf 139104127393965)) (lf 3506557))) (node (node (node (lf 11745353871) (lf 7600770210677578252312) (lf 11745353871) (lf 11745353871)) (node (lf 168229171806260) (lf 9372081006510169096264) (lf 168229171806260) (lf 168229171806260)) (node (lf 135804653068487) (lf 141304023335022) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606779068) (lf 108863060230186) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 32437673631771) (lf 8043591149838238384156) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 891801246301208588) (lf 8389107771) (lf 8389107771)) (node (lf 6376087583) (lf 13556596744) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 16510681192) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 7896107270340352737310) (lf 29140078370853) (lf 29140078370853)) (node (lf 15302557900) (lf 1044923634303172630) (lf 15302557900) (lf 15302557900)) (node (lf 1621361843598065704) (lf 8560181040999756775438) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3391821)) (node (node (lf 59926403915789) (lf 8855256906177794457646) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 1157555957527330858) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 1062964970847567894) (lf 140203907735759) (lf 140203907735759)) (lf 8043465042451602014224)))) (node (node (node (node (lf 1368207) (lf 7526983229984559317008) (lf 1368207) (lf 1368207)) (node (lf 8707709976289488437388) (lf 9372080992216517935150) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125265038) (lf 1157552661139882058) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 111061009776666) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 8043618169236979400728) (lf 1220629) (lf 1220629)) (node (lf 855785096552431766) (lf 9372026973210245202010) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564270233) (lf 1071934784021839880) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 8781560015069509140550) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 9371864809538799108124) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 1157516373229092878) (lf 8523341883) (lf 8523341883)) (node (lf 1056849) (lf 7305577262904345001996) (lf 1056849) (lf 1056849)) (lf 3211559)) (node (node (lf 11745435815) (lf 6420241649148895789096) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 1071945232335880218) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1107970180660805652) (lf 15906726059) (lf 15906726059)) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 6715398548333900709904) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 8855364996966898057270) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948553) (lf 1720481) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371592886) (lf 8560054952304818077732) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47832447000599) (lf 6641539521041959993372) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622761) (lf 141298250317832) (lf 12416622761) (lf 12416622761)) (node (lf 120410684874907) (lf 891795194289242120) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 1044950575827714122) (lf 3326211) (lf 3326211))) (node (node (lf 52228882915351) (lf 7527046288075924013086) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 17248141326) (lf 516145) (lf 516145)) (node (lf 9445732885817342951584) (lf 108861046964236) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522861)) (node (node (lf 101716168335525) (lf 7600959370658021179432) (lf 101716168335525) (lf 101716168335525)) (node (lf 128656686547147) (lf 765703206922960934) (lf 128656686547147) (lf 128656686547147)) (node (lf 132507057873101) (lf 108861583835156) (lf 132507057873101) (lf 132507057873101)) (lf 3424633))) (node (node (node (lf 1171471) (lf 9372026932528314974224) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 9371873833230728282170) (lf 16174686383) (lf 16174686383)) (node (lf 14564368533) (lf 1157555961956515948) (lf 14564368533) (lf 14564368533)) (node (lf 140204578660539) (lf 16778559524) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 48929945346057) (lf 8855193845887406506012) (lf 48929945346057) (lf 48929945346057)) (node (lf 138001528610987) (lf 16510099464) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832853205) (lf 115460129767432) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 135255501193320) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104910) (lf 9371765731446508404766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105529) (lf 10805739540) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 1107966881723219982) (lf 16040911047) (lf 16040911047)) (lf 3227975)) (node (node (lf 129204361732267) (lf 9371765739143089799212) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027432077) (lf 141303754309670) (lf 14027432077) (lf 14027432077)) (node (lf 9298240007368015970476) (lf 1125984579304505366) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3441023))) (node (node (node (lf 927837191354318991) (lf 6641584554839210524696) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11363464596172608667668) (lf 9371900864724097204300) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9076798002144061571222) (lf 2048161) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720445434923434078) (lf 111062083518506) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 1270046982769180699) (lf 9371765730346996776988) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094009373) (lf 115459526590476) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1720328) (lf 8523603999) (lf 8523603999)) (node (lf 3195163) (lf 16779149420) (lf 3195163) (lf 3195163))) (node (node (lf 1315079681179164676) (lf 9371864810638310735902) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 179226167279687) (lf 10805755926) (lf 179226167279687) (lf 179226167279687)) (node (lf 136905372803301) (lf 1044950571801182222) (lf 136905372803301) (lf 136905372803301)) (lf 3359055)) (node (node (lf 97318390292621) (lf 7600959373956556062766) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405666967755) (lf 141304022777898) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485231) (lf 1108013061749145622) (lf 140203773485231) (lf 140203773485231)) (lf 6420169578360718196752)))) (node (node (node (node (lf 1630375) (lf 6346436645261274316816) (lf 1630375) (lf 1630375)) (node (lf 25841409253391) (lf 9371765743541136310324) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 13557309514) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 135254024339482) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182836931263069331460) (lf 7896134288639582126104) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 88520082333708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154291458074) (lf 738671705165299720) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 2105593) (lf 14094483526) (lf 2105593) (lf 2105593))) (node (node (lf 121506572230805) (lf 8855419025868775440412) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 1157533965415399438) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 81373255860236) (lf 1827025) (lf 1827025)) (lf 3326247)) (node (node (lf 15503581351) (lf 8855220874082240544808) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 135250736005146) (lf 15638143177) (lf 15638143177)) (node (lf 16846250187) (lf 8781388850795878055956) (lf 16846250187) (lf 16846250187)) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 8855220860888101011472) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 8855401025763917086774) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120410953392339) (lf 16778936481) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 8560199067492894195748) (lf 2039929) (lf 2039929))) (node (node (lf 1252047979033116695) (lf 7526983236581629083676) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622825) (lf 141298653020168) (lf 16711622825) (lf 16711622825)) (node (lf 8191345281055680184474) (lf 10334978056) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 127556905664586) (lf 3482023) (lf 3482023))) (node (node (lf 34636696838159) (lf 6862972508620426952734) (lf 34636696838159) (lf 34636696838159)) (node (lf 96718788214909369626001440) (lf 141304022548494) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15705358564) (lf 1062964970176479244) (lf 15705358564) (lf 15705358564)) (lf 3309875)) (node (node (lf 128105521160357) (lf 8855364989270316662824) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 909818394999078950) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 1107996568940265492) (lf 130307900154029) (lf 130307900154029)) (lf 3539321))) (node (node (node (lf 43433863667727) (lf 6715317487938654404632) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 9371927876426256826426) (lf 11879653521) (lf 11879653521)) (node (lf 119311441748167) (lf 137454792482924) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144052860663316666) (lf 14094221350) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 84628054252200188107194376) (lf 8043555121041219354652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004373065261226) (lf 725157614727577612) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832804045) (lf 115462009045000) (lf 14832804045) (lf 14832804045)) (node (lf 3457297) (lf 15973630062) (lf 3457297) (lf 3457297))) (node (node (lf 270365) (lf 7822257243650597011486) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 738678859641421846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 945846091231035406) (lf 15503777959) (lf 15503777959)) (lf 3457353)) (node (node (lf 128654538801323) (lf 9371864818334892130348) (lf 128654538801323) (lf 128654538801323)) (node (lf 1695823) (lf 1157533967294447658) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 7453250300183650320406) (lf 69826572574799) (lf 69826572574799)) (lf 5756068777307456864272))) (node (node (node (lf 26939175837705) (lf 8043537104443686584344) (lf 26939175837705) (lf 26939175837705)) (node (lf 103366442524836) (lf 9372081008709192351820) (lf 103366442524836) (lf 103366442524836)) (node (lf 5973385241) (lf 738667307118723080) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889967) (lf 1071972171444502570) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 120407194837147) (lf 7822257242551085383708) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107373) (lf 1071945231396356108) (lf 12685107373) (lf 12685107373)) (node (lf 14967070879) (lf 135255500324872) (lf 14967070879) (lf 14967070879)) (lf 3391773)) (node (node (lf 125906229502117) (lf 9298086841542593069086) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893181639) (lf 137449759227926) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803241) (lf 127552879132686) (lf 136905372803241) (lf 136905372803241)) (lf 3539291)) (node (node (lf 103915460059277) (lf 7600977388355065577518) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967695) (lf 141301338652742) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 16778444822) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 7379400270195359711248))))) (node (node (node (node (node (lf 1409359877) (lf 9150287701274697891856) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884133) (lf 9298086850338686091310) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717199) (lf 13288874054) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 8781388854094412939290) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 97316511015053) (lf 8043564126041450856472) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 9372026966613175435342) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 666610811518697480) (lf 14564384969) (lf 14564384969)) (node (lf 140204310257855) (lf 129753781469226) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119859250954395) (lf 9297996768450533867548) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091061) (lf 137449759145996) (lf 16980091061) (lf 16980091061)) (node (lf 14966972575) (lf 2048008) (lf 14966972575) (lf 14966972575)) (lf 3490079)) (node (node (lf 1368103) (lf 9371909846634584522782) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 765700457674129434) (lf 15503909063) (lf 15503909063)) (node (lf 8855486620552901755048) (lf 16778379278) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 6715389541134645952528) (lf 40133852274697) (lf 40133852274697)) (node (lf 91277957943850287122137102) (lf 8855274924974350483510) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 141304023040074) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 16510042138) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 98966516727957) (lf 8855419023669752184856) (lf 98966516727957) (lf 98966516727957)) (node (lf 3825541145) (lf 88520215609352) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139035) (lf 115458653192200) (lf 138003542139035) (lf 138003542139035)) (node (lf 3219847) (lf 1108013064970371142) (lf 3219847) (lf 3219847))) (node (node (lf 8117288054694580748428) (lf 6346436652957855711262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325175) (lf 1044923633766301710) (lf 17114325175) (lf 17114325175)) (node (lf 2105565) (lf 1125990076191637516) (lf 2105565) (lf 2105565)) (lf 3195179)) (node (node (lf 57727112241189) (lf 7379517376979811090472) (lf 57727112241189) (lf 57727112241189)) (node (lf 181425459003467) (lf 1157533966891794468) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727060930637) (lf 91269397528596) (lf 68727060930637) (lf 68727060930637)) (lf 3457393))) (node (node (node (lf 112711552868493) (lf 8043618164838932889616) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 9372062982216054931510) (lf 7583703085) (lf 7583703085)) (node (lf 1744981) (lf 15570575464) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 14094204964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429708439) (lf 8855148809891132719132) (lf 14429708439) (lf 14429708439)) (node (lf 4228341803) (lf 127554154201096) (lf 4228341803) (lf 4228341803)) (node (lf 8389369947) (lf 909817289648668680) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 1108016363773739082) (lf 3178761) (lf 3178761))) (node (node (lf 87421577519247) (lf 6715425577628246376478) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 1157516373631746068) (lf 2105535) (lf 2105535)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 1044936280432255142) (lf 9298239969427482083368) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 114912724082829) (lf 1157552658723962918) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057627309) (lf 127553281785876) (lf 132507057627309) (lf 132507057627309)) (lf 3416479))) (node (node (node (lf 10671497359) (lf 6420178589958019465240) (lf 10671497359) (lf 10671497359)) (node (lf 450613) (lf 8855401035659521736776) (lf 450613) (lf 450613)) (node (lf 135804116164807) (lf 135255903445102) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711438235534327868) (lf 16778575910) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 972878685320454294) (lf 7600842270470639566876) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094124085) (lf 1157516373094875148) (lf 4094124085) (lf 4094124085)) (node (lf 6376087639) (lf 115462277513224) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 16779231442) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 9297996769550045495326) (lf 1319065) (lf 1319065)) (node (lf 14228750536) (lf 1157533965952270358) (lf 14228750536) (lf 14228750536)) (node (lf 62129453998121) (lf 945849389765967886) (lf 62129453998121) (lf 62129453998121)) (lf 3260747)) (node (node (lf 24741897609229) (lf 9372026947921477763116) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534031) (lf 1157552658992398378) (lf 52232104534031) (lf 52232104534031)) (node (lf 1648386740299874350) (lf 945866982489145366) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7526956208386795044880)))) (node (node (node (node (lf 2483200005) (lf 6420178585559972954128) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 9298239972726016966702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8191291231262545068174) (lf 141304023007302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991730552880) (lf 93468823470106) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252850316) (lf 8855256894083166552088) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802102669479) (lf 9150666042126304673878) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 765690004797243400) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 137455463645226) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 8043681221830785957916) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341815) (lf 738678859104550926) (lf 4228341815) (lf 4228341815)) (node (lf 778321) (lf 1107963583054069772) (lf 778321) (lf 778321)) (lf 3227941)) (node (node (lf 161631833489447) (lf 9371927861033094037534) (lf 161631833489447) (lf 161631833489447)) (node (lf 12101532535098593320968) (lf 141301338292250) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16040960235) (lf 82473304375316) (lf 16040960235) (lf 16040960235)) (lf 3309929))) (node (node (node (lf 9740205152083657170948) (lf 7895981161854204739600) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015105904807) (lf 9371846809433940754486) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432137) (lf 141303083581548) (lf 14027432137) (lf 14027432137)) (node (lf 135805189939383) (lf 945847192219074596) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1237015) (lf 6198817663272125448220) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 141297310679048) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 135249862492168) (lf 138003676356811) (lf 138003676356811)) (node (lf 3285391) (lf 1108016363505303622) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 7895963155152276619294) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 1071945231530573838) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1777825) (lf 8560054939110678544396) (lf 1777825) (lf 1777825)) (lf 3326251)) (node (node (lf 89464347826477860678582280) (lf 9150404808059149271080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129207314800843) (lf 11007172644) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329504812) (lf 8781415872393642328084) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3252619))) (node (node (node (lf 112161729937549) (lf 7896125277042280857616) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879702701) (lf 9371864826031473524794) (lf 11879702701) (lf 11879702701)) (node (lf 14832804051) (lf 137454524047464) (lf 14832804051) (lf 14832804051)) (node (lf 1153058409375531192) (lf 130852890460196) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 31337759301653) (lf 6641584557038233780252) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393259) (lf 141303216979976) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369933) (lf 135251070599176) (lf 8389369933) (lf 8389369933)) (node (lf 3293453) (lf 1062977069502005352) (lf 3293453) (lf 3293453))) (node (node (lf 7010483411371519295630) (lf 7600878300367170224158) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105533) (lf 115459526656020) (lf 2105533) (lf 2105533)) (node (lf 15638257863) (lf 6051198666989325418510) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 163831125213227) (lf 7600842279266732589100) (lf 163831125213227) (lf 163831125213227)) (node (lf 121509793849485) (lf 11141390374) (lf 121509793849485) (lf 121509793849485)) (node (lf 9298240007368016167116) (lf 16509992980) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539325))) (node (node (node (lf 13892837519) (lf 7895918115857467949080) (lf 13892837519) (lf 13892837519)) (node (lf 1482805) (lf 8855365009061525962828) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 2015393) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 945866983831322666) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 50029859676187) (lf 6863008536317934354460) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074925) (lf 1157533965281181708) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 135253486813192) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 16779116648) (lf 3473689) (lf 3473689))) (node (node (lf 24741763391493) (lf 8043681222930297585694) (lf 24741763391493) (lf 24741763391493)) (node (lf 1630279) (lf 1157552657650221078) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 108861181181966) (lf 132506789404873) (lf 132506789404873)) (lf 3457357)) (node (node (lf 90673421238059478307651596) (lf 9371765740242601426990) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61029271330831) (lf 17248370730) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735727) (lf 14094090262) (lf 140203907735727) (lf 140203907735727)) (lf 5829873768000938803216)))) (node (node (node (node (lf 1630351) (lf 7600770206279531741200) (lf 1630351) (lf 1630351)) (node (lf 1433647) (lf 7527091336166825705524) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1157554860163170378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107210014928) (lf 1062964971116003354) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944596496389) (lf 7896107267041817853976) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107989974287311014) (lf 9372063014101892137072) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711884953) (lf 9529573384) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 111063962566726) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280076) (lf 8043708243428550230044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 765700456868823054) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 7453151215494289850380) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227943)) (node (node (lf 12282306727) (lf 7379481348182792060968) (lf 12282306727) (lf 12282306727)) (node (lf 128107132035271) (lf 1157555956453589018) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846282987) (lf 6125057704176870785044) (lf 16846282987) (lf 16846282987)) (lf 3342701))) (node (node (node (lf 42333143965709) (lf 7379481334988652527632) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 9150512902146787754038) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 2105554) (lf 14027399313) (lf 14027399313)) (node (lf 1117028512710705334) (lf 93469494558756) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447049751) (lf 6715326497336932417564) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622745) (lf 91270269943816) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855771) (lf 909809593067159560) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 14094516298) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870927) (lf 7600833264370896437278) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 135250735906830) (lf 499769) (lf 499769)) (node (lf 1892581) (lf 945866981818056716) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 128104447402149) (lf 7896107275837910876200) (lf 128104447402149) (lf 128104447402149)) (node (lf 128657491853515) (lf 1157518573862993958) (lf 128657491853515) (lf 128657491853515)) (node (lf 132507057873069) (lf 945866982354927636) (lf 132507057873069) (lf 132507057873069)) (lf 3449251))) (node (node (node (lf 25840603766799) (lf 9372080975723843518480) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 8855419042361449857082) (lf 11879686313) (lf 11879686313)) (node (lf 14832803989) (lf 15839010924) (lf 14832803989) (lf 14832803989)) (node (lf 138004481663163) (lf 93469628776486) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 84626873552489231146975240) (lf 6862963500321660567580) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001528610971) (lf 17248993288) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853197) (lf 1044928579017981960) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 1071986467780018284) (lf 3375377) (lf 3375377))) (node (node (lf 8191210140627843072142) (lf 7379535385880762466334) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1450145) (lf 17248190484) (lf 1450145) (lf 1450145)) (node (lf 16040911015) (lf 7305586271203111387150) (lf 16040911015) (lf 16040911015)) (lf 3293511)) (node (node (lf 129205167038635) (lf 8043618180232095678508) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738445) (lf 137450094862374) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 7453223278585886048278) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473791))) (node (node (node (lf 1187857) (lf 6715371531134182948888) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9371927886321861476428) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 2105594) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720445434923434046) (lf 1107996570416660522) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 1270064574955225115) (lf 7379535384781250838556) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8389107757) (lf 141301338177548) (lf 8389107757) (lf 8389107757)) (node (lf 14967070935) (lf 16510500872) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 16510730350) (lf 3244315) (lf 3244315))) (node (node (lf 1315079681447600132) (lf 7896134291938117009438) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 179226167328839) (lf 17248206870) (lf 179226167328839) (lf 179226167328839)) (node (lf 132506789388489) (lf 1071972169565454350) (lf 132506789388489) (lf 132506789388489)) (lf 3539279)) (node (node (lf 103915460059301) (lf 8855337970971087274030) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 909835987185123398) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 1126029659281915926) (lf 140203773452495) (lf 140203773452495)) (lf 6641530507245635469328)))) (node (node (node (node (lf 108862792450190) (lf 6715371526736136437776) (lf 108862792450190) (lf 108862792450190)) (node (lf 61026049810471) (lf 8043618184630142189620) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436448785) (lf 17248632906) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672231) (lf 127553684439066) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10182981059645284720644) (lf 8043708241229526974488) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1107989974220062870) (lf 88520216551438) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733439179) (lf 747678904554258440) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 135254024699974) (lf 2105585) (lf 2105585))) (node (node (lf 121506572230797) (lf 9150566931048665137180) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 909815644944941070) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 1107966881589002252) (lf 2105567) (lf 2105567)) (lf 3424553)) (node (node (lf 1035927981531660455) (lf 9150368779262130241576) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044953874766045382) (lf 137449759260698) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16846250155) (lf 90169885884436) (lf 16846250155) (lf 16846250155)) (lf 3309935))) (node (node (node (lf 9887797121270329483268) (lf 6863008529720864587792) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 9150548930943806783542) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119861130461395) (lf 17249026258) (lf 119861130461395) (lf 119861130461395)) (node (lf 1693423836756377656) (lf 8781559996377811468324) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 10671562903) (lf 7600770212876601507868) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 141300532297736) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 135250265194504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 1108013065238806602) (lf 3514795) (lf 3514795))) (node (node (lf 52228882882575) (lf 7379481342685233922078) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564861) (lf 1157509776561881108) (lf 1564861) (lf 1564861)) (node (lf 15906709733) (lf 1071972169431236620) (lf 15906709733) (lf 15906709733)) (lf 3391797)) (node (node (lf 828759099802173604) (lf 9150512894450206359592) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12249052440094493458444) (lf 1157536166049300518) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104396091621) (lf 1044950572203835412) (lf 139104396091621) (lf 139104396091621)) (lf 3187075))) (node (node (node (lf 1215997190170869775) (lf 6862891440528599253016) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686377) (lf 9371864833728054919240) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415315) (lf 141304023318636) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034554964132026) (lf 127554489745446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 119307280507029) (lf 9297933718055750565916) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004373065261210) (lf 725160913262510092) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353237) (lf 1044943972181000200) (lf 16980353237) (lf 16980353237)) (node (lf 3490065) (lf 135255903846510) (lf 3490065) (lf 3490065))) (node (node (lf 270361) (lf 7896044219945569435678) (lf 270361) (lf 270361)) (node (lf 14295867593) (lf 747686058896179222) (lf 14295867593) (lf 14295867593)) (node (lf 9076870068535266164902) (lf 90169483231246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490121)) (node (node (lf 128655344107691) (lf 7896134299634698403884) (lf 128655344107691) (lf 128655344107691)) (node (lf 44535523139655) (lf 909820594022334506) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 93468555034646) (lf 69826572574767) (lf 69826572574767)) (lf 5829855753602429288464))) (node (node (node (lf 82208726765350394861289480) (lf 8855193843688383250456) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 103366442524820) (lf 8855401038958056620110) (lf 103366442524820) (lf 103366442524820)) (node (lf 8120901705) (lf 891789696731021320) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889951) (lf 14094254122) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 120409073885339) (lf 7896044218846057807900) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 1157555955514064908) (lf 12685107357) (lf 12685107357)) (node (lf 14967038159) (lf 15838576648) (lf 14967038159) (lf 14967038159)) (lf 3440925)) (node (node (lf 98967590600869) (lf 9371873817837565493278) (lf 98967590600869) (lf 98967590600869)) (node (lf 14430052551) (lf 141304022614038) (lf 14430052551) (lf 14430052551)) (node (lf 132506789159081) (lf 1108013061212274702) (lf 132506789159081) (lf 132506789159081)) (lf 3318163)) (node (node (lf 130303739125901) (lf 9371864819434403758126) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609439695047) (lf 1157552660871446598) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 6272631660065350516762) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7526974222785304559632))))) (node (node (node (node (node (lf 2483101701) (lf 9371648630159615164432) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 8855401021365870575662) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491847) (lf 17248600134) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974385) (lf 90170288537626) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 6863008534118911098904) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655847) (lf 9372062995410194464846) (lf 3825655847) (lf 3825655847)) (node (lf 16711885015) (lf 693632409685573640) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 130853293113386) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119859250970779) (lf 9371783744745506291740) (lf 119859250970779) (lf 119859250970779)) (node (lf 12684992669) (lf 725162012908371982) (lf 12684992669) (lf 12684992669)) (node (lf 17114587295) (lf 5460875833932270125068) (lf 17114587295) (lf 17114587295)) (lf 3522847)) (node (node (lf 30239724216359) (lf 8855419026968287068190) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 891801247240732698) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150634525732254580904) (lf 137455463415822) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490145))) (node (node (node (lf 40134926016521) (lf 7379472327789397770256) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510375) (lf 7896107283534492270646) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448521) (lf 127557443002472) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323415) (lf 16778477594) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 116558702772373) (lf 9371927857734559154200) (lf 116558702772373) (lf 116558702772373)) (node (lf 8120639529) (lf 141296773742600) (lf 8120639529) (lf 8120639529)) (node (lf 122610245066955) (lf 1044916484389896200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 8781713137456840015942) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939732) (lf 6715371534432717832222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819226783) (lf 1157552657113350158) (lf 12819226783) (lf 12819226783)) (node (lf 1810593) (lf 91268860657676) (lf 1810593) (lf 1810593)) (lf 3244331)) (node (node (lf 31338833174537) (lf 7600878305864728363048) (lf 31338833174537) (lf 31338833174537)) (node (lf 181425459019851) (lf 1157536165915082788) (lf 181425459019851) (lf 181425459019851)) (node (lf 68727060930605) (lf 1107976777730670612) (lf 68727060930605) (lf 68727060930605)) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 7527172381168909221904) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670225) (lf 9372080996614564446262) (lf 3288670225) (lf 3288670225)) (node (lf 1531274456747122708) (lf 17248878696) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1153058410315186392) (lf 137453047676964) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14429905047) (lf 9150296715071022415900) (lf 14429905047) (lf 14429905047)) (node (lf 34638576050203) (lf 141302814277640) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869853) (lf 1071946878649925640) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 16510435402) (lf 3211529) (lf 3211529))) (node (node (lf 122606218076311) (lf 8043591150937750011934) (lf 122606218076311) (lf 122606218076311)) (node (lf 1548473) (lf 891801246838079508) (lf 1548473) (lf 1548473)) (node (lf 1876133) (lf 130851279847436) (lf 1876133) (lf 1876133)) (lf 3440961)) (node (node (lf 1044936280432255140) (lf 9372026945722454507560) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14832738507) (lf 1157554857747251238) (lf 14832738507) (lf 14832738507)) (node (lf 139104127590605) (lf 129752305074196) (lf 139104127590605) (lf 139104127590605)) (lf 3441021))) (node (node (node (lf 11745239183) (lf 6862900447727854010392) (lf 11745239183) (lf 11745239183)) (node (lf 483381) (lf 9150548940839411433544) (lf 483381) (lf 483381)) (node (lf 118211661586583) (lf 141303754899566) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025498287898684) (lf 137455463612454) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 972878685320454292) (lf 8043564128240474112028) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 4094124077) (lf 765700456734605324) (lf 4094124077) (lf 4094124077)) (node (lf 6376087631) (lf 1044946171204288520) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 129757942218856) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 9371783745845017919518) (lf 1319057) (lf 1319057)) (node (lf 15302492360) (lf 1157536164975558678) (lf 15302492360) (lf 15302492360)) (node (lf 66527500509225) (lf 93468018163726) (lf 66527500509225) (lf 66527500509225)) (lf 3293515)) (node (node (lf 59926403964965) (lf 7600878309163263246382) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556239) (lf 1157554858015686698) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 111060741341206) (lf 132507192090799) (lf 132507192090799)) (lf 7600743184681767469072)))) (node (node (node (node (lf 9592469058911473827845) (lf 6862900443329807499280) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 8707709976289488486540) (lf 9372026949020989390894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781587041621250719886) (lf 115462278225994) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225898279994892218925104) (lf 945864783734292506) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 936845490254913678) (lf 9150404799263056248856) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 135802505322663) (lf 9372026971011221946454) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 115458250489864) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 8560199086184591867974) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069845) (lf 7600977378459460927516) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 1157515273717448718) (lf 4228341807) (lf 4228341807)) (node (lf 761937) (lf 6051198665889813790732) (lf 761937) (lf 761937)) (lf 3309861)) (node (node (lf 161631833538599) (lf 9372026940224896368670) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027399367) (lf 1157552657918656538) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 945840594075467796) (lf 16846266603) (lf 16846266603)) (lf 3342697))) (node (node (node (lf 1155085) (lf 9150359758868735950864) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 9371864823832450269238) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948557) (lf 130855977885806) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371723990) (lf 91270471270436) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 30238650343447) (lf 6346391615862070296604) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 88521021014024) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356763) (lf 137448885747720) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293443) (lf 16510402630) (lf 3293443) (lf 3293443))) (node (node (lf 17044242358287) (lf 8043537107742221467678) (lf 17044242358287) (lf 17044242358287)) (node (lf 516157) (lf 1157555955648282638) (lf 516157) (lf 516157)) (node (lf 2105553) (lf 93467883945996) (lf 2105553) (lf 2105553)) (lf 3391789)) (node (node (lf 89464347826477860678565896) (lf 9371765736944066543656) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1053962173398221003) (lf 17248321572) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13429788193594314162220) (lf 93468420816916) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3375481))) (node (node (node (lf 112161730035853) (lf 9150503874056812068880) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879702697) (lf 8043708259921224646714) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 141304023285864) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067032763) (lf 1108016361223602212) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 48929945346069) (lf 6862945485923151052828) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001394393243) (lf 1318920) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241755165) (lf 891806189405683720) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 1071984268756762728) (lf 3211535) (lf 3211535))) (node (node (lf 8191075032088930599054) (lf 8043600158137004769310) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 1157552657516003348) (lf 1515697) (lf 1515697)) (node (lf 15638257831) (lf 945837295137882126) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 163831125229611) (lf 8855220876281263800364) (lf 163831125229611) (lf 163831125229611)) (node (lf 130305886871693) (lf 17248337958) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 16778428436) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359103))) (node (node (node (lf 13892968591) (lf 8043492068447412797464) (lf 13892968591) (lf 13892968591)) (node (lf 3557072917) (lf 9298086866831360507980) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 2105590) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060608667254972) (lf 8560199070791429079082) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 50031738724379) (lf 7527091322972686172188) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 909815644810723340) (lf 4094074909) (lf 4094074909)) (node (lf 8523604047) (lf 127557442535432) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 130857722298476) (lf 3490073) (lf 3490073))) (node (node (lf 29140078338053) (lf 7600977379558972555294) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468220762757857351) (lf 1071945232067444758) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789404841) (lf 111060204470286) (lf 132506789404841) (lf 132506789404841)) (lf 3490125)) (node (node (lf 90673421238059478307602444) (lf 7600896323561772761134) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364644900102929432590) (lf 135251340042282) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 135254024306710) (lf 132507191861423) (lf 132507191861423)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1368215) (lf 8043492064049366286352) (lf 1368215) (lf 1368215)) (node (lf 26941189349415) (lf 8855256909476329340980) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465229) (lf 1071967772794011722) (lf 5436465229) (lf 5436465229)) (node (lf 9445818464107209818288) (lf 1071972170370760730) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29139004497941) (lf 8043681219631762702360) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287310998) (lf 9372081028500401651824) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794139) (lf 675621309442588680) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1107996572295708742) (lf 2105599) (lf 2105599))) (node (node (lf 85837127663781805736230924) (lf 8043735265026314502172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 1157518572252381198) (lf 4228243487) (lf 4228243487)) (node (lf 1827037) (lf 945837295003664396) (lf 1827037) (lf 1827037)) (lf 3260711)) (node (node (lf 15503532199) (lf 7600842277067709333544) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906183) (lf 10805788698) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943819) (lf 7453223277486374420500) (lf 16040943819) (lf 16040943819)) (lf 3211631))) (node (node (node (lf 42334217707533) (lf 7527055287578597376016) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 9371900852629469298742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948497) (lf 16510501025) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957162926262) (lf 108862657576996) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1252047977422454807) (lf 6862900449926877265948) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622837) (lf 141298384551944) (lf 16711622837) (lf 16711622837)) (node (lf 138003407790235) (lf 10066509832) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 135254024732746) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 8043555122140730982430) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 141303754113038) (lf 499761) (lf 499761)) (node (lf 1925349) (lf 111060070252556) (lf 1925349) (lf 1925349)) (lf 3506479)) (node (node (lf 128105521160359) (lf 9371864816135868874792) (lf 128105521160359) (lf 128105521160359)) (node (lf 128657491869899) (lf 891803996489564198) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104127639757) (lf 8560199058696801173524) (lf 139104127639757) (lf 139104127639757)) (lf 3473785))) (node (node (node (lf 43432789811215) (lf 5829873772398985314328) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 990910679573217428) (lf 17248911468) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1144052860663447770) (lf 108862791794726) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 84628054252200188107210772) (lf 7379472334386467536924) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260044443) (lf 16778534920) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 11408850952) (lf 16980353243) (lf 16980353243)) (node (lf 3408145) (lf 15839412332) (lf 3408145) (lf 3408145))) (node (node (lf 1318945) (lf 7527109338470707314718) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 135250735955988) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 945838394649526286) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 129205167055019) (lf 7527172396562072010796) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906480269) (lf 141304022745126) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 8781388851895389683734) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3506559))) (node (node (node (lf 9346855575561) (lf 7379454317788934766616) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 9372026965513663807564) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401625) (lf 17249026294) (lf 5973401625) (lf 5973401625)) (node (lf 1720445434923302974) (lf 1044950573680230442) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1270064576834273307) (lf 7527109337371195686940) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107741) (lf 1044923633632083980) (lf 8389107741) (lf 8389107741)) (node (lf 14967070927) (lf 1071984262045827080) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 16779165806) (lf 3277083) (lf 3277083))) (node (node (lf 99517413531813) (lf 8043708244528061857822) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 135250735972374) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474212521) (lf 14094024718) (lf 128108474212521) (lf 128108474212521)) (lf 3391829)) (node (node (lf 95119232770189) (lf 9150485876150976970798) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 1157536168196784198) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 130851950936086) (lf 140203773452463) (lf 140203773452463)) (lf 6715317483540607893520)))) (node (node (node (node (lf 13745036271621) (lf 7527028265980833103888) (lf 13745036271621) (lf 13745036271621)) (node (lf 34637770743823) (lf 9371864822732938641460) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965257) (lf 135253487525962) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 1126027460527063066) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10182981059645553156100) (lf 8043744270026546003992) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 3825655833) (lf 1319041) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 765693303332175880) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 8707908146763358076998) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 9298140883638609985564) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 1157536164438687758) (lf 12819325103) (lf 12819325103)) (node (lf 1826977) (lf 1125981280098484236) (lf 1826977) (lf 1826977)) (lf 3457321)) (node (node (lf 1384489) (lf 9371729708147047514152) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 141304022646810) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1107975678219026452) (lf 15772246187) (lf 15772246187)) (lf 3342703))) (node (node (node (lf 9887797121271134789636) (lf 7379517363785671557136) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288719377) (lf 9371909859828724056118) (lf 3288719377) (lf 3288719377)) (node (lf 14363033811) (lf 1157554862176436328) (lf 14363033811) (lf 14363033811)) (node (lf 13872528070709319761976) (lf 111061680865316) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 12282175639) (lf 7822131141761518780444) (lf 12282175639) (lf 12282175639)) (node (lf 9150418326558640242840) (lf 111061479538696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9224371956933029609626) (lf 137449288450056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522821) (lf 8781713139655863271498) (lf 3522821) (lf 3522821))) (node (node (lf 86441664369572614550798358) (lf 7600842271570151194654) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564857) (lf 738678859507204116) (lf 1564857) (lf 1564857)) (node (lf 1908965) (lf 14094008332) (lf 1908965) (lf 1908965)) (lf 3424565)) (node (node (lf 8560118009301034123428) (lf 8855401018067335692328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 115459862306854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823917) (lf 1071972169968107540) (lf 132507057823917) (lf 132507057823917)) (lf 3219847))) (node (node (node (lf 1216014782356914191) (lf 7526974227183351070744) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686353) (lf 8855365006862502707272) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 15972810785) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135045110511911098) (lf 129753513033766) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 119309428007061) (lf 9371720694350722990108) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150619963546) (lf 725162012774154252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832803997) (lf 1071965570347876360) (lf 14832803997) (lf 14832803997)) (node (lf 3522833) (lf 137454927102062) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 8043618172535514284062) (lf 270353) (lf 270353)) (node (lf 15369609417) (lf 1157516373765963798) (lf 15369609417) (lf 15369609417)) (node (lf 1908841) (lf 1107975677816373262) (lf 1908841) (lf 1908841)) (lf 3162443)) (node (node (lf 128655344124075) (lf 8855364991469339918380) (lf 128655344124075) (lf 128655344124075)) (node (lf 52232104534087) (lf 1157536166317735978) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 8560181045397803286550) (lf 62129856700463) (lf 62129856700463)) (lf 6346364587667236257808))) (node (node (node (lf 82209907429036952849072140) (lf 7527046284777389129752) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101167217803412) (lf 9298122896727891165262) (lf 101167217803412) (lf 101167217803412)) (node (lf 5973286937) (lf 115458116255752) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889919) (lf 135254024470570) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 102265185861787) (lf 8043618171436002656284) (lf 102265185861787) (lf 102265185861787)) (node (lf 16980091067) (lf 10805673996) (lf 16980091067) (lf 16980091067)) (node (lf 17114587351) (lf 15972810760) (lf 17114587351) (lf 17114587351)) (lf 3473693)) (node (node (lf 125355869667493) (lf 8043735266125826129950) (lf 125355869667493) (lf 125355869667493)) (node (lf 15503794375) (lf 1157515274522755098) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 129751902421006) (lf 136904835670185) (lf 136904835670185)) (lf 3375457)) (node (node (lf 97318390243469) (lf 8043708253324154880046) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717255) (lf 1157554859894734918) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 7305649328194964455450) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7600761199080276983824))))))
set_option maxRecDepth 524288 in
private def p27517 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1544414fbd8e8a0cea7ddc6090bc53ede101818292d3109c7db8532927b25a402c8057127925a64b4805513e53ee633b87438e860cea7b6cf6d0c613ede1c8840c9f6b103420985970bf93ece2c983d89f631b043c54faf8c7e3eb635c87b29f57145437d87c50f013ea63e2872e9f4f058c270804702513e963e287768f0f1af43c385148f9f14543bf86c30f9e19da7d1c51908193e861bd801c8edf1e243b74f9f86763d4c3a1c7431f3b1f443e74f9b8de61b963df86e49f33071400d839c8deb1eb437a4f978a7e0da27cac55b0a753e4e2ce82d303bd3e462bf864c9f1f163c2e84f8d8a8e060a7c5c1651ede14ac1ad4f89822e09cc37e87b50e7d3e1e2ce853a9f0b05dc7bf4f838a9e14ea7c0c53d0a753dfe180827a81c305940704f7d8b1e14ea7bdc16102ca218a7bccbb3176a0d6a7bbc275036606027bac0a51eea02aa7b4c5951ed13dd62478f6e97230e8c5c881cc9ee716542aa853a9ee3059424980e49edf0594072414d82c20c840a64f6d8ab2155c00e4f6b8b2a3d8a7b4c5530a753d9e2cc853a9ecb16647b1c5510a753d8603187151ebf1eb43684f5d8a8e14ea7adc59f076d3d6633d85510c713d5e228843e9eab165429d46798d1e13bc33c4f538d1e19e27a8c6950c1a3d3e19d87a50f4e1d227a6c45108811ab607c86f70d5a1d941d34f4b8f8a1e827a4c393070d3d1e0fb80488ee71f443b947918e461ef43c84f4597220e927a1c21b1e833c6c39281ca9e7f1c5c373c79b0dcd0236297835906ae01140464f2f9e5e0dc23aac77d0ea93cf679483a68d4f1a9c0004f3b8436073a3b1c6a50e211cb634e869b0ec51ad635a872c97f71cac358c0010d5f1ac43574a8d874e2e440e74021869a0d1401085950d321a5c32c82d90cae125c34e8bfb046617f430085510aa615241ed84051812312c6108a8d074e3c7e78f837097f700842ca86990d2e195c34e852f0a3a2fec2fe86010aa2154c61c84b108192fee10a8c6f0042165434c86970cae061434e869b0a4a14742a887090bf618bc31884bb07b6116414283ff031e2fec79cc71b06ea3cde35a87569e6b04bc07c80630de61b3e3df86ce9e6714bc28e84b100321032798c69d0d3616042c18389033e0dc40c58f2f8eaa1df438c4a8d87162b52520c69d0d3615942b38a408ec715942b38a8c870b1eb43b140218d321a5c01083850cad3c6634e869915913c4e1e5836a870b0e1461a4f0d8216002401f4b7f83c22d460008f1302e91b863de86e0967b17842ee8a32960708740e54ac98792173250cc4590c5d285e111818e870b06141c28a158e1231ba477cc6707c23022384c69b0d2e0d4c1a2862f0c6211a414946a98216002404f438596a22854136802109621a6434b86591e1a14941a68359030a125c63183850d521c2409485350a5e14ac28e835706a60d1450b829511de02940c08183038a0744072854d00222b22477c5a30a4a14bc1ec834d06b204a45cc8c1d16022d541dd810b11dd285e50a826d004212c434c86970cb23c3424b8c63070a0614354854b0a6a0d5c1a981c50301285601084b10d321a5c32c8f0d092e318c1c285a30a4a14bc0c286a90e120f641a6835902520d4c1a28b03167a09f45a88a15052a18b421f4a158d3a1a6450a8a170b4a28625a8c285051631bc34d86970c6611a45ba4b3d8a560d641a980a7087e03040724b03892e3c3463183850b46149429781850d521c241ec845116052b262058ac8960714d41ab835316060d9c2b881c496070d4c1a6827d03012b262d185250a5e0f646108b3716060f9c11183bb13f51c4e1458b788e1314d41ab8353069a0d140fb818302fe076c11e827d0a6a14bc295845106d200542b8839c8d5331bc60e81850d3a14bc28e835706a6155c2a5840b180e06fc3898c4707c218244dd4385870a3072352c7bd0e110e1629a82c10d3a1a641c283b915911a86033823c870b0e943af87610ec61d9435086a50d521ab438487510d4e1bdc1c24ac98b9a315a1c2c5350d3a1a64292835906a60d345648f2f0a6a114421f836908b20e141c4837317fd2b2659e8b511e322b2259ec69d0d32173c0f081f903fa3cc45bf8b3d001a09bc0ba4f3181ee2d540858b008d931ef43644f2f8b9e07e40fe827b02523cb622880aa8e731e6c39c4f2b874a3ca600087631e4f1eb43534f1b9e06062a787c767074d2e4639587678efa1d9a389cbaf034a311a010c6990d2e163c2cd859d1e36196c01084970e262e445f38c531e4e0e9c3b386b10e560b247874f2787ce0f84595801517fd1c4e3898bec9e4b0f84791c3a71e430dd478fcf0b0ec11c4e0108185068a0d5c11c871318c53c7634d869708ca18ba389c4970a721c4c34b869b0c6231ba389c21d1e3a1a943898285031d3c76392876103960e9434e86990b5216ac50640218a4a147425d85390d361a5c5ef8c19043a3084317863108d2119422c828516ce2fdc0c787130e2e1c6435286ad0d621a8c3738755000202e41b9802115813c6e2ce8f0c9e3300140004f1782e63c560008f138e121ef434f4f11821600fa787cbe71dfa314a786c34d068a0b62785c7bf0ea11c9e3d6872688cf119c2214f09843a3bf4783c18f1e0b1c94781c7bf0e253c065b8821d16c53bfe34e8697045e17f277ec21d039d3bee2ac86308493107c12485650c19) (q (ReplayFast.packedGroup 6 0x1d44ed817f0b4e150461f407580ea05ec39081f70d361a5c53c869d14ee01044db8563188e1d6c2c185490cd101d634d869714f21a7453b8041136e158c0c08541188d0106390802f02d21a5c34d8a790d3229ec34e8a770d1a010452e841f0ac201d44ed8179188e27b42c04075848a169c17a81ef0c1e3d2c39740418e4200bc0b4869b0d2e29e434c8a7b0a560d641a9807510a20104489804f09a20bdc0bb8a1f054609cc04980970eed09ce0ad8f8880831c842e986970d3229ec34e8a7700821eda03ac5d30d2e1a6453d869d14ee210c34e869714ee108c125815f0e4200bc0b4869b14f21a6453d868d0a560d641a98a1f05e20a8c03a889901ce024c139873d0e7e1adc35c86d70e8a1bf403f833b0f86180c48947c380a61a5c1ac811902a625cc09a8b9880eb1a6c34b8a7905461a6453d82f10d3a29dc125815f00ea1c84346852506b20d3424088910126025c4898127009a07dc4e986b70f8627f419d87470d721ecc4d749fd8d2e1a6453d868d13fa25cc07d8a75098a19924fec69706a60d1418b831513fa02840c98fdb0525274e34d869714f20a8c34687b1135f19042af8f9891231a6c34b8a7909020a8c34c8a7b05e21a7453b84230496057c390802f02d21a3428e8359068a09cc39e86b70dae1ba43a2807f01ae0cec02980ad027605544b947218ba60d5c1a687211122083c34d869714f21a7453b8563136e158452e85d30abe14bc295835706a60e740e2855b18ae182463188f38b323bfa448c6970d3a29dc2e986990f6e29ea421c1770f6f26bc4ed47a58d321a5c63b865905ae00823bbc0e711311d6e2a0869d0d36153c0da85828e43311c34d869d0a8227b42c181b5142a30d22ebc583188d174e2e986990d3a11f434b852f06b20d5c58085d703f215147ef866901222b44428807700262cca334cc6317da1a5c1ab834504722f3c10e89fc8baf1a6434e847d06ae0d3410485431fad174e34c869d08fa081c34d869714f229dc1ab83530ba6071c4db8563188d174e34c869d08fa07f401785a30d2e29dc346852f0a3a0d5c1a2855f0a7a17347ef858f0b22174c489804110a2057c12584230c1e1ea435e86dd00fe014c11d841113fa016453845d38d2e1a6453d868d0a4a14741a6834502b6134417b86690f961af4380811501d20b7c25f8a4d01de29d22c5c6bb0f491626009808e88fb175c29b85d288f3162c29a858888930d5c1a981c481431a5c34e8a430d32291c05089d30b4e3fe210cc6c10e41028634b869b148a028444882a90d3a290c2248a2d0ac211f420f82190d32291c3468c570c8216943db8a2f0d761d6c1c68697014222442248a2d004a3e9442140a188f21a5c34e8a430d3629142248a2d0ac211f410c8699148e1a341ab834d146e3f9c04980a30142286c47982f1054619043bb87b104261adc0b48fce946f1a5c34e8a4304321a6452389d3135f169c62b4777805e1a5c34e8a430d3629142248a2d0ac211f434c8a470d1a3fbc7f885a51086011451744798d2e1a74521869b148a112451685611f2e311a224c6970d3a290c2248a2f0d32291c2d28ff888930d7434b869d14861a6c5228feb135e158c1538ad10d32291c346852b06b20d4c51b8479099219043d886b70eee3fe42d389d31f4a210c011889101ce024c2244ff98432315a7f5c2191fd6315a7f8c6990d2e291c17b84d10d3a290c211824b02be1a6c522868d06b219043d887b30d6e1ae437d86d90f06045403f851501d204dc029815312a53fae34b869d14861a6452385a713a63fac34d8a450d1a14ac292835906a60d341ae8a3708f213247cc855f0c821ec435b87770892024c073889101323fc27ccc52f0a560d5c1a98f989fef006c0e24feb8d2e1a745218699148e169c4e9869b148a14ac1a982a705520a8c4d7889114363f4c00b8f6e84333fac10c853d188d3fd612584230c1d3fce17886689fe323cc023812a9fdf0bdc26886410cd23fb63d88fe98f8a1f0a7d2c52f06b20d5c0228090888f11e42648641088e3e943d8421984323fac623869b0d3a160c4f6c54b18dd1a863b1818c84331a5c7f7869d0d323fa42e783531fda1a5c34d8a45145a11f434e8a43083e3fac2d1868d06ae0d141518c470c8216042a785490f662f3c63186b90f46183c10c824b13da1a844214fef9fd23fbc2b8853a9fdf3fac6234fed9f0a286a7f5c6970d3a290c34d8a450ac228b42b189af0abe3fa4297852b06ae0d4c7cac543038a3e541ce46f18d821bc27f4c58f18e9180e26881168c03180c29c86009fcf14ac1ac835301cd3f961a6834500420b727f1cbe718a608745e34fe1981a0f846354fdf8d3a1a642c685cc8f7b15442fd46c58f7a1b1279bc6990d2e195c25a80208e371c6c79b83729fbb0d5c1a2801b002a08da7edc357068a005c00882369fb3163c6354fd78d3a1a642c985cc9fab15ec3264fd384aa05dc0de48dd9fa60bac17388dc9fa7235417a89049f6b147434b8fb482a70d1428e81528b8f171c29d4fd18a7e0daa7e7c73d04e51d0e3a186789f231a6c7c84fcd8a8e06027e5c5410301219602c805710c93f26126820e92d3109c27b8b4112d214cc1d48fc789160daa7e2c19303793f0e28e851f06b515de2b885770a75186e34e861a9683134c26a836a967f2d0459f835a9f830ea42064fbf90d6) (ReplayFast.packedGroup 6 0x111e34c869700861a6c295851d06ae0d142ec85df142608f42238199002e006c4558a471eda2242490c52f0a3a0dec20949138496108c03f49078d361a5c2a5862e912311d444848df8c662242465c69d0d3614bc28e8411081a15241bd85808ba7010c34c86970a5e14ac1ab8353038e0e744e485d314d522a60f38baa91231a6434b889115211c063c48700912302cc5bc48538b3e14ea421c609178d1dae3b58921120e03c4465476b8ed6259c0768a5a90632e7c1648bf2900f03c45cf47b39e9e183a3b5c0ef01d62632139c5530bf502460488807007620c2048c035006e237a021c04316021a5c34e852f06ae0d64021809110a62b4403b8b3300260044139474786a60d141498559052d1cf617b84d10cca3fb431e471f8a821c0e2a5853a8dd7151c1b546db8a8e0da2361c15d09a2025c39e46bb8f4e1c7a20fc69b0d2e18c21f4c7b50dd50ef63a3833a808b14fc2c040438d2e1a740218151002a0044009806700d2283c5428601077a2d945af8b711e020f845b3859f03b601141d943bd8d2e1a74021884311520544032898f002600441a98345136d0546297835906ae023a0a0c69d0d2e14bc7da860080870ef434b869d10a6210c454852f06ae0d4c20f804314d20094210814102a219040e28193032e3ed41f446418d3a1a6c34b835706a615242c085370a823f142fe4151954e2af434e86970a5e14742098acd07d62a120a0c69d0d360d5c1a980110026112455681bd12e615042a5858080870ef40a886970d3a214c021869b152a210c45482a909020574346852506b20d4c1a68f990abe1aec02980130e062a1420c876b141e01ac4c784f10db60ccc12189e51fa6288404b864112461ebc09386c301d2050236dc6970d3a210c454815d005e1b6a3b5c6970d3a210c454815d005e08fc36dc6db00fd1c0e35d8053077a3e642af86970d3a210c454885302a21a6c54a82a909020574017868d00da01bc4c78a0f062e08fc36d807f00fa143406581430e061b0c3d786408db71a5c34d869d152a0aa4240868d1f5e1b6235dc6970d3a210c4548853077a107c2978f990ae214741ab8353068a22441f4840d1f6a0f2c0c98237009a07dc0de43e9877a1a5c34e88530d362a5442188a9090205740178699152e1a3454286fb141e180402c823f165e2c6c03f83e907c21b6c58f86bb07961e1402084cd0a291bee34e869706ae0d140c98237047a1ae62cc85fa883f1a7434b869b0a3a0d641ab8353068a006400a801b02aa07140de898f0a9a15043b58581151e0dec0588a8500ae2c221dec6970d3a214c42188a902ba00bc4e38023048e107c1de86b90db2020c03e841900a62a141bd8890877b008c34b869b0d3a2a54154848102ba1a34297852b0dd61ecc06c80ad0df60ef41ce46fb8d3a1a5c28e8359068a0dec00a8a85154e055402b898e877b157c31f415196aa010e34b869d10861a6454b815109a2132426689231516010402183bd10a51af60ae80db01061ade37587b50db10ef634b869d11520d74534802515a1054634b869b0d3a2a5442188a90552120434683bd1226005400989af0abe18fc04986970d361a7454a884311520aa4240815d005e1a6454b851d06b20d4c1a287b10f721adc35e86fb0dde1cf406b8923023205444c789b7815e0a4c05049af8a5e14ac1ab8353038a0e7420f49738d3a1a5c295851d06a60d1423a829b151e02cc0504913877a1a5c34e8843115214ac28e8359068a05544c78b7501622a3c3b5847108a2210c0538119173204bc599476b8d3a1a5c297835906ae0e041be8a85011e29a4429802500ae2a9a1dec0930d2e1a6c34e8a95108622a4154848102ba00bc34c8a970d1a14bc28e8359015a004400c80d70dd21bac35b86b90df61dac3c1873d124604640a9898f1122145427584f115262a1420683a9073e0ef402048918d2e1a74297835706b2023c429851d08321074542804107961032421c843112122661108bca91230d5c1a9834d068a3e2a421c6970d3602fc060863318dd1f460ad80ed09d63eac08a47c38f121bba3dbcbb917b60874601477b80262c9a2e9c5650ba51dde60e83e1180d1d165fe8c1307c2310a39fc01304711cf617b811684e70d4c1a28b75179e0a4c139472f8dbe1dfa390c5150e271bac3da87828dfb1aec36d46c18d821dea0a0c70302811b7e3e887028daf02f47b746699e3e0e8a301c54306d511b634d869708da18ba2e9c027158d162628a86411f5a1e0a223c35706a60d341a280171f15107e34e869b08f21a5c54a88a9138e29a42b38029158d01d63898bd280831a5c34c8a7b00ea157c020869b14f21a341a9834d04f6287c1518baf04de2d5461a844708a229ca139c28b014107be36086de80eb07bc02085d300ea1a5c1a6835704261a6c53c869d14ee09cc4db8563175614bc1ac841f0232012c2c48bc503462b1a20fc69b0d2e29e434e8a7704e626dc2b1841f178a0084627441f8d361a5c53c869d14ee09cc4db8563171e14741ac8345002e004c5b68151164e04bc4b941ef8d361a5c53c869d14ee09cc4db856300822eac1a9834d169e09e40f74273808209161ab8353038d07be1378a1e80eb174c34b869b14f21a6453d869d14ee276c2d38c3f0ac2158c52e8f99136d01062e986970d3629e434c8a7b0d3a29dc02089b70ac6))) (q (ReplayFast.packedGroup 6 0x299c2b189b48143028429c86990d2e1d942ab89fd13921d9605085390d321a5c4d786590cae0b5c24b802116262e0c50385510a9626dc3b284b117811d965e28bcb17720b0429c85350d3a1a64297851d08162ef41f083a70ec21d943df879b0f2e1bdc07c812d13b608540e885e30b9e210a503c6970a721a644fec65905ae00845e949f78f321d4a4b9c69d0d2e25ca4edc5390a6a076c0398fa506cd1e663d68798935f2cec63b8c3d0a961a6c34b8449136e27f43198469135d266e34e869b133526be5eb8c4f135e26b24dec18f0d5f000435787189377002c0b849af85162df23a3ca871406177454040a19376028458b8013002a1a5c29c86990cae0d5c1a28353069a3de401084b717be14bc28e8bdb17e2154411c89bd17d502861ab8345014215642a882390aae152c34b85390d3226ec32c82c10cae1a6c295851d069a0b6425b84b5135e00443a384710c6526be297851d08161a745898b27165e2c6c58f821d07c226bc50049bf8d3a26fa050c0a10d2e14e434c89bb0cae19641a6834505b212d40098b22814326ec4fb80150a721a5c34c86590cae276c5038357068a08e434e852f0a3a0d4c1a6829505b212dc205801100ea028459e89e711de3082503cbcb1e6e30c24ffc3db042a18024edc5530a921a5c29c86990cae19641a9834d068a0a5416c84b5136e112461489db135927de29c89bb16263cdc59149bb93762fca4dfc9bf0e5a29924ccc69d0d3626624f5c5630aca27da4cdca0b1336159c4fa49e58966110a4e4c55718ed26ee4dd8013167526ee1a289c913760d5c11c8c6b16762f5c4f28c7713fa152c627869d13fe27ac145801116f927fe29c85350d3a1a643048ac918b927f60088746933328244cc8563140d27ce2f0869d0d2e29442ee8a5293df0dd44f6c0010ea21efc35149ad8d3a1a6c4d68a411452158c51549db802201d24d6c69d0d3626ac4d68561134926ee4dd8bf2937b102c1f0801116c61a743a3828b01422cf44f349bb984a272463b89ed06ae0d144e48559047214bc28e85570816152c4db89da936726ec4de8561136527b62ac89e598d608745eb49af8c1226bc59549db989e3f844e9c69d0d36280c500856113e5273e3df8796939b3ce40c749c18ac227024e4c55118ed271e22c8374936f14bc295839c935f14e429a869d0d3217342e783b903c22e424c8cc5307c22ffa4a1c53506cd20ee2ed883b00ae250a4bec9cf0bb62732403c69713c614bc1cf852507b21a744ec89df139a17744c842df86ae014c1a2823b069a0b7c403897d13de0884635497d87ce31aa403c39f0a4a147425f835900a6054c635822107ce25f440389fe93232bf41dd8c52931f3d140e645e18bc2177c0214837906e212c02d8812931b015c02c894092fb1a7434b897d12f2177449f404180821a7434c8a6d0bb627642d38a6e924314e4297851d1242154c206497393e6298c2ee8a5e92cf24f44244923825e1b4603180011e4e1b42490c69d0d2e0d5c1a286010bf6155411b4437886e097c0474907884a3f0246fc42d09aa14ca306c6950c1922ae26e866a8257058c095485583a23f22397c2f70ccd1c4e2a183668e0f145c28d83d88ddf121427e84270a651b0628a872f028504fe09f849b0d821c1a35cc15f006a133c08b468d8552120428a871301ad111e621821d1789039634686970d320d641a98447002214ac07288ab00261ae4320853f0d3a1a6c1a286ef050a0a6c2a585830b02241c0cf838908b2215446f871b16be032c55b48df96ca032c55e4855968a2d2438dc71b03191a36049868c8ddf1a5c34c835906a6111c008852b01ca22ac35c86410d36291c46f869b0d2e14ac28e84750a9618c2346c6970d320d641a98447002214ac07288ab00261ae4320855f0d362a6428e83450526291c34680b3152211c423a854b0e111a3624082a902ba1a3406b86ef0f121ee431f46b98d321a5c34d8a99008614bc29586b910aa1ae422386990d2e0d64297852b06ae0d4c0098011158e0e740e280e514d6272401488aa90ab15841ce8a6a8df70d941b4854307b11ae600a84468c831a7434d854d008b0e4c02242a7854e06ba2e9c5571e3915c61e5804a888f010c34c86970d362a642238a6b0ac20d64297852b0a3a0d5c1a98345011e21542e9801b003203940aa88ab132200945538ac700aa15c411e8a128ba7010c34c86970d362a642238a6b0ac214bc28e8641164e2ff42e98c13081a0f8c54446418d2e1a64297835706b2023c42a84470d3a1a6c28e834508f215c42098641032608f2320c6990d2e2a240218a130bbe1bea2e9c6970d3214bc1ab8359011e2154021869b1532111c5358561164e2b1c2e980770a8e0d9c1e58af88ae31a7434d864108f1111e34e86990d2e14bc295851d02a2215422383db06f61034490839d0a923ed410a81510d3a1a6c297852b06ae0d4c1a2839d0a7e160c0c981bd046e15c435c89231e622adc03b8ae492472af403b8aec8d7307dc1e5804c8ae32c6c7988b12888f1a5c34c815110aa1a74297852b06ae0d1454484470ae2006400b839d0df608f47ed85490d711bee34c869715121a74509860100b22cba2b8c6990d2e2a24223815110aa1a741ac852b0a3a0d4c1a280e502aa22ac4c88057154e2cbc011860113923e642b886fa91231ea436ec7890db9) (q (ReplayFast.packedGroup 6 0x1405c86e70d550b3e16789f293fb10c404749f385aa0d6a4eec27703051ec63d88fe90cc9276e1ea836a9393001435849bf80ee00f24dbc1e7136706ac432c00702e11c36136870d02e92026184866e8fa301dc00186a70d9600f23e2c2fb041d1efe3c387d68b6307a41dd85b08f6f0e8c3dac3890f5b0ee41b347a78d463c2c1b947758eea0fba3cdc11902091e2e1dd83a28f130f8c1ba473d8c1605662c5877e827f056409f42df83920b7a346c6910e7905760ae868c8f0b1a447f74783898e1f423c0c5d910111df64328fbe8c6f010c7984197832e18da397c6910e5d1d763498ff28e9f054c3db463f8d363f520adc6930c7d04560ad8114822f056c08b46778d1e19da339c68f0ce519d6347867480fb057c03e463d8d2618f2041c15f010501fe0af807e8c1f1a5430740db82ba036a06bc15d01ad03560ae80d481b3057406c46658d221992333c6910ccd182e34a860a801f1d3c00747338e9e1cca3a0c7890eb91c163c487048d671d0435946f98efa1be2366c77d0d991db63d3876c8eb31ed43ac47798f8a1de237bc79b0ded1b8e3cd86e28d971eb436546c78f7e1b1a28ac78b0a291dfe3c285148e971e0c28a47498f02145235fc77f0a290cee3a5833a8d3f1d2419d400f8d7e003a000c69f00011ace35980008d471a8c00049af8d3a010c34b85fa8103057c040414382b2050a4cec59b0ab5241e27b890691571a64455485585f62152489c15f122523ce34a8ff48283010c0a0446d808611b23a8c2b31f09022e0b3808a811f059c047412782c6049a092c163024904a60b1812882ab05840aa46198d3a186230bc69d0c2d185634e861484931a5412440e782ca039a071c16501c51d362c88f188cdf1a64337464d8d361932345c6970d15192e34d864a8c931a6c32446478d36191a0a7c161029d1a2634b86888d0f1a5c343466d8d3219b2335c6990cd510de0b38436883f010c20f471d860e3e9a385c15317b51c262aa88f28de71ed438e465d867614547d8874c882b0cec3a7874c881f105428d840e85233c2c3854153980e054c2ce8c7482a70a44637869b0d2e010c317846908b2054c34c8c750da6195c38482c105ae125c25880130cba20241ba87510f7e1d841d38c1c8cbb2dc45ca8b2f0f2e04bc1ba80f90ea21efc379429198de1974021869b0d2e14ac28e86310c5e11c41488bc0932f010c34d86970c5d24862c981fd03b920263cb83e1163d1aae35580008cbb197429b81850086248440487091879248632e8537139230e240cc2d703bd19760c2865d00861c2431b869b0d2e18c4063862e901300843d2c2d70da71a6434b86588cbb0d642ce8c7682a7010c479865d02a6065e021870882a7054c0cb455b8d321a5c4ce4197808623cc5e0415382a6010c29786970d3a16642fd851d0bfa08cc206855b181a166434b80430d3a17ec2fe81970cb918de021869b0d2e14ac28e8353068a0a4c23886368cbb010c4798bd30b321e922adc6990d2e0b5c4d9865c86b3010c29d4153808623cc0a987091782008460680430d2e1a742cc85fd02a617ec0cbc21507b6010c34d86970c6218bc14284591399054e02188f317a6008463b40a18efa1b4a021c043032e028440483590abe054a050c5390142014c1a283570ab608f40ef815310320b5c5034819868a054c2a585390142014c1ab855b047a077c7f28bd28ab715240a9c449008702840298357068a010c0a9854f0aaa08ec404855b132e2654627455b82a615542a78043014220640a9855b0a3a14bc05080530aaa104c61a8539124227044cb8797107524861a683450086202416d81530ab6147429780a100a61554209883113e6318a40ccbe50442310a0a9c04302a60d64404cc350a721a6434b834d068a196432b84b505b10d665038a031789054e61a853902a6155c4e48bd282a70d5c1a280430142014c11b81530eca26542af89b682a702840298551124226fc63b408d818a041a021c0430a9e02342ac8c4a811b010c0cd8043132e0d6405080530a7230d4021855b0a3a14bc2aa841310761e5c4e0815307661a740ed8995011a016402d88191022159440449978ab6153c4db40438142014c1a28357008608f42a88bd30142014c1a283570086276c11e483b8d3a26bc41d85670ac6297a41dc69d0d362a042b28a60808730d405080530a721a7434d869706b2076c4ee85530a9a155c5e98c4b18ce088c4ca8379132e0f9c61083b3138202340a9883b0085277605080530a5e14744ee89fd17a615442a584131086265c5e249fd93ba14e40ef8c350142014c297851d1e6e3f944fe841313821e5c4cb8a03140f152c63b4a03986a14e479b8c4e93fb15242a88c4b136e26524eec9dd179d27ae0d4818c93bb276c0508223186a14e479b8c6a93b7154461a853913933cdc63b49c189660eda4dfcc350a7226d634c86970962195a4cfc4b105b9265e34e869b132e280c2b18a008087010c5088563133d26ce25b8020932b1a6c4ca49af8d3a1a6c4d9499d896e195a4cdc69d0d3229f453f85a713b9210e5dc83eb17951e5e4218797180526564cd89eb133a15844ca48998d3a1a6450085a714091d963b2821b04462faa3b2c89917691cb634d872d0ec9210e1f383eb17ed1cb634d89bf0e5a27023cbc3e3183102860508559166e004c0504765937e) (ReplayFast.packedGroup 6 0x2da40098b2314f604bc07c8f9b017511b629b846d02a626722adc5370ab526d629b89b518e92ba65068152959b12cc1da49d3825e02860e780a100c51d961e583b28bc30ee41d18761139e17844e98fba8bc314bc2e78357068a08ec28e8411069a178429f854717ca2eac10581e712f9178629783b906ae0d1411d851d0822010c34e869b0bc222641108be50c82160438583890e8d178629785cf07720d5c1a2823b0a3a10441a9834d12fa082c3b286b517ca19043ad870b0bc23de23b2c76504421d6c5f248078b9e14bc2928357069a083c1ec880711322b3457e822115d12b361dd81e900822faa3a3c3e30cd10d662af852f0a560e7460e8359052a2b343d68746959b301c34e852f0a3a102c6318a5f8c120f8452f4747980e1d1c1ed86688e8f010c34e86970bf6165463a43598b9e315a14acc75052a16541ac4295969214740a98357068a0a54297840b159a2d8c3a34acd9692300c1c58acc95a307dc0bf4ac18abe2dc441d49ab8eca2cba2b3c5cf0ace174c62c45678b9e30b214acb7515a215842b380430d361a5c1a98345052a2b0431842958abe1a741a98345052a006403a8b7113552df60218f8696eb006c568cc0707162b425b8c35706a63fda4ffc69d0d2e072c4ff83a696db05dc1054a8d8d321a5c5464b6b834a062a546c6570cb2125c1608a8c968b01bc20647a580062fea2e7cc6f0b9e2d140a946d382a6174c292851d09721e9425d45cf8b9e2dac3698c7496d71a6434b834d068a0b6c16c8657096a30d22e7c5cf06ae0d142c68b6296cf163429d46b58d6a0e8a5b2c357068a2d8e39f823a96ab164c29d497392e6182a4cec34d068a1b4c4ce82d8969f0d5c1a28015003608f22e7c5cf169331bc5a2c5d318692c7e0d2818c95e3088c0c54aed8b2607f40ed4ac188da0a4a506ca0d18ed2aee7f4874893bf3c3c395474793be1a7434d86970e8d28362e98c3c93c7176c506488d911a02c44a849d397da0884599477b803606f22e7c0430ef614f429d85cf163e3f623a6c6af031917860a987971581173e3bd853d0d3a010c34d858107121d342978b1f0a3a102c0a9869906ae0d344e989e30b9e1d6c104847d12fa0ee42f089d187c219a22f0c70b174a079457645cf8ef614f434e80430d3616044f189d30b06067c1c48b1f02a6173c2f089d115e208741b88abb15d21d5c00186b295e31a7434c83710ea60e141d183b90b9a163c5eb49d18bc22c7c3bd853d0d3a010c34d8583033e274c2e7863713a22f5a2f0cb1f13a61d3c4e88c0c8b9f1a7434c85e107c21c2c5dc818b0e2a1c9c0e581e10b9e163c7f04ad987ce0f8458d4ac18eca18da508c221043a2c4a4f1c69b0d3a010c3bd853d0b06278c34e869906ae0d4c0de83d7040e11f24f1c69b0d3a010c3bd853d0b061a641eb85cd0b1e010c34d8697032a18c463b49d3869a054c3a6877b13c60d5c50882090d3a14f434c83d713a61732508c74d0ef6278c5d3815317be1a742978b1f0a3a102c34c847d12fa07941eb8af092fb1a7434b897c93c7054c5ef869b0d3a010c29e8583033e1a643ad8bbd158208740c587190e2a1c9c4f1847d07ae2bc4505c0030d61278e0f081ca8ef7010c2a1853b0e9a1dec4e9c58f184925ce2c587d48ef71dec58f8a0b18d51dee3a6852f163e1474205852b0ef60e744b949d18a86054c4e88bec8ef7150c3a6852f163e147420581530712278c1f0877b13a62f944e88c4e8ef72c7c0a98a1117ca111c110877a9423278c1c58ad91417150c0218f7c93c7150c0218f7d1819274634e86990b1e17342e783b903c227440e549df8bc21a7434d86971416176c50849d18d321a5c3958767074a125c32b497d93be25f44e849df8bc21a7434b89df0bba278a4fcc591079e0eca4fac9950bc220ea4b9c69d0d2e25cc2f089f50bb627e2224c01308911d362a1874c967b151429d4ac7959a310c0d48bca956f2cf456381a5156d2cf60d181ab17892c7e021869d0d2e16342fe4b098b220eca580c2f709a21f2c3334af9824a04a418180a895eb0bf40944ae589a612fa564c307041d2af62458483070d2ab625a844093db27b41b84a998712161254bc3e107452a56281840a95272db45b5835a95233fa47de4a8f8f320e1439383e7044216a40e54a8b97f60732544c10b007e1b2c3534a878a9214ea542c4b50885280e0f08a0295031aac37b80f494ff0c04126835a94fb2bd4579835a94f72e345c5835a94f32fec0e54a77885e186a53ac2590c2d29ce0f4803c8d6b1ad43b445a9874616a42f14a71892e110a537c7390d5529b6220843f08b62942535cf1502e129a6330865705fe19ba533c3050cdd1ede1588648853b0f8c3db4299853a0cfc14c47b78f6e0dc209fc4eb027d299629f839306cd298e227844094c3114421f844106ca116c1c78a5094bb125c22c844294b70aec3244a5387120d9a528c49f095214ca526c65f0cde0cf43454a478d4a2192522c0850091290e00286aa948318242b44a378202058c08e85328143028439546b58d6a072a432c1a310c928be11081ca945b10941b34a2b800e1ac2382c705067528a624b83a69443086c0c74a1f9e0e072a50dc53f1f2e0d9c24184db0a65285629f853a942700243584a0f83ce05d2504c21b0395281e1c583729407067c0bf49f387c63c841d140b98196)))) (q (q (ReplayFast.packedGroup 6 0x2de456a80b5035224aa010c69d0d2e072403a80e51fba005401080c70c020e044cb8bd304362cda010c0e503923f7403a835706a600843208bc5038a065c22c899717a5008601081e103961c9478180e503923f7403a835706a609140e28c47032e11640c5899705bf06a456a4245804207840e587251e060104021869d0d36111a072c075004207240208357068a0d640728245042a08e403789af0b2a0b7a223c583033e062a16fc1e103961c9478180430d361a5c16f8bc5031e0a1438442df83c2072c3928f030082010c34e869b0b06067c0c58bd6848b0394020835900ea00840f080430d3a1a5c22482450bfa18042ca806d05be1d4c606804100861a7434d84470b0211be1c48370888f010c34d869706ea286462542df839200840f08c1d0e4e0e140e689ff0582125c0838830848b112460e804106b20914021869d0d361a6434b852f0a3a102c16f84470e9e160c2c0819f071211bc1b887530e4e0e140e683a70582125c32d8bd688df087449242df8d3a1a6416f8a04889301041ac8c1d00861a7434d869707b618043a285830b02067c1c4844917721d3c7a0444987c225f2122c5cf0d3a1a5c61f8bff048a0f6c3008990848b010434e80430b9e2f1c0e486970c6e3f8c2fe859518b9039603a802103c230740e480410b9e010c34e869b0a5e14741ab8345046e10340a080c703961c943958f0b1e061d9c12285830b02067c1c4883b01ca2b6416f837117fd0b7e35a85a5140109160208359183a2ff414e8b2680eb07241a683570b9e008410581e1183a0104297852b0036004c3ad835917fa0e7459383e300ea08543d686b480eb01041ac8bfd183a2c9c1f185cf187e14bc295839d0282310c2f08366804301042e7852f0a3a091403a802100360d6420682df02fe1d6c0c98b27187e05043cb8c430442226216fc0410042006c1ac8017048a010c34e869b0d2e14ac28e88a90b06065416f863108e90b7e34d86970c661122010c2450042116416f89970893173c4da42df86ae01041a9817f103601040bf81c900ea0d5c1a28237048a173c297851d06a610340a080c7038a0b7c5ff8b1b0f2e226216fc02108b2010c34d86970c5e010403a81c906ae0d1411b8141018e2f4c63387810c6d06f64cb8c4a8043008403a824500820b7c1ac81bc85bf07241ab8345046e1a7434b80190ef606f40cb80c70c020e047d0872c832f26541be8998818f072450889aa80430d5c020835302fe206c0e4807506ae0d1411b81410a5e1474206804102fe010c34d869706a6071401080c70c5e07241ab8345046e050460e8c67043a23ba063c5cf178e2c4c421899a804314ac0208075003a060c28e80c1018e11bc0e48357068a08dc0a0852f0a3a103460e80410b9e14941a9834d04fa11441b580a707b204640cb8021178e2c4c5e588430bc1065e16f8b3a818f031c20f4075848a0104021869d0d3614ac28e8013002a00441ac81bd02fe067c22485d70b020e2403a819708e901d64cb8bd3181201d438d41bd8082010c34e869b06ae0d4c45481bd0b0523be020869d0d2e2f4c604863707b6180447745d788b2265c61c804103060d4c1a689e0848b091400a80410bae00440098183032e14ac28e8353069a11d461c89e1887e264e228827c92fb2f2c492c9250e360a1420f8c66924b11644cb8c669077062c5e542458082175c0bf835706a6091400d881b8c8207122ebc1c90082010c34e869b0bae206c1228b0f00363f743bd8ba31566160c10d8bab0352264a40dc04100861a7434d835706a6004c00a8359037a160c5d545d78082010c34e869b06ae0d4c40d8013002a0d640de85d69037072402080430d3a1a6c297851d06ae0d14122801b00323f743bd8155011e160c55b89251036264c02a8b13154e20664328777800e3c52122c1c90082010c34e869b0d2e0d5c1a28359048a050411b81930332160c384c631189509161228c628acf167440c446d94b203ac48f404188da14dc34b86990cb22ba4020446d8082054c50682d70acd010629b869d0d2e010c02085fd0bf611b4297851d1fba2d12369c45706c9159e34b86990a6e19641a6834505b2149434b86990a6e195c236851d0976008432c82c1092e1a7402180410bfa08542fd83db0e1208cc5c18b131e6a3ccc5af42458a5e14741ab8345082208ec4be40418a7e151c122804086bf3e7433b404188da307402085670a8e14dc34c8697175e31d432b8659092e0b041af8bed03ce277c0e6435f8d2e1a6429b865708da1b4c637404180820054631835f07ce2cca2d5cb4f13e90d7e2368c1c8083318c020846d0eed01062a3834d06ae173c0a9820b08da14bc28e840b0ace318c34e86990082278454186090a7e2a32020c547069a0d5c2e78153041611b4297851d0816159c6318a7b0b5601041af853f10762a364548be494f7151c1a683570b9e054c105846d0a5e14742058c6316ca25f22b3c5cf08da318c29b8c150ace054c4c88be714f62a3462e4a7b8b9e2f9c1108fe300262caa4f1c119009d1dee1ab83530ef522a62e788a9187d26d662c81e717610396072869d0d32278c502455b823202aa236c6970d3214dc2368657136a30f2236c46d136a30e2236c9b5187a1a6c02186970c6218bc22c8497136a14dc34c86590ab60b042368345050a0d5c1a9834d0526) (q (ReplayFast.packedGroup 6 0x50e057829f0e0a050a14ac29512c92d2619485f7047a15643454b45849a084a5a1c4d90d352cee0f2817081cf13d423840a3856a028c24780e6966f08842f140fb81f62cce26c8128965f167c1d94b2b856e1932593c3c907692c8e2cc823303bd2c6e2c78660962f0ed421283b6962713541ec4b0f8a8e11441b54b0987ce3cf257ec23104520a02477c3cb076107f60fe8aed07ae019c02645938b2615144774ae98b3629a256cc39106d11c2e212852b08861c2c2204ad58b2e0eda568c5e109ee0ed251fc54b142928ee2a683930a7e16124ddc1b50b0926160f589ba8f7b19ec3de49838aaa08bc2ff473f82ce05841aa83430e7e01ca450c16102ca28ec4c180af1141228e0b08165147e261405788a2958f05840b2886b016625d2560cac30716309a237c75508dd1d8e3b1817094fb0d441a58355068629f42598ae0956f059c0b180489567039459c4aa781ca1dea551c465087d2a361458bb6950f0d441aa81c695070fa41de4a7f85ee199253dc6c50001269604b826a9257008c551487782c2059449580af10ed20fe0b38165134a2224011883e8423081c0c1407589a613d403a420d841a0d241084a6d8a7a2a1a530c3e313dd294612584230c191ade154848101b21adc0404a4780aa0c5c0a1424f855a093c0c881c4946f0aa431e4a358a0e0552519c3cb128522ae26c84bc83ff07fc1018280860b0c144554a1b8ab214ea50cc597080a0eca508c4870c8d283621a808e93ff10ac27b841293eb0f3c103804c936b07c44da49e183ba077c0fa81f1045a0a024dcc1b50a820adc0c049b583ea153c0da854103a2067418e818105560a0244cc5411131237e0fb88de935f10a43a781db03e207e430d49ad85620a024d5c5411347152c7c348df83b6077429788de933b0ca419181de9337124424686da924b151c2cf82b3030605fc0ee82f9124926662cf899193220eca4cbc5fb132b1814129861a9323151c37583b506ce122c27b84d3084e0b821a6c4f5069925f630485ac91bf07dc56888cb11be060a4b4c21503b523be0ee81db02fe060c15982f911dd237e17c88de926f16640ed493185ae0412492c59f0f5a076c477c31f11bf093c14048d789c204aa466c4df02550ace0c182b302fd232e0fb8ad10566060a454c4330c31173e13b85ce913705fc1808180913306d40bf48738b2607d40ee486d83ea3d1c181818290c718c431c84870c99140e281868890b7032c01644fd89fa110a421c4b1088520ee113825903b520c62cc85550c09179e32985e6869b12141a6482787ce0e9a410c2b10c99206e16681dc900f0f1c1c882e08ff714040aa472d8b3208bc2aa87fb0e5a0c8400b81548e5b166439647fb8a0a141c30247ad8b3e07723cbc1b50a9e161a3c6cb8102162d0a3c0c16702c6012a3bdc2db01fd1d6e0d1818b148e1c421bac16102ca3c2c7818375031a02cc05a88628ea7059c0b0816511361fa402b886c8e9f10a42f782530c311d163aa878c8e5b08bc0ef470b89061c2627e82e08ddf154433d862e8d3b0a2c3a6469b860e049a311c2b10f6e193431184468d33120c21d84728d2f11a421f42bb85763e42320c4d10c6f3fa433342a3854618f22f3c4ff064a18ac34345e187922c222e9c5d3006a00ec41345d391ae00dc3fd456d8ba6175c29d856d0bd218622ebc5b50bce185a2e9c5bf0aea186a2e7c11f0149125624a864c813321cc4d18099119916ae25883b48a670f5c1b3452f83b60c7c0ee452b89aa136c2204525809e012c12b808e82431484090844f889e147605580a7056a3dba224c6110ba1111e2c78f808043008453f441f804229821adc02114350d660108a3686af0084536435380422942167c021059d0d3601088de868b008437742e3804225a2170c0210a650a06010835a84ff0b8419e82e280830a041a3827e804300840208c748043008463a859b13390b7e236898a852b03b448241bd89e60c6c3e7419786363d4a0a9c65501fd054645a80b110b50506488897101d6292a072c4b5020101060208b7c818f22bc49b80ef126101d621d84ba8087167416b81dc8043307402085cf00861a7434d835706a60d341a2802100ea031c0a983590e162f9c7bc8be50026160c3ad88cb02a22c5c0c9820b07c605044038beb0bc20132063c07500420104021869d0d360d5c1a9834d068a006c7bc8197132e0e041be8581178a0a5407280c6832f01d400d8bd280eb01d432080410d3a010c34d80750b020e242c1819f0042054c3858bf1132e107c22c82850e3501d6010804100ea054c1ac8be480eb06140108c1d0a5e14741ab8353068a006400a8155011e071403a837b06fa265c0de8197166d091649389a9016221d20cbc997032e0b7c49689b900ae20820cbc353068a061414d852b1ede065c5bc80b501662b540d48862832f1a7434d81971466269c2b18a34832f0f9c5f88c6701cb16644d7407580ea174c614818500ea265c1c08357002a0104021869d0d2e0d1414a853b018e18042cc8236818f2b041ab8353038a005428e8345003205545a785ab132a2b1c597805b125501d600a8021183a010402180750702311c560853b17e22cdc2cc83e718cd01d61ab8353030a071400a851d068a00640aa80210082010c2978387082201d47b38be480eb0d4c1a281850536010414a872d135a) (ReplayFast.packedGroup 6 0x17640b3816301da1fe447080550846092c34a84eb10ba055c240846d0f0e1afc28a87370f521b7c0f782250c1a291c0408563015e063400f86ae877b043c07681630a3e0d2c293834307790a9e0de810f01da147c0b1834b0a4e0d0c15383bd8d1213c45bc83bd021e217424082a902ce058c07687f90846092c34a81bd09d6055c1a5852706aa2d7c32e8563119e19bc14a865f11ba0bc42ce8b6d11d113c60b180ed10ba05840b286210c3e23b406480af16e50a9e0b3816301da1fe4211869509d621740ab85d90bf223e402b846d054e2de4310861f11da23f405784770d810a9e24082a688db058c1a58527077b13143378904854f059c0b187f90846092c34a852d02ae14c43c386bf0f521dcc30683ef0abe15841b6839d11e906f60b38163021e03b43fc885d02c20ccc18d813502620c5c18a876b11c223b42eb862112022de421186b70046007c35888cf0e322e640c88189172a2f542f9867b1745043e0b08163054e257c0878a55037a0c6c18b876b0bae27c20dec163054e23fc0b0895f0a620d540878a550c2e2e6423682f709a217640b28893037a295c24082a90a22059c4228157077a1dac2798f530fae1f643c38415083208fc52785ef13e10ef629883550c2e059c422816112be055c2eb85eb13e2293c11f84f1083219720cbc4f3032d04e63d8815a821f05941538893037a295c288816311fe059c422816112be055c1a5852702ba1c1206bc1390846092c32e833b021e044c36e87c3122604bc06b4139849604e20aec24b09020aa417b815d027304e409b813306761b743e18b7082bb0bdc268842304961204154865d0a2a04d409881ef1226042c0ae41bd8a220a9c0b2889302c623fc0b3884502c2257c29681570696149c1de82a5053e26c45118b4f0c4229543b584230cde0aec2368a4909a211fc0de4511854e05844af81630696149c3488704877b0a9c48f891d0a220594449816311fe059c422816112be14b41a881570696149c1aa833b1f7a0ef436e86631fd21bcc52486bb1362008c337864d08da157c2bc84d10e5e06bc52a81690846169c04189d5005e084a35dc2a7123e247428886ba923f05844af816306360c543b58621144524760b182a711fe05844af834b0a4e0bdc382c66f08d91aee0b2889302c623fc0b388450a5a055c19d866305762922331c7c30dba11fc541451182ce2114123824b13622d3c52a42a782ce05840ab816316c6198c07582e9102e0a9c285851108ee11fc240898112da262433a861f0ed61aec3768415048e092c4978b83130d1bb62968161054a0aec49746bb8fb219da30fc52d06a2187c324467582c2058c1868313129e13be310876a854f058433180eb02ce205c1748b6306a2055c0b1834b09de24bc0118247054a24743b58705130e1a542118675061a253c31089890ac61aec35e80830126025c36c89470de60a9c0b482828d770a94123802302c2058c1a58355005e00cc08580c701b6084c37681690d760a9a33ac2a5048e008c19d86750dba247a382c16702c2205c0ab853106aa185c2f585d712ee01cc4a08419131a0c3c54e8704923b2d8c152816702c203ac40b824700460ba40ab853106aa1a3c1898675082a0cec08587d90dba020c28684231ea6261c2ec861689df058433180eb02ce205c5b1815702c60d2c293891d09de0cc414f82a9129e26245a78987084618843b587b70c4a260427686770fae1e1c3378b648f6f14b43db46218a5a18843db44ef8cc603ac0b0816309de0c3c18683131282253c3b581911732262c5ca85f3173e2e8e28f83430cbe1a1a5cfc1610c421a344c44b958a3e0d541a18b9497330d2c293866e972b1a2411c8b8f8b3a197a2ebc53106aa17b430b44ef8cc603ac48e816702c2205c0ab8163069614c42938355171e090c11f824b018e25044c385d70c2e2e0c2ec85ef0bda25b44bb876b0cc21084277866d1ea62d943df4b8f8cc603ac0ab891d05d210543e6834b0a4e19bc33182e901d605845b2866513152e0e29883550afa186a541c025084228de06d891f8216020a48ec1610d2a1a4c4c38b4f131123ae2cd853a8cc7058c1a585270cc619bc48f46758046091c54180da8cc705840b188c30622059c4018b630a62198c1758b83123a0aa424086750cb628dc2af88eb048608fc12588db11ce246c2f68a7491d71204154869102ae23aa51bc2a90d22058c0b3880302ae14c41aa861b1236092c20a87bb090228da475c4150f76056a3d7cfad02b519d6348816302ce200c0b081570a6223ac2af815b0f5e1eec7ce8415048608fc12588db11ce246c53a85ed0bb219d43b548eb98b61a440b181671006055c29883550c36313448d824b0ac6169c20a88d111b61eec151875111d52e0e3318b630a5a0d445c1865b0c9a058c0b3880315ae0094011890d0afe23425c6c02315ad2e0e331851f06862e0c34586870b2a197a5c1c66302c2058c4618b6302ca188430f88f1019202bc5bd865f0b3a0b245b04b7d82ce0584407824b12c12de60b0816312c603b4481429582c2058c14a4b7582ce05844078423083225842f5895890bb05840b1816510ba03b44334b719226042c06b4b69923a03ac4c44b6581d613444c54b6382c2058c0b2886f01d621825afc6930b130aa42408588969f14c41aa857b0c351c1604086fd0d3d))) (q (q (ReplayFast.packedGroup 6 0x5840b18b688c1b16240b081631446252407688ec8be3043c2c7865f0cc2147c1a185c70ab2155434545c78b1e171a2edc58f14d9169e10a80728b4b152450a458982c2058c0818b968a23119422144f18b1a29b223dc40515a911b61aa8343046e155411d42a78a620d541a185e90c32153c11c42a38496182a150c24b08461cf20dec591079e0ed20d6cf290745043e0b181610206043c5cb413987ce088435a410f8a5a0d440b3816102ae058c1a5852702ca043c09c80f101de215c3f681ad118a1a541258423037a0a842ec82a30ed611b4189866d1ea623243ea8f9d098a162c35f860d0902157c32688c685470a842ec81bd02c6043c09c80f102ce058407787ed035a2314211869502ae0d2c29384f1054629443d482a70f0d0a8e087813901e203bc27882a1037a058c0b381610fda06b446284230d2a14b41a881570696149c2af847b0cf619b462d88c9098a169c3a580c71f5a19344638563054622b43a888b288f7157c23d816302c214b428f835106861a1c3258595118e158c28888ac854f1314153451186a20d54288447b82c6059c0b087ed0aa217dc2fa88b100e622f402c8b34854306f40b1810f027203c40b3816101de1fb40d688c508461a540b288570696149c33788c9098a0a843b5865b0626316c2d288bb077a11ec23f88bf0aff0d7445c43bd82ae1f3a150c163021e04e4078816101de0a844598527069619bc46482eb098a06f40b387ed035a2314211824b0d2a059442b851f02ae14c41aa83430d1213c432f87490efe166c2ce8fe90dfa199c2d285a71176031c1ec820b005e05dc041802311590a8609c8161021e03c407781630a4e0d2c33788c905d613140de81670fda06b4462842304961a540b2885702ae0a841de84f10e9619747d6830d054622d431088c689e3058c0b0816510ae11dc24088c10c3e231a1dec527069619bc32d8c72837b043c09c80f102c60584077851f0696149c1a184e509d2126427388c10ed622f42bf8163021e04e407780f102c20d2c29381bd05d60a9e33788c8837b04e408780f101de05840b184e90ed6139c45e85f911620c3c2ec816510ae1394460861f118e0aa40b387ed035a2314211824b0a5a055c2988f510abe158445c8377073906b6087813901de03c40b081630a620d5430b81ad09d2139c3b585eb117906b6087813901e203bc0de81ad02c2058c5cc88c905d6131434881570f0e1f2c33241bd82c205940b1885708fe120445c84f1118d06b609c8161021e03c407781630a620d5430b8b9911920bac34885d902ce1fb40b2885702ae143420c8421117a22e41de85ef09e21dac45888c7062608fc1548f9e8273043c0b3816102ae058c1a585310a4e0d5442e81bd116e203c15381ad16f20aa409c850d084610644b089590c2e0ef42f7866f0bb21dac49d8295063208fc17b8f9e8273043c42e81ad16f2120415482a702c2058c0de88b7098e059c40781570a620d5409c876b09d21e1c28a87d703de1bc42c486170bb23d4c1998a8302f225540118b8312511626087885d035a2de4240815702c2058c0de88b7098e0a9c09c876b09d21e1c3dc87d70552056c2c485d90ce516260b081bd021e21740b188b7035a2de424082a7098e055c09c876b09d225843c3834b0a4e19bc14a865b160218246344139821e21740d68b7909020aa4153816102c606f445b84c702ae04e43c387b90c7914467ae81c682f31bc40f78a368273043c0d68b7902c2058c0de834b0a4e0d54272849909ce25744ac83bd12c204e42c485f10bf217d4288866d18b6313414a85a703be158c063853b125205e410545d782c20ddc1ff89550ac23042288c34b0a4e14422c4c51f0696149c1a1857f8d161a242bf851f0a62102c2328c0e8aff166c288c66f0cbd04e62af81bd02c2043c42e81ad16f212041548163116e131c5cc829505ee04e21dec53106aa17ac30b41ad854e05840de810f02c614440d683bd09ca13a44ae861f0ed50a9e0b081bd0696149c34882a6835b05840de8163021e2174296835108f611dc23f895b12ba255430f876b0b1219342788b7d02c225842888167101e0d541a1855f0afe24a401182a501061b6436e86f30f5206b430681850bb217742ed893b12b201bc11e458982c2059c4078163116e00d41ae895689e314c41aa84f08a2305840b3880f0a620d54211842112c22554278c5790c350ef6087816102c606f445b84c702ae1e1c3e5810f02c2058c0de88b7098e05840b188b70696149c53f82a78cde25920dec34b0a4e19bc0de816702c6043c07687f9077a24042118161054e1dac34784eb10ba055c14a865b098a316c6348609189a13c42c48b7889e3059c0b187f915ae009401188f50afe233a0dec16702c6043c07687f9077a2404211824b02c20a9c3b5868f037a13ac42e852d06a2055c1a585270bb23d4c3ea87d70b1618342af846d0cda0a542628787090219345bc446d8b2a19821dec16102c60a9c3b581bd02ce043c07687f909d6217429883550c2e186c2ec855f17323d4c32d87d31f5a0ef45bc8b4f171a233a1dec2a90902056a153c16702c6043c07687f902c214c41aa82a71202185c2eb85eb11c201cc02a8b390cf62cd2153c1bd02c6043c076885d0a5a0d440b08165054e0ef42368b790c42187c47680c9015e2dec33d864888db) (ReplayFast.packedGroup 6 0x1624089876b012a23fc08785a30bb217bc0cb89730ce5044e0b181610b120b7c04b84cd028201f446181671006147c1a18143122a044c02a88e70bf22e542f88688822701f40b182df012e132448b81610b1213340a0850911fe0bac348809511860c440b2886102ce200c0ab81128287058c03e82df012e132448b81610b1213340a0850911fe0bac348809511860c440b2886102ce200c0ab80570227050c47886210c7a0aa434f86fd0102035e012835d1219025e16f816300fa23fc175869102c2230c188816510c2162408785a302ae199c3e087cd1f3a105414f82a911e218f4310876b09e619da04ac16300fa23fc0b088c30622059443081671006162408785a30a5a055c289850f083a108c0a086730b8a170416f88dd0cce1f3420a82a5053e0aa446888f10c7a15ec410407d8b12043c2d1816702c2025c5b180eb102e044c15380d706620c3c33a863d09020ba416f8b650e5e1f1c3e487cd07d21bf419a80db02f2036408580950832248c03e43358b12025c075816102ce205c5b18113054e035c198810f0b460ba45b282df0e5e1f2c331896d0f92162c1878941061a253c011892f049e157c2be88f30ce50ba62c4809716c603ac08982a701ae19d431e848102c2058c189876b061e2504186894f058e059c40b82e9021e168c28f81570a620cd4339842306f2031c2e585c912e200d426784770f521b743b7878700fe0efc1f28053073e25dc2fc841088ef059c0b088170846147c1aa83430c1e0a8c2b185d9125e0fb6344868b032218a47c3823886f3108c01981ed0e623ea436e87a10106183c011855f049e24ba19ac16102ce205c28f81630a620d541a185c10b7a17b42e1897100a21864344868b006a152c7c38ae6854f059c0b08589012e03ac40b810f02c61a543488673131617042e1897100a200d454d411382ce05842c4809701d6205c087851f02c60d0c121823f0496031c4a086730b6a170c089815d8bda197c344411382ce05842c4809701d6205c1258673021e058c12180c70b8a25c401a85c30b7e16d411f89410cb62c1449082a70a75035e0b08589012e03ac1748b6302ae058c06b850b08ee120423f89810c7a25b430f86ed1f721daa06bc1610b12025c0758b63021e168c0b180d7053e0aa44a7863d0c421dac08882df16ca1cbc3e08f9d0cee13b44c086250f6d0446087834b0a4e043658d866a81af059c0b08589012e03ac40b82e916c6055c0b1869f082a3ef419d876d0b161f34331896d021a035c088865d099e132c0a0835d12fd04462c4809701d605844b682e9021e168c28481130c1619cc088816702c2162404b80eb102e043c2d181630b861704063897100660f02089c50900a605842c4809701d6059c40b810f0b46147c0b18531068617641f689770822104c1cf859106ee0de44c084ed0ed61a2432f85c712e200d41df40d782ae025c1748fbd021a10543e6869f0dfa059c0b0858901d6205c08785a302c6035c03f8509006600d406381410b96044633382de821b059c0b08589012e03ac40b82e9021e168c0b1841d0846050433985c10c820b7a06bc69f0cba1bf4089807e812f059444983350c7a12043498111021a059c422816112be162408781570696149c04b8a5502ba092c21180d714b204d40988317062a19ac35b89f10c1a163c0118025136229242bb824e812f05844af8589021e147c0b1853106aa0d0c04b831b062e1dac4f885ed0c321a240adc68b022f152c223409782ca224c19a863d09021a4c088810d02ce211408785a302ae058c298835502b6157c30c8097082a045c3e689d500662bfc02885c105be1344333409782ca224c19a863d09021a4c0868167108a05844af8589021e168c0ab8163048608fc4ea89f1012e17142f682df14961dac2688667083a13cc55d415b8d26168c3c2815b14b21eec2e184150486275219ac111021a059c42281651126162408785a30a5a0d440ab891f153e19342af86c114aa18fc4d882ef80462b3a088c16511260aa431e829f0c1a0a944d88339021e14b41a8834b0a4e18fc3118a550cd6044416f4117812e0b7c2688167108a05844af810f0b46147c298811114aa1714525841d006a045c37e876d00fe0efc029805500ae0e7c4f88a4f0bde104208bc167108a043c04b82df022229542e28a4b006a04340b2889306a20d2c37f86b90d86024c13e8a1c82231344348810d02ce21140b2889302c2257c2c4810f0b4614b41a8815702c60574211863d0c9a247c2af88f30f521eac2c586dd082a19b414f89b10c1a0aec3108a490ed611fc279877e812f04340b3884502ca224c08785c30b9629545258035099e044437f811701260bbc04b8a1c85df0d441a5827c8223059c42284230496043c2d1851f0a621bf43b6858b12260efc305805307ce0e7c2ec8411149d04362c4810f066a0cdc179811105de043417b89d5143a29642e18a550dbe059c422842302ca224c08785a30a5a020c35e86dd09021ea431e860f0abe2caa36fc9d5021e16e450e8167108a0594449835106aa008c01289b1149205dc2bb81c68d83092c21187b28d77058c0b3880311fe162408782430496236c2e1867282b3108c0ac88f28ce705840b1891b01d6261a336c023054a020c08884148ccb16347b1463d8b1218f452b42df8b1205840b182de8c7b)) (q (ReplayFast.packedGroup 6 0x25e03c8589010603b40b180d9119e059c3fc807d10ba0aa4349810f02c2107420c842111ee23e447a85c50afa235404b82430ed60c6c05640d9821e162403c807d10ba0aa4240869301da058c0b387f902ae2174275810d01aa107447b85c1052a171446e8023048e168c056866702621f1c1f480d8821b058c26284c3052a170447b40d58046091c03dc07b0a2a07bc04040ad82ce058c3fc85a302ae143c20e88f70b8a170446e8295082a1f3433340838b12043c0b3816102c6203c45b8083021a1074211895712c217142e080c70cb600cc1eb8b0481070584041892902ce203c03e80790b12043c28f8343015a10742118b7512ae258434485b30b82197a056c85d02c2059c4078023048e058c45b84c70552120434985a30a3e055c1a58527068605e43e687ab0a2a139c3978959052a19ac04a8961012e17ac0ad40958ac623ca041c16102ce203c2c4810f02c614c41aa808316fa090c11f80c7127617144ab841d021a02542f68618810701e40b08163116e131c0b3880f00fa162442e82a909021a4c08785a302ae020c3b584e9015a255406a810d083a108c20c895712c225642e285c10e9e031c14a893b05e6199c18c8a90821b162403c816102c61dac27488b7098e01f442e84810d26043c2d181570696149c3c387cb0e5e043414a40d582c2059c40781570abe15f406a40ad804a10840bc8514810701e40b08163116e131c0b3880f00fa162442e82a909021a4c08785a302ae020c056855f012a03560ac8960812b147c1a18094815b05840b188b702ce203c29681570a620d5406a89610c32025c2ec8b750bda256435f851512761dcc0f786f100b20fbc541836d015903562d1851f06a2055c1aa83430542176434586890b1e07140e385591679020e0b0858900f2217403e810f0b46147c1a1850d0932139c272895912ba020c04b896101aa1a2c34486270b1e2cf454340d582c2058c45b8167101e0aa429685310bb2175c15187a90cc602b61ce8954812f14c41aa85eb0c31020e0b0850d0b46147c1a1855f0106183c4b080958c2215bc22386888107157c42e82a909021ebc3d1407d80f2162408785a30a5a0d440b3816102ae058c0b2807d01da131c077880f10ce258c04182bb0c9a18fc4aa855f012a25845be847f0d2a23cc3d486630f0e0a7c27484ef0c19020e03c858900fa03b40b080ef1252162403c807d01de05940b080ed10ce059c4078023048e258c08785a30a5a0d440b186490c9a152c04a8097010600cc01a80c712ae16ec50a409782c2059c40783510a5a193404a855f02ca219c01182470db21b743ac87a90c1e25842bc80ad12a90256211842112c215e44aa407d80f2162408785a30a5a0d440b38163012a193403e809710ba1fe406a811108461084480857911e904460b381630ff2233c01182470222020206ac16702c61fe44678023048e0a940b088b706a214b4326855f0b46055c1a58053025e015402b813511c223e409b89010d2a23cc36087a90f561f0c10c80d5035e024c0b48271050623a209bc51f0a620d541a18611047a006c209411182ce058c3fc88cf0046091c1a8852d0c9a157c36c86dd0eb21ea430789010af223d4056c47f0719025e03c858902ce05840b1816501e21fb442b82ef115901f62c48079012a0d44296864d0abe043c2d1807d057602b40b3816310ba1fe4480809711e902b61a8852d00f219342af8589021e168c0b3816102c6059407887ed10ae231445c8097884623cc23f80250f521d041c6409582c2058c5bc80f1118d01f6296835102c601f431f890280fb01e42c4852d06a205840b180f10c7e231a03cc5890a5a0d440b3816300fa23fc4018095048e092c468867300f218fc31e4079821e01f404a858902c623fc0b38803049619cc03c824311b616fc2da824711a208fc473833902c2230c0b2886106a20d0c240809701b202b405780b111e224640c8829b0c5a14ea04bc07d012a1aec16f816302ce200c12188db021e162447f824b0ce6171448884cd066e168c31b86e880f704bc09b872101b101e60b181671006091c468823f11ce090c46d816510c20d442988355004a01ec03c890d0afa071c0e28619040e08d456d4095821e058c03e8097012a014c0b088c302ce200c02a88e700ae245408881138a3e14c41aa83430bf22d2434484110b8e163c1da409582ca058c03e8861012e059c401809500462344012890d021e14b41a8853106aa035c2c785771f29035e1a585270cd50256296835101ae065c0b1816700fa200c04a816111860594430835106861adc05680af052e23c206bc16302ce01f4401809501021b547ce86dd11fe0584461831102ca21842c480d70c7a1adc05780b1026623c448c86770c561daa06bc09702c601f447f816111860c44087815701ae050419d82e711b616e42e48113022105060b1807d11fe162408781610d2a1a3c55086730ed6163c2de81138c3a14ea06bc16502c601f4430829f11e218840884097812a058c03e88ff0b120584461831102ce200c16f80970a1213342648141122e044c3b5814301ae02041af86d481af05940b1886102ce035c40141978c9218f20a1c1130cb605840b1858900fa230c0b388030a3e14c4029812f00ae2dec48a81430032104a0a1c07d02c6058446181671006015c48a805511ce) (ReplayFast.packedGroup 6 0xedc58b8708858f19ec32b414f89f6053a15ec04b060e013215dc32702a90aa60b2816301490a9e128808e854709bc6a842a18cf618c214fc5350c6a18c424484ff08e10a56126823c8507134c26d83b484e314dc29a83970aea0b8427c85fa84a707844b4424f8962043c125c70b076d091e7ac8097135a1bba11ac6430c5d025e0fd8096845708543024219879a0b82108c4bd004507be7b78f7103db12241c341c383e608ac0ed415f82be1b020e0c2530ad906fe1c78806812b109404a407f849601fa0d7c00b1675065e1e48ad082f3000c4df415d88460a8a0adc4d114fd05662c88b268287070c1a781c0828316644c141378b2a1ef209ac1f90b2504c627a8698822707a40e541118a821e5a087c59b0b550436117883081e3167c1da407d8a8a01f203cc32300f103be2a2821081b70cac51a40d989220aea06bc2bd092903562a18532818f167c0ef40ad8a8e0d9a04bc59d103502562918529084e1b4a03fc42300fe224415140838f321c52040c24d046d01f6103817e80f714e429a83c306ce109c1d940798ca613e434440238a3e05840b18343021e168c2c48079004603bc07880810ed601ec284850d09ce22f403e88c905d6199c3e4858b01061a242c7865e8107058c0b381610fda17642f582a3118901f60b081630b1202043b58079004603c4077810f00f6139c45e84e51182020c24c850d0a1201f40b288570552059c3f686930b46055c06b858f0b8e14ec45d85c9018e014401b8aef077e1eb43b88ae7058e025a041c51f068617d4313868a80f705840b1858901021dac03e8079004603bc0b280f110ae12040b387ed0d26043c2d1851f02ae0d0c041832f061a0c3c45a88b101b201ec46486670f961e1c20e8423117623142d9815c80f7043c03e86930b1201e401180ef01e205840b2816310ae1204041832f01021dac18688b5061e22c406c80d50e660b1c19981670fda168c28f815706aa0d0c03d877f0b1602b445d80db018e170c2e488c5054202542ec83ed1159036e01b81ec815b01ec2d1816102c617042db85cb015a231206cc16102c60d2c29384c50986232445d80d90bee171c33540d98a3e0d0c344868b0c52171a056c16302ce05843f683550686025430588ad0bb206440ee8238810705840b1858900fa01e401180ef02ca03c442b82a90902059c3f68693021e168c0ab8083015a031c17380d5098a130c26088c9117622fc2e088c50d8215842bf40d58f9a168c0b0815702c61454333807b119102b60b1816702c21fb40ab80ad0a2a107421188bb0b8a2312056c16102c602b2041c07d0b1201e401180ef02c205940b180f110ae0aa40b387ed0d26043c0ab8097018e020c056c4c5098623242e588ba810716240b1816100f2008c078815700fa1a4c07781670fda059442b82a9012e031c040876b0902043c2d1851f06a20d541a18083119201ec3bf858b0b72170c2e488c504960a840ac80950cba17642af88ad05ca1a2c45981770a7615640df409785ce090c20a408380fa162403c802301de05840b2816301e2215c154848102ce1fb4349810f0b46055c1758667082a1f2c12582430f0e2314063841d0b8a22ea040c07d0b1201e401180ef02c205940b180f110ae0aa424081670fda1a4c08785a302ae13a418980811192131417586670f961f343c38415083a108c12188bb118a1714063408180460c4c03c84e900fa1624077816102ca058c07888570552059c3f68693021e055c04084c3117617042e588c5018e092c1738fb88103043c2c48079004603bc078807b062613a403e816102ca058c42b84810d260ef203dc16302ce05843f6841d084622ec2e088c4804701f42c4807910ba0aa42408693021e059c0ab8163010613ac07687f9012e2404125842301022354011807b098a130c14a85cb11ed008e0b180790b12020c076808111aa059c3fc8097120213ac03e885d09021a4c08785a30a5a0d440ab853106aa008c01288cf11ea02b414a85b90b9623dc26181590abe3e52056c0790b12020c076816310ba059c3fc8023119e020446a80971202108c12584eb00fa0aa42408693021e168c1a8815706aa13140ac851501b2157c20a81c705e205dc474408182c601e42c4808301da217405684c3098223ec06a810f0b1201e405684c5052a020c0768163098623dc2db834b0a4e19ac26088fb02ce1fe404b890100fa168c040805300aa015c47088f90226198206ac16301b623da040c16702c61fe4211824b01021b743d488f30ac2035206dc16702c61fe401280d586ba23d2056c16702c601e42c4808301da1fe404b8901084613ac03e885d05521204349810f0b4614b41a88157069614c4293835501aa0564467855f0ac223d405682950cd6163c7ca40d980fa162403c885d0902059c0b1808301da1fe404b890108461a4c2758157021e168c0ac855f055203544678317062a2384127860c815b01f4240815700f213ac34987870f96043c2d182f50ccd025e0b180790b12020c07684eb00fa21742408693021e168c0ab810d01b2233c04b85150efe1e1c378876d0f96036c46a8111015a23da06dc10d02ce058c3fc885d055212042d1835106960d542e182950eba23a40bb82830126036c01281c70afa23d2088c16702c61fe401b83c0815b04342d181630b8a170446e86670529))))) (q (q (q (ReplayFast.packedGroup 6 0x1ede4f3883300ae24e23d9c7ab0ea21ec62ca85530f451ebe3d5801516410a6e0f0829b003200543d7463f8a3e0d2c29383430c7d1ebe58a8b11160e08741458a1e8ea3147c29384b90ea11eae0b0816306960d0c5534799962a2c4458585d7160d0a6e28f85d9053600642ab83510696149c1a182930f321a2416d86390046119425c47a98b1e2cf23ccc51f0a62176402984110536155c00c835106860a4c3cc846502a51e8e7ae820882a708247ae851f02c2058c1a5852706aa163c107874502a612ea3ccc5570a5a0d441c386350726193214dc0190686147c2ec87970a62014c208835504720d440b0816505361e64441893f13ce02bc5bb479786a20d2c1aa83430f2d1e661f38c1e8f2f08841118f788f2304bc3c3c161158e25323c2c3e107ce2c623b9c9df039508263b9835506961e04104447f843611fa3bfc51f0a4e12fc3a8477386aa0d2c10583d704111dc628f816102c6149c08080ff05ae12e231fc2d90c7d0aa613d82a88edf2c443e88ae28edb08542e3476b835606a45d0476380460d2c1a182d88ebb2b9c56f8ae1059215ea3a5c16702c21d2a3acc21b03151d46011874f86960d0c16d45c3977e2f842e18c2e8e9724f43a5883500b620423a5c16702c2259a3a4c4970582008a3a2c52d0a3e05841a585310686008c1ac82d88e831cf45968b11043a0f8435a473d87c604e435a821b17911cde39989db15b20b82399c45308aa0b8206cc99b01b20e4c5958fcc81c7123c07147318a7e161a32bc4dd0cad1cbe244848f087d1c860da8fca8e23067429c81de8e1315140bf47058a8e05fa271c4e30cdd1bfe0fb81d88dfb095456446f3860604aa378c21d031516ce2d981ca8ddb029405484df02511ba626984f905c10b7e14182de8c03181430085490c35089e0d882268dbf138c094422783e2089c29b817e844f07c411381da8dbb012c21580690a490276065800501390ac63778f6b1eb20ac429f864c849714e412583b485bf120c16f42c78b2a0b1a36cc38b13d901fe1f0807e8dab134c24184f505c10d361a6836884cf099c07b46d385b60c84080434d86d60d3422046cd87960d9a360c24d0d81094e0d1886504a6062a34ac1e5079900b6002802c82bf1a540af41c188660702361c00510b5093e2cd824e8bcb166c2f241978b22065a360c107064e08f20f6c49303d91afe08c80fe8d7b0ad413d46bb80c6125c160812d020d1ae64d785fc8ccf10cc53a44799ede148409442ad85260ab423c45e38bc6199a35bcfbb13ee0dc22f6c59d0bd9199e7858f0306e2199c0c543078b360c1a1f6c59b07d91abe2ac8f868d3f120c31a469b8302060c0d981fe8d1f10bc34746998b0e1a3e12e86168cef165c7b143bd8e1e1c641de4675834619ce78d86a28ce310ac336c25b011d199e0cf8a988c0f0cac34545e38c0e178a331c6af142d19763578a208c8318847bb82808c7f12ec01140f9825e03e231ec2e704f908461a1852706960b74108463b84fa07e40c1462d83c2085423f43bd834a0ef2314c12f0c521aaa2bdc12f0af61aaa281c5030c5d18a637380ba8c47166c1db462183ea277230fc2dd0045183e10e86b10e321cac307461d823a1492308c21d0c1f072c501818a8c1b07dc0c1460b8b3a077a2fdc28115fa0b440ec45f78302226c13e45f186461a2a2f6c8df03ee2ada17ac59b05e917962ce85951ce1175e164828b1e11172610e85c7851626f22e1cbfb1df917062ab8f868b7b069420445bb85922fec79d45b98f3a3eea2dbc22300c516d617c827c8b671e442d645ab825e0b24050459383ce072a2c4c1ab07d115fe11081ce80bb078401981db042a0172204c6af15e10fe620483f905c10c1e25b83b485eb0bd425684a3060d11de0d2821d08ed15ee37b80f885eb0edc17a83b48af30a2c50b457783ce0ce2281c635064a140a2bac1eb0fa100b61c580cb035200b22b7c1a9031515b61f18f3c8ad718e4410862e829b14dc0a64561834a29aa299c3e31e45020e30480828a2b14fc2a18ee6829f14640aa414d829e053406d86608a2714fc75d450f8d660f8c3b483a28a1b1da454b450b8cf61962284c6cd0e1d13ce1608b2289df07a40e644ed801607945a844eb83ca1ac4274cb5109cf1cac13381cc89cb0f6c4e344cd871a0694265c7110d4a0fa2264c1eb16a1131e29f8d38898314fc76844998cf6198224ac1a5035d11fe0d284778ec62daa1bcc3790c710f9635882c907c9096612c861a8843150c6a2441d84de36ba02fc6cf00bd10660e2817c87df0fac11089d287db12dc1db43e9801a09bc0b94333800e0cca1f2c72b03990f36358872b14110f161f589ee8783079c50443bf8c7615aa1dec17104a62daa1cbc00d04de283a1c6c28b163d0de633885e486bf14fc6e243398592073219bc3710e8a290219ac48901c5020e2f1808316d50cce78a89b6866314dc29a867b132a04da197c21d14f10c6e28b852108e10c66024804d09c2049a18bc1f303b90c4e1408fc30a5a11c2188c4f715c90c3e0d281a319210c3608c80a6860f086417083f10765097e12c825f00990bd61fe8218809f01244fe804e85e309ec18180a685df0ad42448f6e85cf0c0c18082e706920c0c180808f00910bae1488370854314d415042e98a5211d2173c04f0862012210cc3c504310b9634d804c85bf) (q (ReplayFast.packedGroup 6 0xd740a94747896612dc14d474586960d0c25880230f560b623a0c52d06a214c41aa839d038a20fa39ecb19176e147c0b381610a620d541a18c01047a104c11187b68ba7059c0b185d31212211c01989d68e5305840b181008c6f075c0ea86368cab0d2c1a1865505b51c4e0b1816508a2029a35ac3c90e2519a62a78a148c9f0e2c5e1463782ce058c298852700923ecc0ed45e9800e068c78b45cd84223e1c475863e8b8b2e2c1648be089a32a941c58b2488db0e4c7cb429b842205840b1834b06861dea108c51f04210576567815d18d9082622c87a682bb30cc0ae84690d2e110c008849718e62cc44218c1b0ada00142288b5282bb00646024153814e09f2064c16702c203240a9815d0076202c02d882282bb059c0b081630fe6016c3f6415382c2058c01b8057006a22ba064c081006a0572040c16702c620ac01d87fe801f02040648139001e03242ac85370f4504e67b580388103003c06485590412059c0b1834b0a620d541a184d1047602042a081b501da00e40a98447041e185c0258583137618941ae843e81030d541a1853108da134411d820903c214b41ce85c50b9a151c1b383b9053604e4040429b957e0a6c5fa45c58a5a0824298846d073a147c20584d102ce058c58e8aa5164a2cb458c85c50f0a0e2c10386691092242c01a8ada810330045658081188117361aa834308da134411d8ab917b202045f145c58a620d5430c852d073a147c2058b1d154a2c945968b2916320e2c52f44d18026003a236c01b001d108e0b081650846222443480b51129108e2118a270162252a211c0b3015e25aa064c00f0026032217bcabf01962d2a099c51f0a6210340b080310ea628c405789748193003c00b800f00360d0c01c8355019208ec236813281930d0c1a882970412003c0768c0501922cd214dc081182103b60da854f033903265698c49010314b428f853106da0e2c206839d0e95014e3b38a28806300c45fa8785180100c61f183eb182d007e05889ee801f003c008801f006200e42ca87a30aa22f4201cc77f0f561d42018c00f1836007c01c803100a61eac5f0405382c2058c07f82c1092e08240f0816706960d544c781cd07721cac3c08767041e0e9c2a2858d07b601cc02985cd0bd21e8a029c34b0a4e193c33540318072003c60d801f0efe16543d1855117de00c41648b9a8063125c0f0816702c20734392872b1e061d9c1d383db00e608540c7828b16e5003e0188b1d00a62eec10d81e1039600c458e80531776086c0078bf5068602040b3816102ca1c947858f031442062c1428abf003a032422c83730052009c3f0403180a6003c28f8531081a0d0c040820900622cc2075c16102c603fa01cc16102c604043b1403183c2059c0b0816301d60f8c5db8a0904361cac3b38031101a1fcc01c83a5092e03b40808b86807307841dc878115d600e41e6403194121cac3b3821b07c605840b18057116200c41d283b9006a1e045754031892e0f34018874515d503ae0f080eb05361ad41d1821b0ec22edc785816102ca1df41b8802515690a6e0ae816502c21df40f083b90f0200d45718a0904361c94781873c82bb05840b188e500aa22f2075c1e102ce05840b1834b06aa20e440a87ff04362edc07583b90f02083c5718545053503ae0b0816317220b0407580ff1701014e007851f0a6210341a18081003e08241a8816702c2058c1a5835502ca2f747bc8bd9162a0f8c02988150fce057402583b90e8e27cc1d1845901621d845b08f0301920a140c68029157105765ec83e302c6059c3ff816106960d541078ae70a8a057441b829b80720d9c1c489ec82bb16342e285ff0aa22fba029c15d07c617640b0816306960d540b2877d00aa22f414d820f15ce168c01a896f0b9617144bd805312f10a6e0b38163053505761f1816702c60594441883902ba0a6e02583b905361d1a0aec1671072058c47285d906960d541078ae70b4600d44fd85cb0b8a2814500805385ee13440ae86370f41007e00782090a3e0d440b38163069614c41aa8343081608e439f8053040e007c5ee8be91ef22c5457387850446239441c80350845007e1048053040e147c298800f08161cfc1aa8343047207840b38163003e1ca43a08c0117922cb457d83e304361dd23a0c72906aa0d0c11c816702c61e143a08b1115b608743bac8e5006a20e23a0c355068608e40b3816302ca1e5c0e588e5110620e439280351e062b8c39ec92b0315007e28f85310816007c60b40538a3e14c4007840b0e7e0d541a1823903c2059c0b1834b041e012c1dc805308451ca63a08b1902723002211c355068608e428f853108160d440b3834b02ca2f745f48f7917b22c543c282230e8e220c41c829b804a2ae2029c0531802305c39e8b2c80a7147c298840b003e04e43a08b18803f059c0b28bf517762c741f58223079a220c41c801f157d003e029877f0f62003a099c5950f45003e1a8834300a60064149834b05b2008c24b83550f5e083c017829b06da08240b481e102ce05840b1853102ca305c5f48bc917262dbc30b833905920a2c3958729107a221c4a488ed144a1d9c35887390846007c0978133134a0e9c00787748f5f014c3bf829b04121ea42ab855318c9014e14d851f06a2059c0b0853106861ebc02980810f662fa45e48411043600641498b6f0516) (ReplayFast.packedGroup 6 0x155c23288530c721d1434440f386aa0d0c11e851f069614c41b6841301e6031c4cf8f5a81e714c428f836d0826058c0b385710e260aa43a2837b07de0dcc079810b16b104ce07c815d06a20d0c0cc82930f2e14b428f834b0a620d54108859b02660b640118f6b04720eac1b6847108160dec20983730f220fac617440b82ce058403983a90f420d9a1d5c13303321e5c1d5801517b230045db85d7170d0eae0cc83a10aae17321d0c15d06a20d0c1498797151a1cf21bdc15d07550dce1aa8343047205741a882930f2e2c2c5c087b305161d8a099c0f90422166c0ae835106860664149852d0a3e14c41aa88531eca00a451f8557082608f42388f5b0c16194c326863281f305741a8834303320a4c296851f01f2084431f80291f0e3d942ab847102662c8207cc15d06a20d0c0cc8293069603e416c877f00460e841b5836907720e241b9846506f50dce1a5834305b2008c24b82a90d661d5c3b4840b08b20dcc1d28bf488171dfc0ae835106860a4c28f816702c214c41aa8f590472102c039813307571e6459643a186960d0c07c82d900461dfc0ae835103320a4c28f816702c214c41aa80751eb208e41bd840b00e60e821bdc5570c72194429d40f98332147c2938f6506f612fc0148f870aae03e41d0c15d06a20d0c149807502662cc207cc1991eca0dec28f8527097e167451f8f870aae03e4298871306a20d2c1b583d90c760da41c4871305521acc3ab8797087e1164211874a81f30aa435386f50d661da41aa83430a3e149c25f8029047a167424b87970f020ee40ef82c1166200c407c83a117110dee0cc834b0686008c16e80291f0e155c0ae801c8333147c1a58527068615640cc88530d5e0dea0ccc5590a760aa40b3816306960d541a182d9004606642b885910756165c1d6820f0f8e006c11d83ef01922c2c58a87ab165106660078ab70ab217341a5834305b2008c29d877f0b1e14c458986511ed6003c389852d0a3e0d441b3836b00ea09f431c862f030619341c9840b0a620d2c1a182d900462c4c00784970552004c0cc875d0d4e03243938b0b161a2c542bb8b2886f712fc30f41338062147c29884110f2e05943c38133016a0dea154c2a90fa50dee058888a85530dec1a8834b05511f5e38987708fa70dec3e98ab1001a2aa23e9c37b06a20d2c1aa8343000e001459f47d187ce0e8a1bdc16302ce0dec2b88f47001e012209cc5470aa23d9429d859702710dee3e88afe85370a6c1bd8b2f0ee11f46004800315521c4c561409b8196290c371809a8f9f1d243e580350f9b00ec3ef47cb82ce058c0b2874910b200dc3ed40f38f2e1aac37b80f28f9305840b180e50ee11f063e487c08e93058c0b2885f02ce059443f80330fc903ce09780f30e921eda3e4c16702c2058c3e488bb0066204a3e4c16702c2058c01d80370fd91f1e597873e8f87059c0b086b3039e1da410a83a707b601ca3e0c16702c2058c49988af006a202a3dec05b039d1eee0b3816310962764019890e8f7308840e7cbfb039d186629883550c311ede0978a808f672e1410e8b928f631a9c1c287af874a05840b1849702011d760ae875d15b51eae0f483e487df1e5c5708ae715f62b6c57582c907dd1e8e11789368c33175423e853d0c311d1e0b081630e8e04023b7c00b16a1189e259872886ff0e2436d40258a5a0d443268c6d02ba0d441a1829306fe00941be86348acb223c0588a3c884731145d684cd16a5084e0b3816306960d542a1857104250dfe1bf8025804a153429f8f86804b006c567815d06a20d0c2b286270b3a0d2c1aa802508462d745498b5b000e0dd2211c62702ba0d441a182930ed62f340b381610516108c493881d00ae269a012c76b005205741a88167068605945888b0705260a2c41f881d004a21d22b2c627005205741a8816702c614c429383431e8e1c242b280ad07720f642a385a702fe0784149876f0f462c1c5928adb0352000c34e47a382ba05843e88adf15ee2b840d4812f0516249a2b2c3550a621c2430d8ac50aca02b2384c1f90e1115960148167154a2ad40ae8aab02c63d1c1a881610a62149c1a183d90b4e2abc149812f05162544493856512951d063b78ab48c4f0d441aa81c48b4f0b5c25b802280530054014442382ba0d440b3816106860594145829310ea249c40e80b1004a26a41bb883e86eb1ac41de402982ba2dcc63687a3159e3014211838b18da004c1a88355038a193c01486271752001c351816702c23c0c1ba818b07b6169a313c59d0f421b6c7e68ac106a20d2c4c9402986a20d540e2859d0f420574296851f02ce058c2988527004e00a43b58f470db602b42a3817f1f0e07e41ec874108e210ec3138ae88e83059c0b081650fba05741a883430fd202d414987e28847167463687a1180a2b3c009815d06a20d0c3d587410526108a3a0c59d0f4205741a8834308b20a4c1a88355038a059c0b1874110ee1dac7a3828b15c6000c3d347ab98da1e8e2ce8a3e8f4314b42988a3f07391e5e0ae8b728f0b0ee4056402b94f600aa3bdc00d0d6508ae33d855104551dd62a48f548ed71dd43b58bc28c9f2edc3278ab48eeb068c0d48ba88ec7059c0b087b68ea72004416803b109903260b3816102c6032441b8753139600cc471475380aa01644b74751892e0e941d383db01911d2e1b98bb682a7))) (q (q (ReplayFast.packedGroup 6 0x11d423881390e2600ec41487f1104a105c26786250c5620bc048869309021efc33c403b82a21f043cb80b3015e059c0ab816300761ff442082f303221894315881f109e214415282410d261d0a01dc35102ce055c0b1834b00761fdc0c886250c561fbc402809104f20a9412086930cf21fd43ec82ed082905463cb87c1016602c40b381630ea5042e0198497006f05840b180368167059c0b287490f9a1f2a040c16102c60db40198497006f0404012401f804a05840b181010166125c07a82c1003e0aa460787c317c1007e059849701ea1c4c16082a902ce058400f83db00e6085401b8aef0f862b9a01bc0f50582003c0b381650f821f3c3cb82a90d621c6400982f7015e063c3e18bb2803f003c0b3816501e61f043e782a90066007c3cb403582c61eec0408037006a236207ac0eb004902ce012816102c603fc01283070e9d00ce01980b308b200945fc8a85181503ce1548f29021502ce07980f5016503e62a68f4881a7155c31740b382c2058c012845901fe04041aa83430036003c0ae83510caa0a4c06981c501661c1407c40f582a203ce00a81c7004a169c0b181670ae211643cb815d06a2058429883550686006c08080ff0526084c0e280b301f2151c384817f0c3621540f080f302a6155c2a9838301ea2cbc14583b90e81054e0ae83510686006c149816506aa084c0e280b301f2151c0cc80250c4e058c1a5821102a60a6a109c53f0a9a0e4c108c38707520d9a0e3c02508b205741a8816102c60d2c1a187d7003603fc149827d033214fc2a6839306ce18dc29d419986a20d540e280b31f9a03e2085c3a715dd00ce085803302a31d1c012410b804a00cc31380b58b4e30ea019c02500661f2405a4033816a00940b081630066039400a8bf8806702d40198c33004a1c4c5428b4708ca2d5a019c0b5004a05840b1803301ca2fe2019c02500662c8459a80d188ca2a12019c025055200cc5ee8b0917d22f845f784b501a100ce007803305822adc085403385521acc3b48093004a059c0b08199096a00cc0a883a7039e016440b40338f2e0bdc019419985521e5c35186e51586032c05b8c0f02a31acc3b487bd074d042e15486b30ed2003c01283550686008c25a8c0f15e6042c3a840b5981602d43898b590f2e2b5c05c828b00362f52019c0250a5a147c0b3816102c614c40b2835910c21fac440803315dd05062a18b6682670aa435340b582ba14b428f814108e20054099815d0a3e14b40a084710a4e12e405a8b3902ce05943f5816110de1e5c28f83510a620d5409e813b00ae015444e888506ee104444b85d90bde17e445288a71ea61f542c58a510492157c43d8139038d04ce28f85270972008c012879706960d0c09941418a3e149c25c8023004a1e5c1a5834302ca227c099c2db0fae2d340658ac2816b1e5c0ae852d0a3e0d440b0834302ca11cc44f8981015e0a5c51c4025804a31b2059c0b30169042e00d8236816702cc3cb40f98ed62b1455881a5156902d63cb816102ca0912059c0f9016a02cc7bd40f98f2e05840b28879015e24b207ac52d06a2192c1a1851f0d161e5c07a88a313d228f44d485dd0ac6310207ac3430a3e1a2c0b080f51272254c2ee8c6481eb14b41a8864b0f2e0594058856510ea158c62440f38f2e05840b280f3111a2282079c79702c2059445080b5016621c2069c54d142903461a585271ed60b1c014c5430cdd0096014802501a100a6068802906aa14c407a85430a7e186c0ae852d0a3e149c10884bb026e0ac41ff847081a300a41a5852701ea150c337834300460b1c16e4025804a00a407a853f0a8e004c1a5852d05521e5c28f816702c6149c1a1849701a20ac421f82dd097e0d8c1b085710426006c60287ad0eba1f042e984d1025e2e72068c025005203d429f83510a8e0d540e385310a86186c29b853508ca0344009851f0a620504117840d0bfa06742f380c681a303d429b80290a860d2c293866f06860b642858c72805303d41aa853f06a2151c0e383550a62150c29f861b0696149c337852d06a219342a3879702c605945d68c5518c231145678609035621f446989c513860344069868c804b00940ae835106860a4c07a853f0a5a19341a582a101f2187a012c35101ea04cc29a853f0a5a19340ae8343052618d4318851f0d12009407a853f02660d0c28f852d06a2193429a815d052618c43448029166218d422c82a908ca03cc085402586aa0d0c0ae835106960094189413386860d2c16c802301f20aa409985c50b8504ce1aa834306960b6401180f90472147c07a853f0a5a0d44326853502ba0a4c31886890c6a1164154816702c214c42328745152a01cc1bd810b874200c44f740f981ea14d429f852d06a219340ae8343052618d422c83550a62150c30d85370a3e149c15084bd08ca301415487970f4e27bc1ed85ff0eda193a07ac0f90cee04cc38980f902ba0d441a1819905260d2c1aa810b01e60dcc07a82d904721cfc01183ad081503d60b181670ae20aa43cb834b0686167c01482dd00460774063849703c208540a880f50b8e2e020a8c2a90f2e171c57140f582ba0d441a1829305521e5c07a85c70f1903d615486a70dea1b2c3cb816102c6059407a803f07722cbc1ed89ef016a05421b9c79718022edc5c385d717b200a460540f381e60e82085c51f0686) (ReplayFast.packedGroup 6 0xd2296c59f0ec9149e0f58864857f010415f41278692049a28fc2c9039d142e21486048a13117c01a42bf82860afa202c40507d913461f189ec899f38dc1378db289970154221440d89fe17c2124c65f09f21962123c247081a092225ec4d509ea00d202dc77d0fce1f7402d87e08933155c232838689230f642558034851b0a3c146803285df0bbc21f448189b22bd2238c59b09620eba21bc3c90a863f1c35a41978a860f242f08197084910ce1fe83f1006a12341ab442586d60d9c213816288470b4c019441f8f16000c1dd80770ebe1b24539409b800a026a024c1190091106e2a683930a7e1604246846c882f001436c441587121e12208c2d70ace041c03583270ff510360d181ab1b45091e65382471935102e0d181a519a9101e28d852908e10fe61e1803487ef05740eb402587e200921f7c53f03ad029608c80a487b3110c22083cf88c20efe2268034875b012c5a1804c8543165c2a9838705420eca1d5c6db085a0f620aac50102a902de37380b685cf0efc31a4241880e090214fc683051e218a13dc2e704f5035e06b829e875315643d443a18ab206cc146819c86330fac35b409783ee167404b81da84a316341d040978086025c18c806704a2013c0478523024d0e862a289f9079e081c4fa8405086e17421c1c5291f450dfe3aa87670539017e03b805f0d450dee0f8899d00650dce248864882730e4c2a6853f08ca0e1c236813908850dbe2a08f8286b7123434f42df8aa20b7a1acc547030605fc136819f013a1b0c222837e86af110421f849d08ba00d21aac10702020bf446b4353837a27e427b83cf0d6a150c04a860309162d0401a4351851a0a3c079434d8cf6165409b89970c2629da175c38b05d626ca1a5c3c914310d16021862d0acd0d0e1b38369084a058a19dc6a102e50bc617880a8865304040aa810485b304643cd801502aa0402139c5ff05b209ca190c349069e09ea189c4b712610576259815d08850c46043804a85f70f4c4f142f788a22a8a17ac4511559029e57c80a685df0bbc053415d8a6e12cc0ae844085e7046436e42ed89621102171c8ef07960f6c1da83710a6e294a170c4f7120e0d94213840d087e127401c42df8cf616542fe422b8b3608aa16ec33d069208ea126cfc9049a0cf411d427f85ba09fc18f81da85b30ca434342cf84de381a154c44d08810a9617d803305a6083a12ec25d0afa22a20aac32102a90a8626d842d00690a6e2318442852f0be418f8032852717842a18159006e1ad2140c59f096e0b5c32f427987960242138c349067a07740ec85990479093e213803484970a2c66642499b2a06a46cc4247834a3272122c1a30d39090e265818c84830fdc01a42398346001c339423783ca002c53c422b89460ed210fc26f1b2108661378db8842738840f38e0c84230d241a7827c83ff0ad407041d788a2003a0e3c12f1ec104e627b84d3089604e401a8037145902ee145818f1e7e02ea0e2ccc9037f09bc65541998b2a12620c8c39906cd05e621f83110885018e29f836707a6018a007c00f087d059e79c818a82cb109c2198136801f003c1a64163801e1cca0b0c00f0e6d057600782de82af003c1254153801e1ba20a8c00f0d3504f600786408277003c2fd4139801e0fe209ac00f05e904ce007824e822b003c10c410b801e09c207ac00f048d03ce00781fe81d7003c4f040cf801e04d2066c00f15f9032600789b4816b003c38540b3801e2492058c00f133102be00781be8123003c4c84021801e0082040c00f083d018e007835a80af003c1ab4055801e0d4a01dc00f059d00e60078344806f003c1714035801e0b82019c00f050100c6007802507660edc1ae86d5070d00961e183b2801f14c40b1816102ce147c29682a9004a003c02583b906b2125c3598769074a003c012816702c615c40b08c3301ca308a011c50902f1003e012800f058203aa007c00f0772042c01185270a620f6401882a90d661da4012816102c600cc072858f181e2f8454b83a3039e30bc61b83db045500ce011803880630aa43598769004a03d416b8c230f5e0092011c0250c4e00c41608023096e30ea018c00f0792009431382a90d621cac57f80b5185613bc5f0401f8b1e286a007c02501d2007c01b8a7d004a003c00f87c91609007e007801f006200941cf87708063009461d8307181d007e012816102c6189c0728031003e308c0128729092e00cc154856c80630584012816301ca189c61180250e52125c099838502c2058c0728527069619ac15487b107760e9c0128729092e00cc0b0816301fe059c1ed83e100e6075c0e882330c32314200fc02502c2058c559400f803e2cc4040801f0062003c5798aeb15ce2a6c01282a90f2e147c0b3816102c614c40b286270e2610345778add07c603cc35886b3092e1cac3b4810307460b040e781cd00aa1f9c3ff8035019e0bcc20d8782801f02040188aeb15ce2a6c00f802501d20aa43cb851f02ce05840ab81630a62059401d86270e26003c2068aef15ba0f8c4b7893501e6205445e86a704860bcc2618f5f022a018c4358701043e033419d403b95e600c6040801f004a00c43138307187500d6154879701621acc3ab836e80631e5c0ae852d0a3e059c0ab81630a620d541a1800f081a1f0401a80c9027a04ec0188057046e176405980af02a2)) (q (ReplayFast.packedGroup 6 0xe2438d828b1ba5049634b8469089a112c221856f097d02662288f4d0d2e10fc1778463093901d66c884cd1ba100a671282950746050c2848e131c0e162c70e81a51c220264228844d089600a4221856b0ca60b3a014ce1300ea0cdc0cc82c71ed60bfc0144099834a10fc220845d093e015419b867b02ca11cc25e8041066a04946c8821f013111ce21f845d08c611040eb82ef0a6e138c32c847309010cde0d28e2119760cdc711458b9c0e1a5c23484510896110c2b586531c3a0694167c0411b220b3c121826913410a5670c83a31c4a0a5423bc4650a2210fc225856f15c90a567038e250a120e8c2328511087e112c246856b002a19fc328865308ee077c14a81dc8adf13e42b5433787160f8419b446f889615aa1d1ce251c4e14fc7098f871ed614241d1846f0ade075c7068d91001a1ac438783971c4115be7058e171c2a162c707446f827232e47058e171c2a068c2b743a38a1214fc7c38f6b1c0237f47028e03027208746ff85d507c21c943b083a316060ee42d4836708de1e72286c6b30a19177624b82c68bab08741f0841a8ba70694261c6b11e2e1c6426145d1850a16d62348f588b1708741f085930e4a106e4e785e2808b28ec022841b14b515f62a18b5488ef38741098cbb1c1a388c00384768adf08743788f050b2510de21b80568a13150c7be4507868e3dd2265c5590a8e14ec0eb81b5036f06dc2fb449d89b212fa245c54309150c661118318891b154433d86ef091a15aa248c1e500162a2a148c1e5052111261458f39031910ce31c8ee48863125c79e440187163cbc2b743ff840e11221f9c5570c5e054c22143f184fa0146181805086170c2c36f4025871e0fc4012435786ae129c22043af8b2e0ebc1f9840080733d5c228803906c90ff61fa858a87230e441fe43cf893a0aa21c3cb2f006e03c20f6c59707660ed41f981ec82f311341e784cb092205e41c3439188960e441b243fd8862009428381ed07fa0ffa218c377087e0fc41c7830108850fc629b8366854f10c41534301889607b2107c2110602083a1dfc5570866140a096cf8d056616d2050c12d01410d561e583f706a90ec624183be86ef116c23083f906ee141c29b83b086ef118422d83f907e20ddc1e783648763118422d83f907620e3c1b343b188c2116c1fc81ed0761141e01281ed075d13862708d3b03ca390a270c1e9015e348a12ac2550f89121e01c86cc88d700d423584870a7e0e72251c3d30159121e226857c88e7114409084bd006911ae22689da88bf079c7a1445781b6196a21bc38f06d11036534840d1499093e2358508825704ac08140cb87f21134238824f06cd016e065805a87f30f1c1fc44258792150c4fc842506a50ffe1548034854307e47c6427381b6121a0abc4b302ad08d6004800b0006326a057c1eb03ce34aa018c0af00623b8a09bc1e9067102be05783ff0aa62af456a84a708760a82057c03107fe154c2cb81370a3608d424c80af076508d61ff8597085a0eca09bc137088107b62538506826f129c24e803508b610fa057c42f04e500c61ff8597003204cc31183b3095a128c09b803500620f2405740b7879237aa057c1ed1db100c62a983ff0c4612b42cb83b300621164057403187fe165c1d98623094612b400c8133026e00d42d181ed00620fb400a8cf51c3635e405b8dee83db154c1a6867b08be08d2018c3ff0c4612b42cb83b30aa600c4057c0af070d00c61ff8623094612b400c81330b2e0ecc09b8035006207b20f7ccad000e367a0f6c45f1b8504de2a98529085e10b409b8473070d00c61ff8437079600c209ac1a90ad100c62a983ff026a00640f683ed0062188c25180a683db0ad40f7413587fe154c09a8347006202a40f680191edd10de2cb83b28063154c1ff8597006104d61ff85530b2e00c41ff83ed0b2e02a405581ed026a04a459984e1075d0a5e13784ec852308747838b02846306c40d9803284530f2421b815906d62d0422b4021845208c4010829703b905ce0b98291140d0b9e22c82e6898709940c641cd83ce2c7c78281cc827f130c09f45cd88b2125c29941c78446071c2bc45cb8d661da41d38a5d13dd163614586288a7b1c3c38c8252897b0f4c1b24489891212f2138c1fb04e10c2618485cb168907061578f6e836f14e40db85370c8a160c44c83a103820442224c58d0a7a11222e2c28b0cb9170e10d86728b6720ec30d45ab83d216ca2d3c53714d1122e29f83310a520ac2141c2830916162e20180348b0f06a437840b7825e032c05b8a428803100401a4581844216aa2bec3d506c9138e18584e28ae306940068f1507d115b600486aa8acb1ddc0b94379850a0de20ffca430dc60272051c547014607fc13a8f7106d1158e2c3868f0b0114c634c858084ff09fc0ee42ef85de02aa283c49d00690cee00381a30675054e24581528a0b34240f28d5a85b3046416c81010a361414292835d070d05ce0d5800702e5104625a841085430ffc150434d8aa20d3202fc00300bd0dee0fa837a81eb070c07a4305860a3e32077c54701dd0e562838606838716640e1425d80261cb2085c395021504f6113813c81df03541eb820700fa03bc12e8f8f060909ae164826a88fb10d433643058e0a151c30180ad060a11f42ea858d04b9140601980f303721c12243c6390c620c6c2038501090e) (ReplayFast.packedGroup 6 0x172a0afc3e702bd0ac63818d7880ef094c03b41cb8b3a14fc3818cf482db1c64395875902da072a041ce7f1cf6152c041426187c6086c13042979ed60ac41c1848a84c31dcc1d3816d0ec23c0c3ac4237800e002c640422b8cb2135c337420d9d1e39a42728e90825716542d240df877a3ae205ac49d0b7a339a057ce71097e3ae2041c223083501de6bb80770b3a12f203bc5bb1cf901c674781a516d6170c10a8aed1cd101be2ab8508804704cc0118e44808f000c36c4037800601dc1c581a90055008e03880af008e01c425b83ed060e02d401183db080a04ac0ac80371a7a34e40418d3a806f01c425b83ed060e02d40958023080a011c0ac83f50c2a00dc10684e1030a050c00583ed08060c1c1fc84b7016a0ee41fa84050456058c037806d00d2098408381010076042406f803f01521b2c386412b80e212dc1f683070046100c202859b02b20f1c1fc853f07361c0c1a18ae9072a1a2c19e8323025508ae14b8236808f008c03883ed006e12dc1154037896e0c1c1f68047024d008e099803700463864057c3cb060d008e03883ed060e12dc09380b5004602bc2828d0900161ac427384ec815f01c40938023096e0fb418380b50b36086c15e83c91a76164c39287231e061a945b583970b66131c05742bd80e2049c2388023896e0fb418380b50772359469583c91cf2334c0f580230a4d08ae18380b51cf901c601b81331c31011e16b8567008601c4023810283c70c1c1898047008506861e683eb03ce057e10e83cd03ca1acc2e186a30b7a198c0f183150f3e06843678b3702be0182105c28b0cc5079610d86d0824f0c1c2b3804306120a0208ac55711d5024e11a8c7b000a343a01bc133012600dc08a84730b3603a4105812719e60f2c3b2845307b60d941c481e4824f166c093420b812600dc08a859b0a3208ac1e58765084a114c0348365057a013424980a90642082a115c0e9024d020e10e8082822b166c11583b3076e12b408a422b88060ff408a822a806f04cc1d18093006e094e0038cf2806f00dc2cd86b106ea1c3c38c825319dd10060068dc0874704cc2398093080200dc1d1800719a6323c6778197034a117c67843a3806e0e8c2e98d72874700dc200859b074639dc669876507b61b62200c133006e1004215821b08fe08e40068ca488ff10ac20086b10e56170c2bb81a505263b32215cdab0ae239da200cd4f0ae235ca01bc59b006d0e8e10d8765032e0f6c1d181a30802117c76643a399de11fc67841e586e21d5429e412787961d941da80690759023e2928127011d073621583ac8127024c2ae40af8e063502049c00b0266024c2cd84bc81270e8c2cd80af1a5e07940498197002212542d985a91a763484164828b0399125629f870303ae35020f2c0af0a56346c09985711a7102be1d180af03ca04cc271800b032e1ac4387872b092a15dc76641e5815e07942cd853f0e0604cc2c58dc31426158439585db16063b722c5c1970ac3002c358872b0aee3b62057c58b015e15842b88e80815f002c74085a9015d162e2cd853f0e0604cc73f4561826636aa11bcdbf043a08da057c1971cf202bc2b044e383ca002c35886a70e1e1cac3658495160636f476784e31e210ebe0d18cf887470e8c1d7855d826634fa1d7c00b075e166c1ba81331da114ae2cd853f0e0604cc6a043af8b3614fc38181331dc10e8e29583a3075e342c2b88d070b5234221d7cd6700161ac438784951af50e8e29584730746086c2388d4316d61c5439382c91e750e8e1d18d2d1a5612c47a685711a210e8e00586b10e1e3a040d289850bc216f41d783a31ed6075c2b88dac875f0db40c28e7f096223ac220855d0b16112c1d745e18a863a122d9cd391a3216a62588f4c8a57166c295853f0e0634342cd852b0b5214fc38181e51af2075c151876e8b5314fc3818d688a5714ac238859b0a7e1c0c10d8239190514ae2cd85a50a55162e1e184db079212c442183b109ff13fc574457d9ed63b3a1d1cd651cee069435185bd074615262a881248a57335c6b3849d1d0d11fe0f3847e89cb069422f44e38772286201bc3cb0eca0ed429f803706cd13362a585491d5908a60cb82288507377c2de8d5480f701ec14144bf834a170a141c53514660f2c3b28037076901ee29a8a331e261d9403d828288e3002c34a43a39a7a39ec1d18d74875f12c42cd8471075e17d432b447388e604cc74d80151aee127467944bd8d621c3c38c825319e5127600381a30811120669c8421834a0e8c22f842088e704cc74d80311db510a61b1844d075d0e8e00581e508fd0cde1198936859f3864014c029066e087e0148e07059e087c70e43379c4a156470442cf8a6a075c2b88d90843f00a42a58e248053389c10f80291c26167470382cf1c4a004c51f857d1c220cd470c8d591c460f8c19985cb001a364219ac59d0cf608bc08682df085216ca167c01b0051087e7138e071c1a087c28482ce8667114421f8f4d08b2125c792421f99761424003821f1c2a28ac17fc1e709d1087e003850907de38840f3821f16a10b3e7108e1d066632ea14ac3e10b95066652e83a68317127c531402980523822092cf031e1619ec2ca818d03160a1410a8f5909ca181203ac3d70c0500a670c8295074638940148e071c22387c0d2812500ea11447a6843f08b2118c25f852b06ca)))) (q (q (ReplayFast.packedGroup 6 0x33ac0d182430516379a08bc07101ea2a1422c80570046045c29f87751ce6335c0d180111bba0a2c224824307c236b208bc0f5004605e473540f580ae33cc00381a30d3a00446f640a187c208744e64083895e052c080407180e2003400380830b3a094c1f78a3f1959020e0388007001a008c167805704a614fc1f78775193e32a400885d7192d01c601180a101ea05e4041853f0b3a1c0c3ba8071052a1ac429e8d0080e314fc2ce87030046015c08b81a3027e090c1458070827f075c0118dba822f008c67640838b3a0724358853d010503d602b80a10a7e1674381801119ea09146f640a180460b3c08b813f01ea008c02b80a10a7e1dd414a8e86814303d429f81d71b5209bc668833b0516028209fc53f022e1dd401181791cd63aac10e867519c1045e01182cf1cfa03d6358873b0e56147c2618339030e05ac13540a18022376a038c0111bd1015e0118057059e03d4038800d014235440728d7681eb0284038800d0016008c02b82cf1a0e0bd468440a180e2001c0118057059e045c09f815f01ea055407280a119c905560068db9001a05542a18dc509ca371a07ac02300ae0b3c0388117027e057c1b68007030a05b40728cd3003a167416b8567062e1afc19380c519ea03d411e416d801a10040468dae82bf0034005815f02da0bd469a848102a905b6006800b1a2a3464210815482bf057c17a8d3e82bf345c0468d10827f01c4003802300ae0b3c09f815f000e00346528ca101a232b20afc0e519e504fe003800d001604fc17a8c7e827f344c68b80d11a39045e038800d0046015c16781170a7e04fc0aa8eb507de36e20aac21b06fe05b209fc007027e02340e5413f800e003466983ef193d045e0388007001a002c0118057059e14fc09f81790a9a29942368019194a31fc67a84db08a60f4c1278117006904fe65081d719b5045e25782d8810714fc66789a319c501c603882bb010601c40118057059e045c6b786a30a7e360c2a58f6b0baa360208bc53f1ace167404682b08107020c038802300ae0b3c08b85d31afa03446b941178ba635aa041c071004635b40bc828880e3008c02b8071010604fc08b821b02a9045e29f821b03421ac411c872b078233b451f8f6b0b1e3afa041c0710046015c1678083022e0db40c28a610d6611643b48a8502be0a5c0b98345041a0d0c76741739cee16f473d4117861e12d4542808d1e9a1164737841d02e63342041c02300ae0b3c038853f022e0f8c53086a308b22a140af854b1ed63e1c041415f9cfe0c2467a41178a7e008c02b82cf030a045c2a58f871ce5045e75b82611ce901c60118057059e0c8408b807104361ac438c872b16d60f042e2815f01a201bc766415f803237ca038c21b03921ac438c872b16d601c41e08e9f1d4a057c2a18f6b1d41045e011811702f2086c35883cd039e1c640f381890bd233c40378cf4822f045c10d86b1079a073c0af871903ce06242f4834c822f14fc08b877503ce0cbc74943959d360fbc6d9434d8a7e338c2668f6b0a123a9a0afc6b10e560f040af43218046015c1678321069a02341a28e991da6155c2608f86869b102c26143218046015c167853f064205e42a68f871cf90c8629f8e6b0b3a02343818e9c861f39b41a28eb285770c3c26142898032355c1228c8e83cb0b5c15d8566827f086c1f185c70cba0a2479e81e5027e06b20aac2390ce6069467341179d22045c74b40e5823212d454280e50f3603140aa42638436073c134865c831305ac1318188811b0b5c25a808d15090c2602181e11031098625a87750419028608c821b07c6098424b80a10f350aee3cd82bb0d7d028608082c101410aee25782ba85070f9c218420d85ae159c3608042811b0234208405780ee015a057c34d06c902060118d6e80af015c64a4077800e0e5202bc077004602bc0038057041a0c246754057815e001c03b820d19c21144040805707a608da085c10b093108360578125801a001c65540df88a202041e98056816b150c0eb40af81be01dc01186b30eae08341f780af0f1211647ab40af8d463c0c05a81a30eb21acc3ab849d0bca11440eb80af087e14d422c8125140e3af205ac2bd0d463c0c05a8ce719d20e3458f8cb5050a16d4676420d80ee008c19083950d463c0c14185bb07460e9c2ce837504190e9e66a838d003232c21d1c6a31e0633740d285bd071a063466f8cb30ba2338a141c6a31e06339c66c838d003232d206fc0df064201dc15e8283072b068c26142838d463c0c106838d0ae2328400c8c96841b337467d801908ca0a0c21f848d19ed037e190802307461a8c05a820d072a068c2e185e50a9202be35880df015d0e8e35186b11e061c3c1ca81a307d236c46db8019071a36221cacce70ae2328a190c07700460c8415e855f072a144c3ba4395872a33ac0d1849d0b86179451f4343892e209a190c07700460e8c0bc812b0d661da41a1832108b211a42c68cb3093a37821d1c1791d290e56676849d1d8905e62a6853f02720e4c21b844b008a05e42178a648687338c24e8eac8643110c24b88271d550c562ca83138cf6154428582de85070a0c18941c787ce071a141c6a31e061acc3b48579104e0a0c24b851086271a8c78185bd0af237ca106cebd0ae236ea038c31300e20832189ce690d2a34c2184c4511e9a173421f42bd87c6) (q (ReplayFast.packedGroup 6 0xe6c298426b8bb20714130ce4504bf009471b4245804a091204ac52d012a104a125c4d90971086e228821b1e5909162cf8244848f019c0244235885a2c4a031c00f0896018c22184ab08d606461e9819080c7118c11a8062834311441e78f4d05c2129c29681a0848b12cc4e08b1709fa104a05dc2150175090e0388e2c847b00246d042398a42146425c423587320ec20e2c1c51c99088e2a78446843f001414a41c5838a39141998d9d052a001466441c5838a38fa10dc30d056a09ea0d6c1ad041b1ed44f641ef8f4a13ba087c3c9021d073e0cb8352838f0ff431141c59c8a04cc72941a5801206920e0c4510c05063e10e818e834b2fec08941a1965e029c39783f883170fac4f64135800606a41c586b313da19cc3c785df026905e61ea861c829b001c51584e88287209c1f382210d7615fa09cc2cb03b103d6012801b01a5038e13481ce80b31acc35880010ed21cac364805881bf009472d40db8c1216aa069cee300e2396a012c015004901062b580410c99034602b8e50810336941378e2e806307841ac4025806200941bb88431df1010619f8688806300c400c80411bcd00c610d80310a8e3da402080310a8e03440408f8681a301040698ec71d8639cc06885d71c2502062ab8ec6806300c40408377004a210c6c3408180820204018c03101b600940118ef881b7036c01880411c8203d409c82f7038238ec6cb8e3d198a00140d4840881b700c402b80db004a3be206dc03100ae010407a80571d9500c606983770036210c733802586ee0e4442183c7004a00c424c835d06ad034e020801b1cb1020600d80811ae102861b9858281270b243dc408181023582044c38f09450106069839f043e01042ab84650142024c04481790a8e14ec00785110ca211ba050c21f0082034423280930a2210fc254849f089600d41c783d3039a1262049c2f700830694069821f00820064105818b05ea11447a6843f05de029c22d8b33068e3dba044c093046a001c0068c788083087c00d80410a8e3da42a385ed01be034c0d08089014200146a940a19926322c64385d7191902261118005197a34040e38ccc8083087c06f801900360a641cf817901a607bc2a981411eaa050c0208aad096a2a14050844b01c60d841b183d90b4e0e0450882bf01b6041c01d825f011210e2020c20d059e0534097804082870a2c12580071c6101060208143124e25141238005038907be06980df041a0e7c0d082cf047207ba0d0c019155a12d454280a108960f64230837d07a603540d08366847300340028cc7038e3302114c66f0cb5088e6e58da7038e364a10fc39f04373be407ac557027211dc2ab846502720064288843f094212ac22580f50ad60e3c24c82410d12140c19f864c841b0834644800d1909083600380051a99082e1058c83001232b2105c003000a347208dc54703ad034e10580d281b31c64395861081a7360c06980d90236069600c8df88237069408d86b10e3215e477a41a581a606942a985471ea9082e06c80d283970f3450185c2834b034c06c8ef88313060437e8182821709d47e540d38236042c02b8d5d0236034c08580570312155c2328019034a375c35983e70446198c3cf8378834b0e7c068821f00ae04bc35886a70e323d7c0e5828b027206920e5c3e70b6d069672489eb198d062608d80d30216015c0c48dd91c9e0a0c23341898236034c08580570416393a069c10b0aa6006408d805703123d540c28d5f01a607020c4c11b0312042c02b81c10032376402b839f034a0a2c2e386b104361c6471989eb19850696046821f034a110c24b857b05821db430541c188ca054a0d2c4590b1906260c4810b821600646fd410b8216046c34e8e53034a3bb2085c1391df1034e2328511087e134c0858fa10482190c1ad80d3064a17ac156410b8a22119421f84d30215046e00d811a80b31e2c1dd811300b229ca0d0c5370819054e246843e81b3119453886b30ed2119479e83a507b60ee424c86eb01b20e3c1f9411b9cc6046c23285570a2210fc24b8f3d07b6126455e856b071e054a0c4c39f02f1046e1cf81790235061e2a3812c8197112c065403180620efa07bc52101ed05ce225842882df0e1c1b3416d8392138208ec5590239059e2a1822882bf12cc1aa40bf817e070209fc4930dad00961e1802480af05a402b411d867e0a7a022c54d0089046e00d8e64822f09bc6e740f78236113a07ac035094210f426f83288143145c08e84a1065101c6722805780ae045c038800719f1015e0118117000e33ac08b8007001a015c67982f51955015e08b800700ae008c16780f50142004465b8007001a0e3438c86f91956004400a84511e9a0bbc24b8ce102120ccc07b84f319fd028601182cf022e015c00380a1000e04fc66b41558f2625f209fc28b071a1c5438b87270e720ce40b7826a80d701ac35f41178ba601c402b811700e2174c1d7869c822f00446f8409f94de09aa038c071013e010c0f08567042a02343ad8cf2813f01c407a82f5013d02860088cb6813f01c407a8a85155a120c222845900ae008c08b853f02f21dd4008813f02be0284006826f052a1ac4000870f0dc20e5c04f8109010611d42a584471ddd028605081a3000e055434e8d8a8143325c654828b0141057e267839519c207fc6f14155843a0f840b3413f9b72) (ReplayFast.packedGroup 6 0x36146c184b5155a0afc2ac844d1ee619ec28485a680c3039403082bd004d018602980611d8e33ac7648559029a079c2848ec080c3009c029800b1ce6023476440438a7e018a013cd77004e0394029800b06da3ad406386a30d9e1ac439586b30ed2050a013c00b01ca014c7718cf31cfa159c0218215045e078402e8eb50d621a8c38786cf02e2018401384d080bb0fac1f18ec280a7002c029829302663bcc1fb80fd00ea01ec02e81e7029901ee20e8d2f09923a1203ac4b3048a03c412e815e80bb06fc64084c919f9014e02980e5001633cc771859b096e0fb4183815907b60f2c0b682eb02dd014e0058ee3060e0f2c0938e7c80570f240e0400b8056001c029800b1929014e0158007001a0b3c64c8cbf0b5232e2005c02b00ba039403f807b04a6001c006800b00a63204655845100e9014e003800d19d60f8c67e857719561cac0298f4c811f023c172852480ff001c006800b06da01fc6408cab016e0f2c3b2845105c20ed203fcee3000e003412985a9195501ee0038cd6805701ec6ac807b00ba03940498d6705921acc3538d6f192a1e3c3938577092235fc0158d7b04463612015c38b03561b64015807f0ad1024e03d80930d4e1c9c2bb82931afd024e02e8d6700f7039403d82cf00ba025404c80930d621cac2bb82bd1d860a6476040999ce6335c1f186d91d163a0409582bb1d0d0256072807b059e01741b68e7d0126031a03dc09900f6025402e809b02e6389a04dc6a70e4e388c5178e27021e084a03dc09501321ac43958577012601ec2aa817302823bca04cc09500ba335c07280991d0e05cc745409987d61b64740854f0a7e23ac74540959c320a4c02e86b10e5639f42bb8ed680f70a4c777405f8a7201ea02ec05f000e325402f8007002e32dc072801700ba017c04d82cf012a0274003800b016a04bc05b8c8119fe33ac090822f0f460f8c0ef88090582340c35685dd01310276003833319d5026e02e80e506da068404ac25300bf017c02e80e50136025404e8d810aaa36146c183ef02820cd205bc53703ad02761998d6e812b026c02f8094813735dc02fc05f00ba03941b6809d059e068404d409d80be017400b80e506da02740d084510d561bdc7a682ef016e125c0848266813b039402f809d06da031e7718ee11db615640a080e6813b017c02e809b832e167c7718ee10cd20cd476d405f80ba03941f583c508b23d5c02f86b30ed21d5c1f58eb519e60bcc14e405f8b3e33cc36c816e80bb0494072805d00be35dc15182bf16fe1e8a02fc09d00bb017c072805d0136031c6e48db919560f8c36c8dcf06be3dca063c26f016f2d440f087a3057a3b0a04dcdc1013616742cc8ede81371ac4387816f0b1233ca02ec05d016e062c6c7405d8b3e005c072836d03fe04cc0638d051b9e1a8c367826f1bf6352c5a8812f00ba026a0ffcdc1031709bc2cf8cf30aca05be3348ed0816f04cc713405f81ca176402f809d057e35da04ecd77012b04cc6c2405f81ca005c02f86b303161aac3ab876907121b8c04a80b70a6e167414e8369088a37ec6dc8219013902de04a80b707d61b6414a86691d7502de1f586d903160e243598769002e13041b48367088a0ee43e88db503fe379204accf3052a33aa02fc0e5002e0db417b80950266031c71383eb1bf604bc02f8d4a812b38642ec801706da1acc0c58757071202dc04a80c7095a0b8a05bc3eb0db213040b78369088a02dc68b81ff1a4102de1dc805f0aea04bc05b42f799e604cc68242f581323be2179c6d909810afe6b782951b01086e18686bd0ab5073608c821a835f11f402640e581ca06bc75840fd896605744f282a9090e23ba063c59f079614b406383b5159a0b840d081cd0601031e2cf83cb0a5a0afc1da86dd05e613dc07e8095045e031a15fc59f079614b41da86dd09ee22aa130c493073906be01280e51dc505d629f885281cb03d40728e3681cf19ec2ca85590256005c14b853b0636101c2d383310706039a072c0f51ada06bc15f817501ea039474a8261059e0bd418b853f1ee50bd6006800705fd098618482231d5103960d782bf01ea05d413082f51d36039417b42f5859e0c2475485431ee5098613082bf01ea0bd40ba42ff99b6039465042f585fe0c84167800d000e328417a8cda86430bfc16783178d621acc353872b0ed23d7c0a18eaa85ff0bfc6704261857e03d474a41af81ea34cc15f80f5035e153c2848260835f03d40d7817484c3098474a83bb1d5105ce7b984b102e60bb215fc0f5057d0c3e2ad848f01490c262bb8ce114561caa0d7cea319c234cc0d58a2b035d0bfe00380931d5509866998ce10aea3aa20bac17504c109ae1358d9a82eb05d473582f9804a39f20bac01b02ea167433482f7899e33842b28ea2857f04cc74d417582ea006c74d417582ea00940998e9482eb0bdc0ba82be83d700946f141758ab23d3428484970016009475483bb03d60e943af86c90d4a00fc0ba810904da3cb217bc39f004a0bdc16780171bc6005c2288f4d092e0094177810919c2001c3db8d6c85ef0094072808d1a510b6e006829483ff09bc0ff42d98d620bfa15fc0251d5d0aee1f080070b950ac600584ea855b0f843c5429f94363b820e3c4ad038d0a662aa81408513002c0068d1e85070b6c17c8506835f1c3c0d740a18142161213dc5290c86))) (q (q (ReplayFast.packedGroup 6 0xa2c01880b9059211645428108807f009401f4043805a006405b8dcf1df234147768043000a389c13182c91b0a00c40088dfa816f00646e780251d6202dc77c8d051dee00140d486b30e9a1d5c3c7812082bf00140048c7c82b700140048c80829b19fc4314045808a27d403e89f9002a19c2001cca10006344a09dc99b165500c652186a315161b8c3638030821f151c307410b8a8e062418188cd11ae0daa07fc009000632aa055c0ab0535036e06d856c81f300246a540e5803236e46e680b71ed6372206ccd6f016e042a016c547005a341466b8cf3004a009c675803f99c2340c05b80e4805b151c0168019004a036401f8e7c81b300140018d16807f072c0778f69004a1ac406c80151ae900b600c802d01fe3a2c7448f6b1cfa009c7358e87022a39ca016c019007e04ec01680050006346a016c02d004e166c35880e30e3234f476e8a3f02ce15f476a810f13d500b60e580190d66000435887950d8a1c6406c8eab1d86360477a8d471b9203e40d683dd029a3ba40168011020d053662f855f147e163c77781e903de06941dd85ad058a0b0c10b8f5082871ac406c806e827700642ec812b1ed6082c0e5820b00021b14757810b1dd6373401680111bf100fe00c803f0262038c77b4131800a000c68f403f807e04be2cb80cc807f176477c8eb11d92373c6a58c710cca282c0028ef30d66000438c879303d207bc0d287690d9209a416282c3042e27ac01f410f84d207ba013c10f004e0bb2092cf6b1ddd04561f0820d0a19042e6c08f6b1b0504267118f6b1c49041e6fb8f6b1bf104161e784b3024a083c3798187020900fe07c803e81ff00140018d1081f30a1c0d3818c807f0eec3c5803f07ba3d442d786911522056a077c0251dc503967b58cfe81c71ac438c821d01c6063a06dc6e30d5103367b18ef88113022437640b583ee04645228621119604ea057c32d020e03fc342824a8157146427a856e8153077c08581da814f0d241a382770406106204ac1190da61e6a048c2771f6d022623c8f7480e33aac7b58eae80df3b847b58eda80d33b8408a8e9a808b01144fc806913e9017e0a486be808f03cc0bf40378b3a0b4c33f8036808b09444fc89f513fe06f201cc2df062a096201bc22b0cc1006601c80570032075c2a383ef08a210fc7a680b5006d008622e8020806f00a40128e511c6e11740e2802180aa0fec0b280ae803300e403880390a8e3b840108e9b0aae3e1c73e806f022a00647b58cf31d6a3b4476b8edb0b0e1c5454780151aed006601080391d363b844d58e7d003200540554019806e0e4c2a680e508da114c3248731037200647b78a65008a10bc0b184550a8e011c2e785630cde14042ca82410d0203e43008131063e196a023c0a701dd00de2a585471ed603bc08480e508da0064044816108aa3dbc2e7824f0cfa140407c863909ee0c7404a4021830a034c01c85471dc23dac01085ed00be39f476d80b71d69008601c85471dc23dac01b836d012239f406680cf004234fc76d8ed11d6a0f840238cf2812300e477085471ed634fc76d821d016e3ad42cd816701221c0c76b83b901b63b42010c59d01220f1c1e180b3025e07c40b186db04c202a413a8021054a182a097c519038d03ee2ca823301f6076a094c59b04f1020e00881190106049c0b180a2824f0f4c18840fb8b2a3dac51f82df062a150c12c40cd8c42039409380cd1f2600ca05bc54707c203643aa876706e2105454b4037807200dc02b80290a8e17b47708f6b00be151c73e8d771db63ad41bf80d880bf017c47540a787ae0ffa01bc0a71a7e35dc67980371da1029e0538e7d015734fc6bb8cf30006098a053c03900ae00a44d58ee080733b8c08d803881470c34051855a81270f3c05b80aa80733b8c0a680a708a200e40088143068e086c17a40399ca63b8c05a812f1dc605340538451004a3d5c094801101ee00e407d848501260e7207dc3650df61c1c17440399dc60534094801102860d1c7a6845105de03ec07b8f5708ba118c01a815f06ca10d401c8073042a08dc2e38dfa82bf3b8c0a68f4d092e029c11b83b91e563b22094cee3029a0bd4053c0b708a20f3c00883f70286029c055c3cb00721d92053c347014e04a415a80aa829b3b8c0c28ef908a2009434b801c82871144178872f1edd04be1f78ee2824f07c40dc817e824b060c7e6818904aa0412090c2850aa206a41c582e7140d042e0f882d1006504262a5827a8087009402140f1804a11aa073c52302f103960dd810a819705a400540c78026002a014c0291ab902ee12484bb171d0276165827080530274014800b048502767238029804a38dc00580291ca6008c717409b8b2e154429d809b06ae14a41e181ec8137112c1b181ec80530714012800b1ca215440a08e53052e16547b5845908d2117403a8497096a01542998029062638ac6ea812f017502660e28e36812b142411440938a3611d2031c5cd00e9002e031800b1ab901d633d80750881018e031800b1ca501fe11e8d2480c7039400581c50aaa16547288299025614ec722867b02a605cc22c8e3f0a66125c031407b87c6107a031c2a90b4d01861dd850e804f1134258884309fe032a005c00b00c2009c003800d046e0734655406184a6009a029c25b0091009e030802700a6002c03180e480eb0b1c26e85a680c7) (ReplayFast.packedGroup 6 0x24403780e700921464257879b02020b540a38009014a09d4079803300a6011a024c1190092058c01a830d01ba028a024c3d3009610d40564015803a005435f82d71dc500560248015003a046403080bd028e031406180a502c60bec1e981f703e63dfc0258a0d056e250c0844061802a07940374049861a156c15a8049027e019c36d81fb04350126186855b056a0054038801d02321afc08082d705960b4411c803300c607cc0e183d30912012403c82a7017e076c29c8432802b01c400e8119002201ac0308101002a08e422a851c80c301c400e806b00c20b2c08c8127029601940b18f470435005603f8011003a01ac03880610026006408c812703fa005408082390972147427b84f900e6021404081f703aa180407c40818026006400a89e3066e0d8c05a80f880ff01c400e806b00c20744123406b8ace0b5c035407183c601be771801d88a2046400e801105dd007608c801d002e0bba00ec30d004a0074060843e80cf02f408c804900ca013c7b78341029d018e08c804b04ae278a030c1190f361afc27d84b90a42134c18680bd0a39010e06c80950a82029a004c0d11edd001e73280071c5e151c0218e611ed6398a003c0431cc2001c73185510281001e7318e5b1cbe010c73080071c12399425a80b6800f002472a81e71996001c1f2404380c6009472b80611c5e010c0378e5880c7034c030c0611996396c2a38e65004e075c72c80711b490026004806181be395a004c0631cb6399404e8e2f1cc2043472c807f1ac60ccc2a38da50bda019c6938e5f00120182031c59900c63d8c731406380fe358c0868e591cb6009472b8e651cc60a5c2a1806280ff023406f8e57021a39640408d2700fe398471780cf1cbe0eec15689d10ed20e2435986db1cb600242288da4811b399407d8e628103396c040808d1c11020608a8e2f1cb602cc19b81e101d2332c0038a2b16a21c3c1368081136611447968e5d0e3a3f42046c08d1cc904562a385ed1cc9043e0998e5a821b396c021c1331cc900ae015854300860a4a084c6351dc103e605981c51c5103de2948649022103d6587845101ee0eaa072c1e707c9038e6bb800b1b09036e25983f702b203f408240d981220252005c00b004a35b2005cd8301b2036c0998d811ade0f8400585470996075c64a8d7b082e354206dc0d90016151c7b940d99ac6035601680570051034615a82b90301032606387a3045e077c06485550d720432011c02d004501d607582cd0845015606a803900ae00b471a403980ae00b40e2859500520cdc11980d901b6034416f83151ec600e403a857300aa117437740d1805a034206dc02d030a034a06cc057005a071401483370466394433285bf05bd035601680f500ae00b471b40cd801a015c0038019195d032e4048a671f1902e60168e4b00ae3bb205bc0751ed502ce04e80b18026032a04ec0df00fe396473281690266034a04bc54b02e901fe7308e5702d2034c037c33305b63692034c0571dc5008602b802d01323dac095854300ea054c21d8020807f0a2403f403187c61d5c3b481990f1100b600c802d004a00c46e0402d807e151c00c8031195636cc68d802d1b9e16747c38dcd0e3e15446e281351b9100c6016803100d207dc0594069805a00c42cf806900de1c7c7704069805a033c04b8d3f006200b405880b3078e0ee40f0880900d238641408ee2812f00c404b809d026600c401680b10166284c7768ef71de60ee40f08154813b00c40998031016e3be204bc0271a9501be01680310b3e1c7c0138ef880d3002454440458c1a232c31e4031808a00c40168019012e3b8a022c0311d6a00b40188547008a00c42a38d3f001204540378ee2808b3b8c77085c11d3500c60228031005a151c2f68ec8808b00b400c80670a8e00c469b8009005a3b240468e13008a09b47e6819f04ca1d32022c0db088a0da41b58235088100c6018803f817200b2018c031004a00b400c854702b601a4033809d008a3aa408a803e808b0094016801907760334708859d008a0002066c3bb005a16742a38019022a000408480458d920114786409d8a8e009469981151a923dac6a340698a8e00b40128ef91d623d9406a40678a8e01a2018c02d004a02340c2801900ce00c475840678a8e07dc30688cb030e076413e886d00ce0272018c02d0a8e023401880cd01ab045477b40cd805a023407c4031805a023401840b983ee00640c285471f1a061c46586ff04fa21b4033827080d307e41508187056621cc13e404583c2061c0ee40318b32151c06640278a8e009a016c03100d2011401640b78a8e19da034c54700d1021e0128eb080d302dc043803100d23b8c05bc031005a021c01281291d61021e018802d02523b8c0188133005a021c018404380863c4a043c019025e3bcc1e58f13079e1b3407e8ef700860e240438d8506323bb2043c191011d010e22580fd079e0f2c1fe88ef0602021c1d64031806239cc01882f9008501f603e820707ae06bc06a4071800a0452021c031003236bc021854700623a247358cd71ed6001408a8e8680873a2c018c0310a8e00647648ec719d636e47b5800501c63b0a018c547006233cc00c8dc11dc600140a140318a8e00c201fc1251de100c60218025003200c40728db28063010c012803f000a043c0e58071000a043c06c8011020e)) (q (ReplayFast.packedGroup 6 0x3400180c7000200140098019057a3b1a002cd03000a0034063811b1b99000600e800d018e00042a381d700c10076000800d018e151c0eb81331ee603fc000800302b6351c68d83331a6d00060068003018e00042a2801d004604cc7b98ec7052a3bd2011c0011df200760068003018e15142ac84cb0f521994055800f089a112c01a83d1060a02b4102820107120a3410480410c6900060008023003a3bcc0998ec0804700c474581331ce5007600680c70a8e0004358872b003a00c427781370582008c099811b001e384c085844d096a004c08180cb08ad008e358872b003a04dc000800d018e151c01881d71d92041471340018006007400680c7030a00c42a380230bb23dcc77980011d15008e0018023052a3bba011c0030d4e0e14006818500620ab474380018d4e0e1400086c90d621e4c39581e9077601642778113026e1e2c2d8803d074a0b141ef84c5047e089424d87790e6900760068003018e352c01385471ee634dc14a8d468007014c0014019806202041e58093079e02b40478435084e0eb44774003806201c400180251a66003400c8013003a008c03e8019001a0094758811b19c23aa40718f73007636cc7558ea3139208841f385b88047151c00c401d804a3a5200cc01d04bd000e043800d00463dcc00e802b004a3abc043811b001a009c01283a91d52009474a8019005e00940018087001a0164009800a8057009404c40238a8e031c006401d8162003200cc03100e100360228007006e001c00e8007003201140158033004600c47458e271b9e003401c4033806200b42598033004603f474582b11a9500ce014847b038900ae0228007008600ac011802d003200fc019802906960712019c0230d621c6434e85910b460a2c58f81a30a2a14ec0ab804b006632fa025c0311d061c0c7464045800e011401880551d1501160228043000e012c027802d1991013e02b804f1dee13c477982d9001a00646e7404f80ae0a2c01685c90bae0a4400682cf1a9600246e7404b805a332400c80571b9e15c405c4045800e01dc00e40438086379c0998dfa8077151c01d40438086151c0f58dfb03ae3634083821f196d010e063800700ca007201dcf73008500e602b80e51bea00ce1f2828b00e900c60108019006600ec02280210072015c6e7877b006100ee0718011007200ec0328020808b00e40108057010d00ee010803900ae006414581170676341201cc021007600b401c8e528077008401681c9004a015471c4033804200ec0118ef90076008400c809b006500ee010803b00ae3b2201dc021005a38fa01bc023010d00ce019803700da008201bc02100463ac2019c033004200b40e2800d0b3e0dd40108023073e072403780b880670084016826b00ae373a010c0070096013c0108085006606cc0c082ab0e22066c0e9853a8067012c010808503ea001c0318227009e00dc022808b019e005c00d805f00ce038403c803300fe08b401d853904fa06040ca80831bf6373c2078d8500b63412041c32b01050086027804b00c6001c01b80450036017c04481d100420e847638d8304161a9c35183851e160a747574021800e02240ea804b009e0082044c04f006e04b402540798096001c2cc87a306f601e2042c04f0096001c0bf819303b1018e009800680c304c4682404f8a8e012a01bc04b000e089c01b81f700122264009804f023e018c13a806704fe14e40308ef880c7012c0fb80070c1a05f429b852f046100de0038013010a018c770804b0a8e001c2ac804b0036033c113805f0c4204f4146822d002e0b4401b8273015d02160038017000e012c042872100c602241a38f770dda0abc00d80d71dc10226025808500c6017c7ba808906160bf431081230a6e02ec77140858096018c13a800700ce3b8a01dc89901da0a3c01d4061800e012c1138033045a0a3c431819d06460182031c04b000e018c2a3813c80c7001c02580cf002e017c19e833f00c603d404440638096001c00b833d067e08b40318067011a076c44c817f03b214e40ca8084811b012c003833f00ce08b40bb808d0a7206741478ef8811b012c0038017067a0cfc11680630043019c01040638a6e018c0ed817b01110216191808390c63be201dc03b0a8206d42a780a10cce03dc53a403b8a8200ec4dc86670221017e02f8e65021e017e02f80c6807706cc2a7803a8103057406d406380c602a2024c33f009100de19e803680ff03ac06340798b320322015c02b039d0106020864680eb027c0b5869c80e73b8c4758eb4803b00940168e53003a3942038c0251cd501be7458ef9012e3b22036c02301dd01ae11d824d03621c12033c2270b3a01d2032c0571bf5018e0fa813880c305dc0ec405f80c204cc02f40618b3e151c010405f8b3e151c14f40538266021a025c0c7000d01262ac828f0299000e0af80028087075c44c836f0a9e06d4111859d1f9a226c107821104fa064430b803b9372160a010ca1b1df1007601080d48013002400e8015818e034a004c0150232002401d879b020205240a28083050500ee01d84af00dd00ee00e803b094a3b8a01dc04913c60024025808500a6010c00e84b9006a0c3c13a803b00be03ca025c1190096012626a804880a7002408c81268087014c0048013002a0464080804300da0fb2029c01d096e3b8a004c1190a8e) (ReplayFast.packedGroup 4 0x5802d000e000c06385470036004c00280e3001e00040068ee11dc600442ac8f6b11d6002402e8e190b023b6a007c0170039000e00080c70a8e005400980030c7a3b847718151001e0122001c001018e006400080c700263b84771800f000500560098015018e151c008c0011aee3b847718559003e004200ec0011bd90046000800d19e60074008807b1a7d0076000807280330e84770401580360012008c0011dad00360008011001a01a4010401180020034010802d1c8900360008e7c8017000400a400580023a6a001c0c70a8e007c7b58049030a008416e80c70a8e08c411d806b069e011a000c0050002000c06a800a800b000c0028001001a038a002c001000a00a2007c541036a06dc1b7400180220002006c0cd04c5002e0188e8a800b00b4001c007002e000600680c70006132c00680010236031a000c00d018e151c0028003001a000408e85590156031c29d81510422003c09d844b01e20f4c056843500160d44028828c80173bec2f983a101e60132002c00d018e151c0028003001a031c00085590a7602ac009803103ae003c00c844b0b4203c402483d302a202b4108843504760e8407983f0800b000400680c7002601f2001c00d0026000c0058d868007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27517 : (runProg 6 (evenMask 217) (s27517,get4 s27517 0) p27517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h25 h50 h57 h67 h68 h89 h98 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u41 := (R u57 (R u49 (R u25 Z2913 25) 49) 57)
  have good : Claims4 f s27517 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4762,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1134,Z5562,Z1134,Z1134⟩,⟨Z2017,Z6586,Z2017,Z2017⟩,⟨Z2837,(R Z7404 u41 41),Z2837,Z2837⟩⟩,⟨⟨Z378,Z4961,Z378,Z378⟩,⟨(R (R Z1358 u89 89) u122 122),Z5832,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u48 Z2261 48),(R (R (R Z6728 u58 58) u68 68) u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3251,(R (R Z7675 u58 58) u122 122),Z3251,Z3251⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5144,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R (R Z6092 u58 58) u122 122),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2434 112),(R (R Z6879 u59 59) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3456⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5298,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u67 Z1809 67),Z6298,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨Z2675,(R (R Z7167 u58 58) u122 122),Z2675,Z2675⟩,Z3759⟩⟩,⟨⟨⟨Z156,Z4793,Z156,Z156⟩,⟨Z1164,Z5649,Z1164,Z1164⟩,⟨(R u48 Z2048 48),(R Z6624 u59 59),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,(R (R Z7480 u58 58) u122 122),Z3032,Z3032⟩⟩,⟨⟨Z498,Z5043,Z498,Z498⟩,⟨(R u32 Z1425 32),(R Z5951 u61 61),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2328,(R Z6755 u68 68),Z2328,Z2328⟩,⟨Z3318,Z7783,Z3318,Z3318⟩⟩,⟨⟨Z715,Z5186,Z715,Z715⟩,⟨(R u96 Z1601 96),(R Z6142 u41 41),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2477 112),(R Z6925 u41 41),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3515⟩,⟨⟨Z991,Z5341,Z991,Z991⟩,⟨(R (R Z1893 u5 5) u33 33),Z6350,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2731,(R Z7214 u61 61),Z2731,Z2731⟩,Z3827⟩⟩,⟨⟨⟨Z287,Z4840,Z287,Z287⟩,⟨(R u32 Z1212 32),Z5702,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6658,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R Z3078 u58 58),(R Z7544 u59 59),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R u67 Z547 67),Z5067,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1466,(R Z6000 u68 68),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R Z6793 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R (R Z7809 u58 58) u122 122),Z3339,Z3339⟩⟩,⟨⟨Z748,Z5230,Z748,Z748⟩,⟨(R u96 Z1645 96),Z6180,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2552 113),(R (R Z7020 u41 41) u59 59),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩,⟨⟨(R Z1038 u68 68),Z5405,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1950 u34 34),(R Z6424 u41 41),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2774,(R (R (R Z7275 u41 41) u58 58) u122 122),Z2774,Z2774⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4916,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1250,Z5765,Z1250,Z1250⟩,⟨Z2226,(R (R Z6690 u58 58) u122 122),Z2226,Z2226⟩,⟨(R Z3157 u121 121),(R (R Z7627 u58 58) u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z612 u68 68),Z5104,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1517 u89 89),Z6042,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2389 112),(R (R (R Z6853 u58 58) u68 68) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3412,(R (R (R (R Z7830 u41 41) u58 58) u59 59) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5264,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1752 98),Z6246,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2645,Z7099,Z2645,Z2645⟩,Z3663⟩,⟨⟨Z1095,Z5486,Z1095,Z1095⟩,⟨Z1989,(R Z6466 u41 41),Z1989,Z1989⟩,⟨Z2807,Z7366,Z2807,Z2807⟩,Z4737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4768,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1142,Z5574,Z1142,Z1142⟩,⟨Z2021,(R Z6596 u59 59),Z2021,Z2021⟩,⟨Z2841,(R (R Z7420 u58 58) u122 122),Z2841,Z2841⟩⟩,⟨⟨Z395,Z4992,Z395,Z395⟩,⟨(R u25 Z1371 25),Z5837,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2275 112),(R Z6734 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3261,(R (R (R Z7685 u58 58) u59 59) u122 122),Z3261,Z3261⟩⟩,⟨⟨Z671,Z5148,Z671,Z671⟩,⟨(R u96 Z1560 96),Z6108,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2456 48),(R Z6894 u41 41),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3488⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5304,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1818,Z6318,Z1818,Z1818⟩,⟨Z2679,Z7180,Z2679,Z2679⟩,Z3763⟩⟩,⟨⟨⟨Z161,Z4804,Z161,Z161⟩,⟨Z1177,Z5668,Z1177,Z1177⟩,⟨(R u112 Z2064 112),(R Z6632 u41 41),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3043,Z7492,Z3043,Z3043⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5053,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1432 32),(R Z5962 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2333,(R Z6760 u68 68),Z2333,Z2333⟩,⟨Z3322,(R (R Z7788 u58 58) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z721,Z5197,Z721,Z721⟩,⟨(R u96 Z1607 96),Z6150,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2481 112),Z6973,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3522⟩,⟨⟨Z999,Z5357,Z999,Z999⟩,⟨Z1899,Z6378,Z1899,Z1899⟩,⟨Z2750,Z7230,Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4860,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1219 32),Z5712,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6666 u59 59),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R Z3101 u122 122),Z7553,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z561 u73 73),Z5071,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u25 Z1483 25),(R Z6012 u68 68),(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨(R u48 Z2360 48),(R (R (R Z6803 u58 58) u68 68) u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3372,(R (R (R Z7816 u58 58) u61 61) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z764,Z5247,Z764,Z764⟩,⟨(R u96 Z1649 96),Z6200,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2602 113),(R (R (R Z7034 u58 58) u59 59) u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩,⟨⟨Z1042,Z5417,Z1042,Z1042⟩,⟨(R u98 Z1956 98),Z6434,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2778,(R (R Z7287 u58 58) u122 122),Z2778,Z2778⟩,Z3877⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4927,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u57 (R u25 Z1267 25) 57),Z5785,(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,⟨Z2231,(R Z6698 u61 61),Z2231,Z2231⟩,⟨(R Z3184 u58 58),Z7652,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z618,Z5116,Z618,Z618⟩,⟨(R u32 Z1522 32),Z6056,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2404 48),(R Z6859 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7837 u58 58) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z883,Z5269,Z883,Z883⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z6268 u41 41),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7116 u59 59),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3670⟩,⟨⟨Z1105,Z5526,Z1105,Z1105⟩,⟨Z1994,Z6478,Z1994,Z1994⟩,⟨Z2820,(R Z7375 u59 59),Z2820,Z2820⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4774,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1146,Z5585,Z1146,Z1146⟩,⟨Z2027,Z6606,Z2027,Z2027⟩,⟨Z2867,(R (R Z7458 u58 58) u122 122),Z2867,Z2867⟩⟩,⟨⟨(R Z405 u68 68),Z5001,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1406,Z5862,Z1406,Z1406⟩,⟨(R u112 Z2285 112),(R Z6742 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7771,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z679,Z5160,Z679,Z679⟩,⟨(R u32 Z1575 32),Z6118,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2466 48),Z6905,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3498⟩,⟨⟨Z967,Z5312,Z967,Z967⟩,⟨(R u98 Z1846 98),Z6332,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2713 113),(R (R Z7199 u58 58) u122 122),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3810⟩⟩,⟨⟨⟨Z258,Z4812,Z258,Z258⟩,⟨Z1188,Z5681,Z1188,Z1188⟩,⟨(R u112 Z2071 112),(R Z6640 u41 41),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u121 121),(R Z7499 u59 59),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z519,Z5059,Z519,Z519⟩,⟨(R u96 Z1446 96),(R Z5974 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2338,(R Z6767 u68 68),Z2338,Z2338⟩,⟨Z3326,(R (R (R Z7795 u58 58) u61 61) u122 122),Z3326,Z3326⟩⟩,⟨⟨Z736,Z5211,Z736,Z736⟩,⟨(R u32 Z1628 32),(R (R Z6158 u58 58) u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2485 112),Z7001,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3533⟩,⟨⟨Z1016,Z5368,Z1016,Z1016⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6396 u59 59),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7257,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3859⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4875,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1235 96),Z5728,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2171 98),Z6674,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3145,(R (R (R Z7564 u58 58) u59 59) u122 122),Z3145,Z3145⟩⟩,⟨⟨Z573,Z5083,Z573,Z573⟩,⟨Z1506,(R (R (R Z6020 u58 58) u68 68) u122 122),Z1506,Z1506⟩,⟨(R u48 Z2364 48),(R Z6821 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,(R (R (R Z7820 u41 41) u58 58) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z773,Z5254,Z773,Z773⟩,⟨(R u96 Z1653 96),Z6216,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2612 113),(R (R Z7050 u58 58) u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3644⟩,⟨⟨Z1070,Z5430,Z1070,Z1070⟩,⟨(R u98 Z1962 98),(R Z6442 u59 59),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2783,(R (R Z7304 u58 58) u122 122),Z2783,Z2783⟩,Z3881⟩⟩,⟨⟨⟨Z346,Z4933,Z346,Z346⟩,⟨Z1324,Z5795,Z1324,Z1324⟩,⟨Z2237,(R (R (R Z6705 u58 58) u61 61) u122 122),Z2237,Z2237⟩,⟨Z3211,Z7663,Z3211,Z3211⟩⟩,⟨⟨Z634,Z5133,Z634,Z634⟩,⟨(R u32 Z1532 32),Z6072,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2410 48),(R (R Z6864 u41 41) u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,(R (R (R Z7846 u58 58) u59 59) u122 122),Z3439,Z3439⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5280,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6280,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2664,(R Z7151 u61 61),Z2664,Z2664⟩,Z3679⟩,⟨⟨Z1122,Z5537,Z1122,Z1122⟩,⟨Z2004,(R Z6488 u59 59),Z2004,Z2004⟩,⟨Z2827,(R (R Z7385 u58 58) u122 122),Z2827,Z2827⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4780,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1155,Z5596,Z1155,Z1155⟩,⟨(R u48 Z2039 48),Z6616,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2891,(R (R (R Z7471 u41 41) u58 58) u122 122),Z2891,Z2891⟩⟩,⟨⟨Z472,Z5028,Z472,Z472⟩,⟨(R Z1410 u89 89),Z5872,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2310,(R Z6749 u68 68),Z2310,Z2310⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7776 u41 41),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z702,Z5178,Z702,Z702⟩,⟨(R u32 Z1581 32),Z6134,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2473 112),Z6911,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3505⟩,⟨⟨(R u67 Z979 67),Z5334,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u98 Z1856 98),(R (R Z6340 u58 58) u122 122),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2720 113),Z7209,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3821⟩⟩,⟨⟨⟨Z265,Z4818,Z265,Z265⟩,⟨Z1196,Z5693,Z1196,Z1196⟩,⟨Z2079,(R (R Z6648 u41 41) u59 59),Z2079,Z2079⟩,⟨(R Z3051 u121 121),(R Z7538 u61 61),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5063,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),(R Z5982 u68 68),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2342,(R (R Z6786 u41 41) u68 68),Z2342,Z2342⟩,⟨Z3333,Z7804,Z3333,Z3333⟩⟩,⟨⟨Z740,Z5223,Z740,Z740⟩,⟨(R u32 Z1636 32),(R Z6166 u61 61),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2511 113),(R Z7016 u41 41),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3559⟩,⟨⟨Z1028,Z5391,Z1028,Z1028⟩,⟨Z1924,Z6416,Z1924,Z1924⟩,⟨Z2769,(R (R Z7269 u58 58) u122 122),Z2769,Z2769⟩,Z3863⟩⟩,⟨⟨⟨Z310,Z4906,Z310,Z310⟩,⟨(R u96 Z1242 96),Z5745,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2189,(R Z6684 u59 59),Z2189,Z2189⟩,⟨(R Z3153 u121 121),(R (R Z7609 u58 58) u122 122),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z590,Z5094,Z590,Z590⟩,⟨(R Z1513 u89 89),(R (R Z6028 u61 61) u68 68),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2378 112),(R Z6848 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3394,(R (R Z7825 u41 41) u59 59),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5260,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6230 u61 61),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2616 113),(R (R Z7079 u58 58) u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3654⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5473,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1974,Z6458,Z1974,Z1974⟩,⟨Z2787,(R Z7318 u59 59),Z2787,Z2787⟩,Z3886⟩⟩,⟨⟨⟨Z359,Z4946,Z359,Z359⟩,⟨(R Z1354 u89 89),Z5815,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2254 48),(R Z6714 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3236 u59 59),(R Z7668 u41 41),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5140,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z6080,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6871 u58 58) u68 68) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3447,(R (R (R (R Z7852 u58 58) u59 59) u61 61) u122 122),Z3447,Z3447⟩⟩,⟨⟨Z922,Z5288,Z922,Z922⟩,⟨Z1797,(R Z6288 u59 59),Z1797,Z1797⟩,⟨Z2671,(R (R Z7156 u41 41) u59 59),Z2671,Z2671⟩,Z3735⟩,⟨⟨Z1128,Z5550,Z1128,Z1128⟩,⟨Z2010,(R Z6574 u41 41),Z2010,Z2010⟩,⟨Z2833,(R (R (R Z7395 u58 58) u59 59) u122 122),Z2833,Z2833⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z5563,Z1138,Z1138⟩,⟨Z2018,Z6588,Z2018,Z2018⟩,⟨Z2838,Z7406,Z2838,Z2838⟩⟩,⟨⟨Z379,Z4971,Z379,Z379⟩,⟨(R Z1359 u122 122),Z5833,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2269 112),(R (R Z6729 u59 59) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3255,(R Z7677 u61 61),Z3255,Z3255⟩⟩,⟨⟨(R Z668 u69 69),Z5145,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1557 96),(R Z6096 u59 59),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2435 112),(R (R (R (R Z6881 u58 58) u59 59) u68 68) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3460⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5299,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u67 Z1810 67),Z6300,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨Z2676,(R (R (R Z7170 u58 58) u59 59) u122 122),Z2676,Z2676⟩,Z3760⟩⟩,⟨⟨⟨Z158,Z4799,Z158,Z158⟩,⟨Z1167,Z5658,Z1167,Z1167⟩,⟨(R u48 Z2050 48),(R Z6626 u61 61),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3034,(R (R Z7483 u58 58) u122 122),Z3034,Z3034⟩⟩,⟨⟨Z501,Z5046,Z501,Z501⟩,⟨(R u32 Z1426 32),(R Z5954 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2329,(R Z6756 u68 68),Z2329,Z2329⟩,⟨Z3319,(R (R Z7784 u58 58) u122 122),Z3319,Z3319⟩⟩,⟨⟨Z716,Z5189,Z716,Z716⟩,⟨(R u96 Z1602 96),(R Z6144 u41 41),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2478 112),(R Z6952 u41 41),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3517⟩,⟨⟨Z992,Z5345,Z992,Z992⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6352,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2734,Z7221,Z2734,Z2734⟩,Z3828⟩⟩,⟨⟨⟨Z288,Z4848,Z288,Z288⟩,⟨(R u32 Z1215 32),Z5704,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6660,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3086,(R Z7547 u41 41),Z3086,Z3086⟩⟩,⟨⟨(R u67 Z555 67),Z5068,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u25 Z1471 25),(R (R Z6002 u41 41) u68 68),(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨(R u48 Z2350 48),(R Z6794 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R (R Z7812 u58 58) u122 122),Z3341,Z3341⟩⟩,⟨⟨Z749,Z5231,Z749,Z749⟩,⟨(R u96 Z1646 96),Z6182,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 (R u98 Z2554 98) 113),(R (R Z7024 u58 58) u122 122),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3614⟩,⟨⟨(R Z1039 u68 68),Z5412,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u98 Z1951 98),Z6426,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2775,(R (R Z7276 u41 41) u59 59),Z2775,Z2775⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4921,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u25 Z1255 25),Z5767,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2227,(R (R Z6692 u58 58) u122 122),Z2227,Z2227⟩,⟨Z3158,(R (R (R Z7630 u58 58) u59 59) u122 122),Z3158,Z3158⟩⟩,⟨⟨(R Z613 u68 68),Z5106,(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1518 u89 89),Z6050,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2390 112),(R (R Z6854 u59 59) u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3417,(R (R (R (R Z7831 u41 41) u58 58) u61 61) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5265,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1755 98),Z6248,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2646,(R (R Z7104 u58 58) u122 122),Z2646,Z2646⟩,Z3665⟩,⟨⟨Z1100,Z5487,Z1100,Z1100⟩,⟨Z1990,Z6470,Z1990,Z1990⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7367 u58 58) u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1143,Z5581,Z1143,Z1143⟩,⟨Z2024,(R Z6598 u61 61),Z2024,Z2024⟩,⟨Z2864,(R Z7427 u41 41),Z2864,Z2864⟩⟩,⟨⟨(R Z400 u68 68),Z4994,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u25 Z1374 25),Z5849,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u112 Z2279 112),(R Z6735 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3262,(R (R (R Z7686 u58 58) u61 61) u122 122),Z3262,Z3262⟩⟩,⟨⟨Z676,Z5149,Z676,Z676⟩,⟨(R u96 Z1561 96),Z6110,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2457 48),Z6895,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3489⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5305,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R Z6322 u41 41),Z1828,Z1828⟩,⟨Z2680,Z7184,Z2680,Z2680⟩,Z3764⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4805,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1178,Z5669,Z1178,Z1178⟩,⟨(R u112 Z2065 112),(R Z6634 u41 41),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,Z7493,Z3044,Z3044⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5056,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),(R Z5966 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2334,(R (R (R Z6761 u58 58) u68 68) u122 122),Z2334,Z2334⟩,⟨Z3323,(R (R Z7791 u58 58) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z723,Z5198,Z723,Z723⟩,⟨(R u96 Z1608 96),Z6152,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2482 112),(R Z6975 u41 41),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3524⟩,⟨⟨Z1005,Z5359,Z1005,Z1005⟩,⟨Z1905,Z6380,Z1905,Z1905⟩,⟨Z2754,(R Z7231 u41 41),Z2754,Z2754⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4868,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1221 32),Z5720,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2164 98),(R Z6668 u59 59),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3103,(R (R Z7554 u58 58) u122 122),Z3103,Z3103⟩⟩,⟨⟨Z567,Z5072,Z567,Z567⟩,⟨Z1500,(R Z6014 u68 68),Z1500,Z1500⟩,⟨(R u48 Z2361 48),(R (R (R Z6815 u58 58) u68 68) u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3375,(R (R Z7817 u59 59) u61 61),Z3375,Z3375⟩⟩,⟨⟨Z765,Z5248,Z765,Z765⟩,⟨(R u96 Z1650 96),Z6202,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2603 113),(R (R (R Z7035 u58 58) u61 61) u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5422,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1957 98),Z6436,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2780,(R Z7288 u59 59),Z2780,Z2780⟩,Z3878⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4929,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5788,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2232,(R Z6700 u61 61),Z2232,Z2232⟩,⟨(R Z3207 u122 122),(R (R Z7657 u58 58) u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z621,Z5122,Z621,Z621⟩,⟨(R u32 Z1523 32),Z6066,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6860 u58 58) u68 68) u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R (R (R Z7840 u58 58) u59 59) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z894,Z5271,Z894,Z894⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6270,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7139,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3672⟩,⟨⟨Z1114,Z5528,Z1114,Z1114⟩,⟨Z1996,Z6480,Z1996,Z1996⟩,⟨Z2821,(R Z7378 u41 41),Z2821,Z2821⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4775,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1147,Z5586,Z1147,Z1147⟩,⟨Z2028,Z6608,Z2028,Z2028⟩,⟨Z2876,(R (R Z7465 u58 58) u122 122),Z2876,Z2876⟩⟩,⟨⟨Z459,Z5007,Z459,Z459⟩,⟨(R Z1407 u89 89),Z5865,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2286 112),(R Z6744 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7772,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z680,Z5164,Z680,Z680⟩,⟨(R u32 Z1576 32),Z6120,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2468 48),Z6908,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3500⟩,⟨⟨(R u67 Z968 67),Z5313,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u98 Z1847 98),Z6334,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2714 113),(R Z7200 u59 59),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩⟩,⟨⟨⟨Z261,Z4814,Z261,Z261⟩,⟨Z1190,Z5683,Z1190,Z1190⟩,⟨(R u112 Z2073 112),(R (R (R Z6642 u41 41) u58 58) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3048 u121 121),Z7506,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z522,Z5060,Z522,Z522⟩,⟨(R u96 Z1450 96),(R Z5976 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2339,(R Z6770 u68 68),Z2339,Z2339⟩,⟨Z3327,(R Z7797 u41 41),Z3327,Z3327⟩⟩,⟨⟨Z737,Z5213,Z737,Z737⟩,⟨(R u32 Z1629 32),(R (R Z6160 u58 58) u122 122),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2487 112),(R (R Z7006 u58 58) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3534⟩,⟨⟨Z1017,Z5374,Z1017,Z1017⟩,⟨(R (R Z1920 u69 69) u97 97),Z6402,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2763,(R (R Z7262 u58 58) u122 122),Z2763,Z2763⟩,Z3860⟩⟩,⟨⟨⟨Z300,Z4900,Z300,Z300⟩,⟨(R u96 Z1236 96),Z5731,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2177 98),Z6676,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3147,(R (R (R Z7565 u58 58) u61 61) u122 122),Z3147,Z3147⟩⟩,⟨⟨Z574,Z5084,Z574,Z574⟩,⟨Z1507,(R (R Z6022 u59 59) u68 68),Z1507,Z1507⟩,⟨(R u112 Z2375 112),(R (R Z6822 u41 41) u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,(R (R Z7821 u41 41) u59 59),Z3388,Z3388⟩⟩,⟨⟨Z774,Z5257,Z774,Z774⟩,⟨(R u96 Z1654 96),(R (R Z6222 u58 58) u122 122),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2613 113),(R Z7051 u59 59),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3645⟩,⟨⟨Z1072,Z5453,Z1072,Z1072⟩,⟨(R u98 Z1963 98),(R Z6444 u59 59),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2784,(R Z7306 u61 61),Z2784,Z2784⟩,Z3883⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4939,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1333 u58 58),Z5801,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2238,(R (R (R Z6706 u58 58) u61 61) u122 122),Z2238,Z2238⟩,⟨(R (R Z3232 u59 59) u61 61),(R (R Z7664 u58 58) u122 122),(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5137,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6074 u41 41),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R (R (R (R Z6866 u41 41) u58 58) u68 68) u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3443,(R (R (R Z7847 u58 58) u61 61) u122 122),Z3443,Z3443⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5284,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6282 u58 58) u122 122),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2665,(R Z7152 u41 41),Z2665,Z2665⟩,Z3680⟩,⟨⟨Z1124,Z5543,Z1124,Z1124⟩,⟨Z2006,(R Z6492 u61 61),Z2006,Z2006⟩,⟨Z2828,(R Z7386 u59 59),Z2828,Z2828⟩,Z4754⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4784,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1160,Z5597,Z1160,Z1160⟩,⟨(R u48 Z2041 48),(R (R Z6618 u58 58) u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,(R (R Z7472 u41 41) u59 59),Z2892,Z2892⟩⟩,⟨⟨(R Z480 u9 9),Z5030,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1411,Z5879,Z1411,Z1411⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6750 u68 68),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7779 u41 41) u58 58) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z704,Z5183,Z704,Z704⟩,⟨(R u32 Z1582 32),Z6136,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R (R Z6914 u58 58) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3506⟩,⟨⟨(R u67 Z981 67),Z5336,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R u98 Z1858 98),(R Z6342 u59 59),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2724 113),Z7211,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3823⟩⟩,⟨⟨⟨Z267,Z4822,Z267,Z267⟩,⟨Z1198,Z5694,Z1198,Z1198⟩,⟨Z2110,(R (R Z6650 u41 41) u61 61),Z2110,Z2110⟩,⟨Z3052,Z7540,Z3052,Z3052⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5064,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),(R Z5984 u68 68),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2343,(R (R (R Z6790 u58 58) u68 68) u122 122),Z2343,Z2343⟩,⟨Z3335,(R (R Z7805 u58 58) u122 122),Z3335,Z3335⟩⟩,⟨⟨Z741,Z5224,Z741,Z741⟩,⟨(R u32 Z1642 32),(R Z6168 u61 61),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7017 u41 41),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3560⟩,⟨⟨Z1030,Z5393,Z1030,Z1030⟩,⟨Z1934,Z6418,Z1934,Z1934⟩,⟨Z2770,(R Z7270 u59 59),Z2770,Z2770⟩,Z3864⟩⟩,⟨⟨⟨Z320,Z4909,Z320,Z320⟩,⟨(R u96 Z1244 96),Z5746,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2217,(R Z6686 u61 61),Z2217,Z2217⟩,⟨(R Z3154 u121 121),(R (R (R Z7615 u41 41) u58 58) u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z591,Z5097,Z591,Z591⟩,⟨(R Z1514 u89 89),Z6030,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2385 112),(R (R Z6849 u41 41) u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3395,(R (R (R Z7827 u41 41) u58 58) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5261,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z6238,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),(R Z7088 u41 41),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3656⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5480,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1977,Z6460,Z1977,Z1977⟩,⟨Z2795,Z7335,Z2795,Z2795⟩,Z4733⟩⟩,⟨⟨⟨Z365,Z4947,Z365,Z365⟩,⟨(R (R Z1355 u89 89) u122 122),Z5816,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2255 48),(R Z6717 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3248,(R Z7669 u41 41),Z3248,Z3248⟩⟩,⟨⟨Z648,Z5141,Z648,Z648⟩,⟨(R u96 Z1547 96),Z6086,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2431 112),(R (R Z6872 u59 59) u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3452⟩,⟨⟨Z927,Z5290,Z927,Z927⟩,⟨(R u67 Z1798 67),(R Z6290 u61 61),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨Z2672,(R (R Z7160 u58 58) u122 122),Z2672,Z2672⟩,Z3741⟩,⟨⟨Z1129,Z5551,Z1129,Z1129⟩,⟨Z2013,(R Z6576 u41 41),Z2013,Z2013⟩,⟨Z2834,(R (R (R Z7396 u58 58) u61 61) u122 122),Z2834,Z2834⟩,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1139,Z5564,Z1139,Z1139⟩,⟨Z2019,(R (R Z6590 u58 58) u122 122),Z2019,Z2019⟩,⟨Z2839,Z7407,Z2839,Z2839⟩⟩,⟨⟨Z382,Z4974,Z382,Z382⟩,⟨Z1360,Z5834,Z1360,Z1360⟩,⟨(R u112 Z2273 112),(R Z6731 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3256,(R (R Z7679 u58 58) u122 122),Z3256,Z3256⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5146,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),(R Z6098 u61 61),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2436 112),(R (R (R (R Z6882 u58 58) u61 61) u68 68) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3465⟩,⟨⟨Z936,Z5302,Z936,Z936⟩,⟨(R u67 Z1811 67),Z6302,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨Z2677,(R (R (R Z7171 u58 58) u61 61) u122 122),Z2677,Z2677⟩,Z3761⟩⟩,⟨⟨⟨Z159,Z4801,Z159,Z159⟩,⟨Z1173,Z5659,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R Z6628 u61 61),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,(R (R (R Z7486 u58 58) u59 59) u122 122),Z3035,Z3035⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5047,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1430 32),(R Z5958 u68 68),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2331,(R (R Z6757 u41 41) u68 68),Z2331,Z2331⟩,⟨Z3320,(R Z7785 u59 59),Z3320,Z3320⟩⟩,⟨⟨Z719,Z5193,Z719,Z719⟩,⟨(R u96 Z1605 96),Z6146,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2479 112),(R Z6958 u61 61),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3519⟩,⟨⟨Z993,Z5353,Z993,Z993⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6368,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R (R Z7224 u58 58) u122 122),Z2748,Z2748⟩,Z3829⟩⟩,⟨⟨⟨Z289,Z4854,Z289,Z289⟩,⟨(R u32 Z1216 32),Z5706,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2136,(R (R Z6662 u58 58) u122 122),Z2136,Z2136⟩,⟨Z3087,(R (R (R Z7549 u41 41) u58 58) u122 122),Z3087,Z3087⟩⟩,⟨⟨(R u67 Z556 67),Z5069,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u25 Z1477 25),(R Z6006 u68 68),(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨(R u48 Z2351 48),(R Z6798 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7813 u59 59),Z3351,Z3351⟩⟩,⟨⟨Z761,Z5235,Z761,Z761⟩,⟨(R u96 Z1647 96),Z6184,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2555 113),(R (R Z7028 u58 58) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨(R Z1040 u68 68),Z5413,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1954,Z6428,Z1954,Z1954⟩,⟨Z2776,(R (R Z7280 u58 58) u122 122),Z2776,Z2776⟩,Z3875⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4923,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u57 (R u25 Z1258 25) 57),Z5775,(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,⟨Z2229,(R Z6694 u59 59),Z2229,Z2229⟩,⟨(R (R Z3181 u58 58) u61 61),(R (R (R Z7631 u58 58) u61 61) u122 122),(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨(R Z616 u68 68),Z5107,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1520 32),Z6052,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2402 48),(R (R Z6856 u41 41) u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R (R (R Z7832 u41 41) u59 59) u61 61),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5266,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6260,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2647,(R Z7111 u41 41),Z2647,Z2647⟩,Z3666⟩,⟨⟨Z1101,Z5505,Z1101,Z1101⟩,⟨Z1992,Z6472,Z1992,Z1992⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7370 u41 41),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4770,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1144,Z5582,Z1144,Z1144⟩,⟨Z2025,(R Z6600 u61 61),Z2025,Z2025⟩,⟨Z2865,(R (R Z7431 u58 58) u122 122),Z2865,Z2865⟩⟩,⟨⟨Z403,Z4998,Z403,Z403⟩,⟨Z1395,Z5857,Z1395,Z1395⟩,⟨(R u112 Z2280 112),(R Z6736 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,(R (R Z7687 u59 59) u61 61),Z3264,Z3264⟩⟩,⟨⟨Z677,Z5152,Z677,Z677⟩,⟨(R u32 Z1573 32),Z6114,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2458 48),(R Z6899 u59 59),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3491⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5306,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u34 34),(R Z6324 u41 41),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2708 113),(R (R Z7185 u58 58) u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4807,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1185,Z5671,Z1185,Z1185⟩,⟨(R u112 Z2067 112),(R Z6636 u41 41),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3045,(R Z7494 u41 41),Z3045,Z3045⟩⟩,⟨⟨Z512,Z5057,Z512,Z512⟩,⟨(R u96 Z1444 96),(R Z5968 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,(R (R Z6762 u59 59) u68 68),Z2335,Z2335⟩,⟨Z3324,(R Z7792 u59 59),Z3324,Z3324⟩⟩,⟨⟨Z724,Z5202,Z724,Z724⟩,⟨Z1624,Z6154,Z1624,Z1624⟩,⟨(R u112 Z2483 112),Z6976,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3525⟩,⟨⟨Z1014,Z5360,Z1014,Z1014⟩,⟨Z1911,(R (R Z6390 u58 58) u122 122),Z1911,Z1911⟩,⟨(R (R Z2757 u50 50) u53 53),Z7234,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4870,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1229 96),Z5724,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2167 98),(R Z6670 u61 61),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3104 u122 122),(R (R Z7561 u58 58) u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z568,Z5075,Z568,Z568⟩,⟨Z1501,(R Z6016 u68 68),Z1501,Z1501⟩,⟨(R u48 Z2362 48),(R (R Z6816 u59 59) u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3378,(R Z7818 u41 41),Z3378,Z3378⟩⟩,⟨⟨Z771,Z5250,Z771,Z771⟩,⟨(R u96 Z1651 96),(R Z6206 u41 41),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2604 113),Z7039,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5423,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1959,(R (R Z6438 u58 58) u122 122),Z1959,Z1959⟩,⟨Z2781,(R (R (R Z7290 u58 58) u59 59) u122 122),Z2781,Z2781⟩,Z3879⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4931,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1307,Z5792,Z1307,Z1307⟩,⟨Z2235,(R (R (R Z6702 u58 58) u59 59) u122 122),Z2235,Z2235⟩,⟨Z3208,(R Z7660 u41 41),Z3208,Z3208⟩⟩,⟨⟨Z622,Z5127,Z622,Z622⟩,⟨(R u32 Z1530 32),Z6068,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),(R (R Z6861 u59 59) u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R (R (R Z7841 u58 58) u61 61) u122 122),Z3436,Z3436⟩⟩,⟨⟨Z895,Z5272,Z895,Z895⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨Z2660,(R (R Z7142 u58 58) u122 122),Z2660,Z2660⟩,Z3675⟩,⟨⟨Z1119,Z5531,Z1119,Z1119⟩,⟨Z1997,(R (R Z6484 u58 58) u122 122),Z1997,Z1997⟩,⟨Z2822,(R (R (R Z7380 u41 41) u58 58) u122 122),Z2822,Z2822⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4776,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1148,Z5589,Z1148,Z1148⟩,⟨Z2029,Z6612,Z2029,Z2029⟩,⟨Z2887,(R Z7469 u41 41),Z2887,Z2887⟩⟩,⟨⟨Z470,Z5015,Z470,Z470⟩,⟨(R Z1408 u89 89),Z5870,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2287 112),(R (R (R Z6745 u58 58) u68 68) u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7773 u58 58) u122 122),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z695,Z5167,Z695,Z695⟩,⟨(R u32 Z1578 32),Z6122,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),Z6909,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3501⟩,⟨⟨(R u67 Z970 67),Z5330,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1850,Z6336,Z1850,Z1850⟩,⟨(R u113 Z2718 113),Z7202,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3817⟩⟩,⟨⟨⟨Z262,Z4816,Z262,Z262⟩,⟨Z1193,Z5684,Z1193,Z1193⟩,⟨(R u112 Z2074 112),(R (R (R Z6644 u41 41) u58 58) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3049 u121 121),(R (R Z7509 u58 58) u122 122),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z531,Z5061,Z531,Z531⟩,⟨(R u96 Z1451 96),(R Z5978 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2340,(R Z6771 u68 68),Z2340,Z2340⟩,⟨Z3328,(R (R (R Z7800 u41 41) u58 58) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z738,Z5214,Z738,Z738⟩,⟨(R u32 Z1632 32),(R Z6162 u59 59),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2506 113),(R Z7009 u41 41),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩,⟨⟨Z1019,Z5376,Z1019,Z1019⟩,⟨(R (R Z1922 u69 69) u97 97),Z6404,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2764,(R Z7265 u41 41),Z2764,Z2764⟩,Z3861⟩⟩,⟨⟨⟨Z308,Z4903,Z308,Z308⟩,⟨(R u96 Z1238 96),Z5743,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2180 98),(R (R Z6678 u58 58) u122 122),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3151,(R (R Z7575 u58 58) u122 122),Z3151,Z3151⟩⟩,⟨⟨Z586,Z5091,Z586,Z586⟩,⟨Z1508,(R (R Z6024 u59 59) u68 68),Z1508,Z1508⟩,⟨(R u112 Z2376 112),(R Z6823 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,(R Z7823 u41 41),Z3392,Z3392⟩⟩,⟨⟨Z775,Z5258,Z775,Z775⟩,⟨(R u96 Z1655 96),(R (R Z6224 u58 58) u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2614 113),Z7059,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3649⟩,⟨⟨Z1077,Z5459,Z1077,Z1077⟩,⟨(R u98 Z1968 98),(R Z6446 u61 61),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2785,Z7312,Z2785,Z2785⟩,Z3884⟩⟩,⟨⟨⟨Z353,Z4940,Z353,Z353⟩,⟨Z1347,Z5810,Z1347,Z1347⟩,⟨Z2240,(R (R (R Z6708 u58 58) u61 61) u122 122),Z2240,Z2240⟩,⟨(R (R Z3233 u59 59) u61 61),(R Z7665 u59 59),(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5138,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),(R Z6076 u41 41),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z6867 u41 41) u59 59) u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,(R (R (R Z7849 u58 58) u59 59) u122 122),Z3445,Z3445⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5286,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6284 u58 58) u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2666,(R Z7154 u41 41),Z2666,Z2666⟩,Z3688⟩,⟨⟨Z1126,Z5547,Z1126,Z1126⟩,⟨Z2007,Z6570,Z2007,Z2007⟩,⟨Z2830,(R Z7391 u61 61),Z2830,Z2830⟩,Z4755⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z4787,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1161,Z5603,Z1161,Z1161⟩,⟨(R u48 Z2045 48),(R (R Z6620 u58 58) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3030,(R (R Z7476 u58 58) u122 122),Z3030,Z3030⟩⟩,⟨⟨(R Z483 u9 9),Z5031,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1412 u89 89),Z5883,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2326,(R Z6751 u68 68),Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7780 u41 41) u59 59),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z706,Z5184,Z706,Z706⟩,⟨(R u96 Z1599 96),Z6138,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R Z6915 u59 59),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3510⟩,⟨⟨(R Z984 u81 81),Z5337,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1869 u68 68),(R Z6346 u61 61),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2725 113),(R (R Z7212 u58 58) u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3824⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4838,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1199,Z5695,Z1199,Z1199⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6652 u41 41) u61 61),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7542,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨(R u67 Z543 67),Z5065,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1458 96),(R Z5996 u68 68),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,(R (R Z6791 u59 59) u68 68),Z2344,Z2344⟩,⟨Z3337,(R Z7806 u59 59),Z3337,Z3337⟩⟩,⟨⟨Z742,Z5225,Z742,Z742⟩,⟨(R u96 Z1643 96),Z6176,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2549 113),(R Z7018 u41 41),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩,⟨⟨(R Z1036 u68 68),Z5394,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1946 u34 34),Z6420,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2771,(R Z7272 u41 41),Z2771,Z2771⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4910,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5760,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2218,(R Z6688 u61 61),Z2218,Z2218⟩,⟨Z3155,(R (R Z7620 u58 58) u122 122),Z3155,Z3155⟩⟩,⟨⟨Z595,Z5100,Z595,Z595⟩,⟨(R Z1515 u89 89),Z6034,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2386 112),(R Z6850 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3397,(R (R Z7828 u41 41) u59 59),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5262,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1749 98),Z6242,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2626,(R (R Z7092 u58 58) u122 122),Z2626,Z2626⟩,Z3658⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5482,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1978,Z6462,Z1978,Z1978⟩,⟨Z2796,(R (R Z7340 u58 58) u122 122),Z2796,Z2796⟩,Z4734⟩⟩,⟨⟨⟨Z374,Z4948,Z374,Z374⟩,⟨(R (R Z1356 u89 89) u122 122),Z5824,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u48 Z2259 48),(R Z6722 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3249,(R (R (R Z7670 u41 41) u58 58) u122 122),Z3249,Z3249⟩⟩,⟨⟨Z654,Z5142,Z654,Z654⟩,⟨(R u96 Z1548 96),Z6088,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6875 u58 58) u68 68) u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3454⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5291,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u67 Z1800 67),(R Z6292 u61 61),(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2673,(R Z7161 u59 59),Z2673,Z2673⟩,Z3756⟩,⟨⟨Z1131,Z5558,Z1131,Z1131⟩,⟨Z2014,Z6580,Z2014,Z2014⟩,⟨Z2835,Z7399,Z2835,Z2835⟩,Z4759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z5573,Z1140,Z1140⟩,⟨Z2020,(R (R Z6592 u58 58) u122 122),Z2020,Z2020⟩,⟨Z2840,(R (R Z7408 u58 58) u122 122),Z2840,Z2840⟩⟩,⟨⟨Z383,Z4991,Z383,Z383⟩,⟨(R u25 Z1362 25),Z5836,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u112 Z2274 112),(R Z6733 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,(R (R Z7682 u58 58) u122 122),Z3260,Z3260⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5147,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z6106,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2437 112),Z6884,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3467⟩,⟨⟨Z941,Z5303,Z941,Z941⟩,⟨(R Z1812 u97 97),Z6314,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2678,(R (R Z7172 u59 59) u61 61),Z2678,Z2678⟩,Z3762⟩⟩,⟨⟨⟨Z160,Z4803,Z160,Z160⟩,⟨Z1175,Z5666,Z1175,Z1175⟩,⟨(R u112 Z2061 112),(R Z6630 u41 41),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3042,(R (R (R Z7487 u58 58) u61 61) u122 122),Z3042,Z3042⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5050,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1431 32),(R Z5960 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2332,(R Z6758 u68 68),Z2332,Z2332⟩,⟨Z3321,Z7787,Z3321,Z3321⟩⟩,⟨⟨Z720,Z5196,Z720,Z720⟩,⟨(R u96 Z1606 96),Z6148,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2480 112),(R (R Z6968 u58 58) u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3521⟩,⟨⟨Z997,Z5355,Z997,Z997⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6372,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R Z7225 u59 59),Z2749,Z2749⟩,Z3830⟩⟩,⟨⟨⟨Z293,Z4859,Z293,Z293⟩,⟨(R u32 Z1218 32),Z5707,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2159 u41 41) u58 58),(R (R Z6664 u58 58) u122 122),(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R Z3099 u122 122),(R (R Z7551 u41 41) u61 61),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u67 Z558 67),Z5070,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1480,(R Z6008 u68 68),Z1480,Z1480⟩,⟨(R u48 Z2352 48),(R Z6802 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R (R (R Z7815 u58 58) u59 59) u122 122),Z3352,Z3352⟩⟩,⟨⟨Z763,Z5242,Z763,Z763⟩,⟨(R u96 Z1648 96),Z6198,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R (R Z7031 u58 58) u122 122),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3616⟩,⟨⟨(R Z1041 u68 68),Z5414,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u98 Z1955 98),Z6432,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2777,(R (R Z7284 u58 58) u122 122),Z2777,Z2777⟩,Z3876⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4926,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u57 (R u25 Z1261 25) 57),Z5776,(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,⟨Z2230,(R Z6696 u59 59),Z2230,Z2230⟩,⟨(R Z3182 u61 61),(R (R Z7632 u59 59) u61 61),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨(R Z617 u68 68),Z5110,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u32 Z1521 32),Z6054,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2403 48),(R Z6857 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,(R (R Z7834 u58 58) u122 122),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5267,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6264,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨Z2648,(R (R Z7115 u58 58) u122 122),Z2648,Z2648⟩,Z3668⟩,⟨⟨Z1102,Z5524,Z1102,Z1102⟩,⟨Z1993,Z6476,Z1993,Z1993⟩,⟨Z2817,(R (R Z7374 u58 58) u122 122),Z2817,Z2817⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z4773,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z1145,Z5583,Z1145,Z1145⟩,⟨Z2026,(R Z6602 u41 41),Z2026,Z2026⟩,⟨Z2866,(R Z7454 u41 41),Z2866,Z2866⟩⟩,⟨⟨(R Z404 u68 68),Z4999,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1404,Z5859,Z1404,Z1404⟩,⟨(R u112 Z2281 112),(R (R Z6741 u41 41) u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7770,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z678,Z5157,Z678,Z678⟩,⟨(R u32 Z1574 32),Z6116,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2462 48),Z6903,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3495⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5309,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1845 98),Z6328,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2712 113),(R Z7195 u41 41),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3800⟩⟩,⟨⟨⟨Z247,Z4810,Z247,Z247⟩,⟨Z1187,Z5679,Z1187,Z1187⟩,⟨(R u112 Z2070 112),(R Z6638 u41 41),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3046 u121 121),(R (R Z7498 u58 58) u122 122),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z518,Z5058,Z518,Z518⟩,⟨(R u96 Z1445 96),(R Z5970 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2337,(R (R Z6763 u61 61) u68 68),Z2337,Z2337⟩,⟨Z3325,(R (R (R Z7794 u58 58) u59 59) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z735,Z5203,Z735,Z735⟩,⟨(R u32 Z1627 32),Z6156,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2484 112),(R (R Z6979 u58 58) u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3528⟩,⟨⟨Z1015,Z5362,Z1015,Z1015⟩,⟨(R Z1918 u97 97),(R (R Z6392 u58 58) u122 122),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2758 u53 53),(R (R Z7235 u58 58) u122 122),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4873,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1232 96),Z5727,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2169,(R Z6672 u61 61),Z2169,Z2169⟩,⟨Z3141,(R Z7562 u59 59),Z3141,Z3141⟩⟩,⟨⟨Z569,Z5077,Z569,Z569⟩,⟨Z1502,(R (R (R Z6018 u58 58) u68 68) u122 122),Z1502,Z1502⟩,⟨(R u48 Z2363 48),(R Z6820 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R Z7819 u41 41),Z3384,Z3384⟩⟩,⟨⟨Z772,Z5253,Z772,Z772⟩,⟨(R u96 Z1652 96),Z6212,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2605 113),(R Z7046 u41 41),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5427,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1960,(R (R Z6440 u58 58) u122 122),Z1960,Z1960⟩,⟨Z2782,(R (R (R Z7291 u58 58) u61 61) u122 122),Z2782,Z2782⟩,Z3880⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4932,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u25 Z1315 25),Z5794,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2236,(R (R (R Z6704 u58 58) u59 59) u122 122),Z2236,Z2236⟩,⟨(R Z3210 u122 122),Z7661,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z628,Z5129,Z628,Z628⟩,⟨(R u32 Z1531 32),Z6070,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2409 48),(R (R Z6863 u41 41) u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,(R (R Z7843 u58 58) u122 122),Z3437,Z3437⟩⟩,⟨⟨Z900,Z5277,Z900,Z900⟩,⟨(R (R Z1787 u3 3) u33 33),Z6278,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2661,(R (R Z7149 u58 58) u122 122),Z2661,Z2661⟩,Z3677⟩,⟨⟨Z1121,Z5534,Z1121,Z1121⟩,⟨Z2002,(R Z6486 u59 59),Z2002,Z2002⟩,⟨Z2823,(R (R Z7381 u41 41) u59 59),Z2823,Z2823⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4779,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1149,Z5594,Z1149,Z1149⟩,⟨(R u48 Z2032 48),Z6614,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2890,(R Z7470 u41 41),Z2890,Z2890⟩⟩,⟨⟨Z471,Z5016,Z471,Z471⟩,⟨(R Z1409 u89 89),Z5871,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2295,(R Z6748 u68 68),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7774 u59 59),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z697,Z5173,Z697,Z697⟩,⟨(R u32 Z1580 32),Z6124,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2472 112),(R Z6910 u41 41),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3503⟩,⟨⟨(R u67 Z972 67),Z5332,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1852,(R (R Z6338 u58 58) u122 122),Z1852,Z1852⟩,⟨(R u113 Z2719 113),Z7207,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3820⟩⟩,⟨⟨⟨Z263,Z4817,Z263,Z263⟩,⟨Z1195,Z5692,Z1195,Z1195⟩,⟨(R u112 Z2076 112),(R (R Z6646 u41 41) u59 59),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3050,(R (R Z7536 u58 58) u122 122),Z3050,Z3050⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5062,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),(R Z5980 u68 68),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2341,(R (R (R Z6776 u58 58) u68 68) u122 122),Z2341,Z2341⟩,⟨Z3331,(R (R Z7801 u41 41) u59 59),Z3331,Z3331⟩⟩,⟨⟨Z739,Z5217,Z739,Z739⟩,⟨(R u32 Z1633 32),(R Z6164 u59 59),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2507 113),(R (R Z7013 u58 58) u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3542⟩,⟨⟨Z1024,Z5389,Z1024,Z1024⟩,⟨(R (R Z1923 u69 69) u97 97),Z6414,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2768,Z7266,Z2768,Z2768⟩,Z3862⟩⟩,⟨⟨⟨Z309,Z4904,Z309,Z309⟩,⟨(R u96 Z1241 96),Z5744,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2185 u122 122),(R (R Z6680 u58 58) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3152 u121 121),(R (R Z7602 u58 58) u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z588,Z5092,Z588,Z588⟩,⟨Z1512,(R (R Z6026 u61 61) u68 68),Z1512,Z1512⟩,⟨(R u112 Z2377 112),(R (R (R Z6826 u58 58) u68 68) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3393,(R (R (R Z7824 u41 41) u58 58) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z777,Z5259,Z777,Z777⟩,⟨(R u96 Z1656 96),(R Z6226 u59 59),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R Z7061 u41 41),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3651⟩,⟨⟨Z1083,Z5464,Z1083,Z1083⟩,⟨(R u98 Z1969 98),(R Z6448 u61 61),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2786,Z7316,Z2786,Z2786⟩,Z3885⟩⟩,⟨⟨⟨Z354,Z4942,Z354,Z354⟩,⟨Z1350,Z5813,Z1350,Z1350⟩,⟨(R u48 Z2249 48),(R (R Z6712 u59 59) u61 61),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3234 u59 59) u61 61),(R Z7667 u41 41),(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5139,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z6078,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2429 112),(R Z6870 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,(R (R (R Z7850 u58 58) u61 61) u122 122),Z3446,Z3446⟩⟩,⟨⟨Z920,Z5287,Z920,Z920⟩,⟨Z1796,(R Z6286 u59 59),Z1796,Z1796⟩,⟨Z2670,(R (R (R Z7155 u41 41) u58 58) u122 122),Z2670,Z2670⟩,Z3708⟩,⟨⟨Z1127,Z5548,Z1127,Z1127⟩,⟨Z2009,Z6572,Z2009,Z2009⟩,⟨Z2831,(R (R Z7392 u58 58) u122 122),Z2831,Z2831⟩,Z4756⟩⟩⟩,⟨⟨⟨⟨Z152,Z4790,Z152,Z152⟩,⟨Z1162,Z5624,Z1162,Z1162⟩,⟨(R u48 Z2047 48),(R Z6622 u59 59),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,(R Z7478 u61 61),Z3031,Z3031⟩⟩,⟨⟨(R Z484 u9 9),Z5042,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1419 32),(R (R Z5943 u58 58) u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2327,(R Z6752 u68 68),Z2327,Z2327⟩,⟨Z3317,Z7782,Z3317,Z3317⟩⟩,⟨⟨Z714,Z5185,Z714,Z714⟩,⟨(R u96 Z1600 96),Z6140,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2476 112),(R Z6916 u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3512⟩,⟨⟨Z989,Z5339,Z989,Z989⟩,⟨Z1871,(R Z6348 u61 61),Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R Z7213 u59 59),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3825⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4839,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1209 32),Z5697,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6656,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R Z3077 u59 59),(R (R Z7543 u58 58) u122 122),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R u67 Z546 67),Z5066,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1463,(R Z5998 u68 68),Z1463,Z1463⟩,⟨Z2345,(R (R Z6792 u61 61) u68 68),Z2345,Z2345⟩,⟨Z3338,Z7808,Z3338,Z3338⟩⟩,⟨⟨Z747,Z5227,Z747,Z747⟩,⟨(R u96 Z1644 96),Z6178,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R (R (R Z7019 u41 41) u58 58) u122 122),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3566⟩,⟨⟨Z1037,Z5404,Z1037,Z1037⟩,⟨Z1948,(R Z6422 u41 41),Z1948,Z1948⟩,⟨Z2773,(R Z7274 u41 41),Z2773,Z2773⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4912,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),Z5764,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2223,(R (R Z6689 u58 58) u122 122),Z2223,Z2223⟩,⟨(R Z3156 u121 121),(R (R Z7624 u58 58) u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z607,Z5101,Z607,Z607⟩,⟨Z1516,Z6038,Z1516,Z1516⟩,⟨(R u112 Z2387 112),(R Z6852 u68 68),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3399,(R (R Z7829 u41 41) u61 61),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5263,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1750 98),Z6244,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2628,(R Z7093 u59 59),Z2628,Z2628⟩,Z3661⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5484,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1988,Z6464,Z1988,Z1988⟩,⟨Z2797,Z7364,Z2797,Z2797⟩,Z4736⟩⟩,⟨⟨⟨Z377,Z4957,Z377,Z377⟩,⟨(R (R Z1357 u89 89) u122 122),Z5826,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u48 Z2260 48),(R (R Z6724 u41 41) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3250,(R (R Z7671 u41 41) u59 59),Z3250,Z3250⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5143,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),(R (R Z6090 u58 58) u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z6878 u58 58) u68 68) u122 122),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3455⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5293,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u67 Z1801 67),Z6296,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨Z2674,(R (R Z7164 u58 58) u122 122),Z2674,Z2674⟩,Z3758⟩,⟨⟨Z1133,Z5561,Z1133,Z1133⟩,⟨Z2015,Z6584,Z2015,Z2015⟩,⟨Z2836,Z7402,Z2836,Z2836⟩,Z4760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27517 ok27517)
