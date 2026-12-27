import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s40742 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 3391797) (lf 108862657576996) (lf 1122313)) (node (lf 97318524510375) (lf 9371765736944066543656) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249052440094493409292) (lf 945833995731091470) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 7748371178268217606156) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 9346855575561) (lf 3228003) (lf 115459861659686) (lf 9346855575561)) (node (lf 1396180759832100919) (lf 8043618181331607306286) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 6107603027) (lf 1157536166317735978) (lf 6107603027) (lf 6107603027)) (node (lf 7852679251) (lf 6125012664882062114830) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698143899) (lf 8043483056850111528976) (lf 8560181070686570725444) (lf 14698143899)) (node (lf 16980091067) (lf 9372080998813587701818) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 5682227753418909384712) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360920) (lf 9002920913168100835342) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 57727112241189) (lf 9371720694350722990108) (lf 9224317903835385970762) (lf 57727112241189)) (node (lf 179225630408775) (lf 9372081016405773746266) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604059) (lf 7748515291257270468616) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 9224254827052323602458) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900812294652559497) (lf 3195205) (lf 9076743930354720194596) (lf 900812294652559497)) (node (lf 8781505959233624260750) (lf 9150512894450206359592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104534031) (lf 1157533966220705818) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846282987) (lf 7231889365801174908940) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 9224480013630762303526) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 9150666020136072118318) (lf 3825655861) (lf 3825655861)) (node (lf 12544200349672429731908) (lf 1157559257807093828) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139104933028021) (lf 7748371179367729233934) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 6862972500923845558288) (lf 9002956971651933814852) (lf 1302559)) (node (lf 12819325087) (lf 8855365009061525962828) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 78074452492296) (lf 52232909840411) (lf 52232909840411)) (node (lf 13946297033705831219258) (lf 135249460641806) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 128104984289445) (lf 8043699236229295472668) (lf 8781695129655400267858) (lf 128104984289445)) (node (lf 57730333745223) (lf 1157518571849728008) (lf 57730333745223) (lf 57730333745223)) (node (lf 778329) (lf 9076707886164538376200) (lf 778329) (lf 778329)) (node (lf 3293453) (lf 127553684439066) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 9224480012531250675748) (lf 42334217805837)) (node (lf 11879686289) (lf 8043564137036567134252) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 1157532867380150308) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735787) (lf 9076680866765797359628) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429905055) (lf 3449251) (lf 9076689890457726533674) (lf 14429905055)) (node (lf 12416524441) (lf 9298086854736732602422) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 17248632906) (lf 14832804037) (lf 14832804037)) (node (lf 66528440377399) (lf 9224119712466432475150) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1319071) (lf 9371864802941729341456) (lf 9224471022924181962820) (lf 1319071)) (node (lf 1564849) (lf 9298122896727891165262) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 9224065665972369047560) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084797) (lf 8781388854094412939290) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 163831125213227) (lf 7379481342685233922078) (lf 135255500439656) (lf 163831125213227)) (node (lf 128106595147913) (lf 882794047046451212) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105553) (lf 9076897037348888281096) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 7231871364596804927524) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43432789811215) (lf 3539285) (lf 9002893904764476096550) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 9150512896649229615148) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 1157540564095877158) (lf 7583965257) (lf 7583965257)) (node (lf 9372022478413690945710) (lf 8781596011980690964492) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080612379) (lf 3359103) (lf 8781695107665167712298) (lf 2080612379)) (node (lf 12550758555) (lf 9298086856935755857978) (lf 12550758555) (lf 12550758555)) (node (lf 135804116164807) (lf 1157559260223012968) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323383) (lf 8781532962685419290638) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125356406571173) (lf 9371765728147973521432) (lf 8781695123058330501190) (lf 125356406571173)) (node (lf 1459212463857270853) (lf 9150666041026793046100) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 7748380183268449107976) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889967) (lf 7305676349792728727578) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 97318390292645) (lf 8043708244528061857822) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486237360290627659) (lf 1157509776159227918) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577798375) (lf 6051225687487578062860) (lf 16577798375) (lf 16577798375)) (node (lf 3260711) (lf 8781415881189735350308) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 40134926082057) (lf 3522871) (lf 9224263839749136498724) (lf 40134926082057)) (node (lf 105015105904807) (lf 9150422822457658785832) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912724033677) (lf 1098956382188871694) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 9002749775282748817420) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898505) (lf 3178857) (lf 8781695105466144456742) (lf 44531361898505)) (node (lf 12416639143) (lf 7600959373956556062766) (lf 12416639143) (lf 12416639143)) (node (lf 7718232147) (lf 11408850977) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 7748326143371455447054) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 6862900443329807499280) (lf 9076689904751377694788) (lf 1286173)) (node (lf 12684992669) (lf 9150512912042392404040) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 7453115184498247565320) (lf 16711885015) (lf 16711885015)) (node (lf 9445854496202495295672) (lf 115458251046926) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 89464347826477860678582280) (lf 7600842270470639566876) (lf 9076843030437243453514) (lf 89464347826477860678582280)) (node (lf 127007486189767) (lf 9372081032898448162936) (lf 127007486189767) (lf 127007486189767)) (node (lf 6375989279) (lf 7453376393276635529224) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 108861986488346) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1663117) (lf 3162439) (lf 9003056033251550101540) (lf 1663117)) (node (lf 7583703087) (lf 9150566937645734903848) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 1157540563290570778) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 8560054939110678544396) (lf 16846250155) (lf 16846250155))) (node (node (lf 12147990681) (lf 3482023) (lf 8560172049193664806954) (lf 12147990681)) (node (lf 3825639449) (lf 9372080992216517935150) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 945864784204152902) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 9002749776382260445198) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613844549658) (lf 8043564121643404345360) (lf 8781695121958818873412) (lf 10551960982613844549658)) (node (lf 17114325175) (lf 8855419052257054507084) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 9224011622776840503304) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067032763) (lf 9224443971639603740686) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104984289417) (lf 8043744272225569259548) (lf 130855977467986) (lf 128104984289417)) (node (lf 48933166948361) (lf 1157540562082611208) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827037) (lf 9002956938666584981512) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 9224416956638909235226) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10537279629) (lf 3391821) (lf 7748398214159633039398) (lf 10537279629)) (node (lf 16174686353) (lf 7527109346167288709164) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 1157552658589745188) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507191861423) (lf 8560181039900245147660) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14362787992) (lf 3187075) (lf 111062083518506) (lf 14362787992)) (node (lf 67624059232299) (lf 9372026953419035902006) (lf 67624059232299) (lf 67624059232299)) (node (lf 1761367) (lf 1157560357721391178) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 7748398200965493506062) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 9372062961325334003728) (lf 111063962566726) (lf 1351717)) (node (lf 1548465) (lf 9298140911126400680014) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 7305649318299359805448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025498824769596) (lf 6272640667264605274138) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12550774955) (lf 9371729702649489375262) (lf 9224471042715391262824) (lf 12550774955)) (node (lf 119310502109321) (lf 945844441829752844) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892581) (lf 6051171644292049518604) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 8560036937906308562980) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1216014783430656015) (lf 3539287) (lf 7748524314949199642662) (lf 1216014783430656015)) (node (lf 12685058213) (lf 8855392013067104190508) (lf 12685058213) (lf 12685058213)) (node (lf 14027448521) (lf 1157555957258895398) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 127552744914956) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 6107144219) (lf 5756068777307456864272) (lf 130853293113386) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 9150548933142830039098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967038151) (lf 16375881844) (lf 14967038151) (lf 14967038151)) (node (lf 1144050661371592886) (lf 7453376396575170412558) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 161631833489447) (lf 9372080980121890029592) (lf 135253218738246) (lf 161631833489447)) (node (lf 117111747322053) (lf 9150566962934502342742) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 7231889363602151653384) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099734106334) (lf 8781415875692177211418) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6936768500368374268044) (lf 9150566932148176764958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416455883) (lf 1157516373229092878) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911047) (lf 7305604284502109274124) (lf 16040911047) (lf 16040911047)) (node (lf 3506473) (lf 7305793448880598712356) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 92919001391241) (lf 3375425) (lf 8781559996377811468324) (lf 92919001391241)) (node (lf 131403384971407) (lf 8043681228427855724584) (lf 131403384971407) (lf 131403384971407)) (node (lf 990906280989769868) (lf 1157560353694859278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789159081) (lf 7305658327697637818380) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724190736521) (lf 3309929) (lf 130853024677926) (lf 79724190736521)) (node (lf 1564855) (lf 8043708253324154880046) (lf 1564855) (lf 1564855)) (node (lf 119861130461395) (lf 1157555957527330858) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867061) (lf 9002704740385986658318) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 6346436645261274316816) (lf 111063828348996) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 9371927884122838220872) (lf 8523341883) (lf 8523341883)) (node (lf 14564368537) (lf 5682236760618164142088) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979451) (lf 9224317870850037137422) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 92919941079177) (lf 9371765730346996776988) (lf 135253487173706) (lf 92919941079177)) (node (lf 126458200129735) (lf 137449759055994) (lf 126458200129735) (lf 126458200129735)) (node (lf 17114587355) (lf 8781541966586139164680) (lf 17114587355) (lf 17114587355)) (node (lf 3482023) (lf 9224263834251578359834) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1400987) (lf 3293511) (lf 134151425392676) (lf 1400987)) (node (lf 3288670225) (lf 9298239969427482083368) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967751) (lf 1157555956453589018) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 9076563773175485513740) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12080873624) (lf 3277173) (lf 9076680883258471776298) (lf 12080873624)) (node (lf 8120639513) (lf 9371864822732938641460) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 1157559257941311558) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982748852) (lf 7231871352502177021966) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12819095695) (lf 7896044212248988041232) (lf 130855037943876) (lf 12819095695)) (node (lf 516157) (lf 9298239989218691383372) (lf 516157) (lf 516157)) (node (lf 138003542139091) (lf 7231817306008113594376) (lf 138003542139091) (lf 138003542139091)) (node (lf 138004481663163) (lf 6125057707475405668378) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8560081976655523119240) (lf 9371927859933582409756) (lf 9003083080138081812562) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 1157555955245629448) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1826977) (lf 8781695088973470040072) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 137449289236506) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13758603405) (lf 3195219) (lf 9002776811174164250662) (lf 13758603405)) (node (lf 12483739828) (lf 8043699245025388494892) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092016033906830) (lf 765703206922960934) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452463) (lf 9076689873965052117004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056277933719577) (lf 3309947) (lf 9224281857446180896810) (lf 1261056277933719577)) (node (lf 67623924883483) (lf 8855337977568157040698) (lf 67623924883483) (lf 67623924883483)) (node (lf 12618104422856315822162) (lf 1157555960211685458) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 13798732086666477846614) (lf 9002776797980024717326) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 160532187676709) (lf 8043483061248158040088) (lf 9224281872839343685702) (lf 160532187676709)) (node (lf 1515681) (lf 9372026966613175435342) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 90169080578056) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153060609606779068) (lf 7748380193164053757978) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1053944579064430763) (lf 8043618172535514284062) (lf 135256305746036) (lf 1053944579064430763)) (node (lf 8560262142083443769540) (lf 9396297740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443580645) (lf 7305550241306580729868) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 9076545771971115532324) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13892722831) (lf 3408225) (lf 9224263840848648126502) (lf 13892722831)) (node (lf 16443154597) (lf 9298276000423524368428) (lf 16443154597) (lf 16443154597)) (node (lf 16174948557) (lf 1125991177113255974) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 134149814779916) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 9003083058147849257002) (lf 50031738740763)) (node (lf 4094074925) (lf 9150566947541339553850) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 17249026170) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 8781541969884674048014) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005875364007) (lf 7600770212876601507868) (lf 9076897071433748742214) (lf 127005875364007)) (node (lf 1026937276964864197) (lf 9372026971011221946454) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14832804045) (lf 8560054936911655288840) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 7305793443383040573466) (lf 2105473) (lf 2105473))) (node (node (lf 846771849111306380) (lf 9372080983420424912926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698537163) (lf 891801246435426318) (lf 14698537163) (lf 14698537163)) (node (lf 15503777959) (lf 8781343810401557757964) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 107763145932836) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 92369178460297) (lf 3506497) (lf 8560235096289913225252) (lf 92369178460297)) (node (lf 8781505959783715651750) (lf 8855355982071061905448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523139599) (lf 1157516374034399258) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855486620552901755048) (lf 8781397853597086302220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316510998665) (lf 3260783) (lf 9076870032243798425638) (lf 97316510998665)) (node (lf 2023607) (lf 8855419035764380090414) (lf 2023607) (lf 2023607)) (node (lf 1744981) (lf 1157562554597195818) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681396) (lf 6272631653468280750094) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14832345243) (lf 7600833256674315042832) (lf 9224281871739832057924) (lf 14832345243)) (node (lf 8523341871) (lf 9298276015816687157320) (lf 8523341871) (lf 8523341871)) (node (lf 1794139) (lf 7305550239107557474312) (lf 1794139) (lf 1794139)) (node (lf 69827243696219) (lf 9076842997451894620174) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 101716168335497) (lf 9150422815860589019164) (lf 9076897073632771997770) (lf 101716168335497)) (node (lf 48933166964805) (lf 725157614459142152) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967038111) (lf 8560199052099731406856) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 8781596019677272358938) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155085) (lf 3490121) (lf 9076870031144286797860) (lf 1155085)) (node (lf 11879702697) (lf 9372080988917983051816) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717255) (lf 1157560354500165658) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648386740367253582) (lf 8560172032700990390284) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 14228553884) (lf 3277175) (lf 8560181056392919564330) (lf 14228553884)) (node (lf 16711622839) (lf 9371846809433940754486) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 945866983227408458) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040562678857908) (lf 91268994875406) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270367) (lf 7600959357463881646096) (lf 9003083072441500418116) (lf 270367)) (node (lf 466993) (lf 9372081008709192351820) (lf 466993) (lf 466993)) (node (lf 122610245066955) (lf 84671522357256) (lf 122610245066955) (lf 122610245066955)) (node (lf 1135045110511911098) (lf 7453223280784909303834) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1400875) (lf 7379454321087469649950) (lf 9224471030620763357266) (lf 1400875)) (node (lf 110514274869385) (lf 725164211797442572) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 135249057988616) (lf 1810593) (lf 1810593)) (node (lf 3490073) (lf 9076897047244492931098) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552868493) (lf 3391829) (lf 7748515307749944885286) (lf 112711552868493)) (node (lf 1482805) (lf 9371864818334892130348) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1157533967026012198) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017710) (lf 111060070252556) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416393353) (lf 3416479) (lf 9002956957358282653738) (lf 12416393353)) (node (lf 16845873339) (lf 9371864826031473524794) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415303) (lf 1157560358258262098) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672215) (lf 7453367389375915655182) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 125906229502117) (lf 7600770210677578252312) (lf 9002956972751445442630) (lf 125906229502117)) (node (lf 2105505) (lf 8855419056655101018196) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 9224110701968642834440) (lf 8389369947) (lf 8389369947)) (node (lf 69827243728991) (lf 9002758790178584969242) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 24741897609229) (lf 9371783745845017919518) (lf 9224471046013926146158) (lf 24741897609229)) (node (lf 8560262142083443769480) (lf 1107974028415385612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 8781289767206029213708) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 7453250307880231714852) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13892968591) (lf 3514795) (lf 8781559997477323096102) (lf 13892968591)) (node (lf 16443154597) (lf 8043591159733843034158) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 891806195512819754) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 9076870017950147264524) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12550643867) (lf 6420169578360718196752) (lf 9224471008630530801706) (lf 12550643867)) (node (lf 8389107741) (lf 9298239979323086733370) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 1157560360539963508) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 7748542316153569624078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 126456052433063) (lf 9150341751067296202780) (lf 115462277578826) (lf 126456052433063)) (node (lf 125358554316997) (lf 9298239996915272777818) (lf 125358554316997) (lf 125358554316997)) (node (lf 14832738461) (lf 9076563770976462258184) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 107762474844186) (lf 1056881) (lf 1056881))) (node (node (lf 25841409253391) (lf 9371729708147047514152) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 909805198712061966) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 6125057699778824273932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375405) (lf 9224254832549881741348) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 22541666230281) (lf 3424565) (lf 8781541981979301953572) (lf 22541666230281)) (node (lf 131403519221931) (lf 7379535391378320605224) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724082885) (lf 1157552657113350158) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 8560027917512914272268) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 26939175854093) (lf 3260771) (lf 8781596026274342125606) (lf 26939175854093)) (node (lf 12416639143) (lf 8855274920576303972398) (lf 12416639143) (lf 12416639143)) (node (lf 7718215763) (lf 945849391041364010) (lf 7718215763) (lf 7718215763)) (node (lf 8255365235) (lf 6272586617472006963214) (lf 8255365235) (lf 8255365235))) (node (node (lf 120409073901723) (lf 9371648630159615164432) (lf 108864805060676) (lf 120409073901723)) (node (lf 12685058221) (lf 9150503904843137646664) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 6272523563778688778248) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360888) (lf 9076707889463073259534) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 57727112241161) (lf 6715398554930970476572) (lf 127556905664586) (lf 57727112241161)) (node (lf 179226167279687) (lf 9298276037806919712880) (lf 179226167279687) (lf 179226167279687)) (node (lf 6376087583) (lf 8560172030501967134728) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 7453376403172240179226) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171597) (lf 3227973) (lf 9224317882944665042980) (lf 1171597)) (node (lf 1450033) (lf 8043744278822639026216) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 1157536165243994138) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 7305676342096147333132) (lf 16040943819) (lf 16040943819))) (node (node (lf 7674638256168252850312) (lf 3408241) (lf 7305793452179133595690) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 9298239972726016966702) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230546) (lf 1157560357318737988) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641205941) (lf 8560027918612425900046) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 34636696870927) (lf 7379481334988652527632) (lf 9076743947946906239044) (lf 34636696870927)) (node (lf 17114325179) (lf 9298086866831360507980) (lf 17114325179) (lf 17114325179)) (node (lf 67626341195803) (lf 8781289765007005958152) (lf 67626341195803) (lf 67626341195803)) (node (lf 13946306040905085960250) (lf 137448483930126) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 101716168319113) (lf 9371864809538799108124) (lf 9003056058540317540434) (lf 101716168319113)) (node (lf 57729259986953) (lf 1157532865501102088) (lf 57729259986953) (lf 57729259986953)) (node (lf 761937) (lf 8560235080896750436360) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 8781695098869074690074) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1206988891270283277) (lf 3260747) (lf 7231889380094826070054) (lf 1206988891270283277)) (node (lf 16174686381) (lf 8855220876281263800364) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 891802896977936420) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735783) (lf 9224254819355742208012) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12215107736) (lf 3473785) (lf 9224263843047671382058) (lf 12215107736)) (node (lf 16711622825) (lf 9371873831031705026614) (lf 16711622825) (lf 16711622825)) (node (lf 16443482325) (lf 1157555959674814538) (lf 16443482325) (lf 16443482325)) (node (lf 69827109511255) (lf 7231889366900686536718) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319069) (lf 8043708236831480463376) (lf 9224480030123436720196) (lf 1319069)) (node (lf 1564833) (lf 9371909873022863589454) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 6125057697579801018376) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619388) (lf 9002749782979330211866) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 163831125229611) (lf 7600842271570151194654) (lf 137454523727976) (lf 163831125229611)) (node (lf 128107132035269) (lf 1157532865769537548) (lf 128107132035269) (lf 128107132035269)) (node (lf 1712289) (lf 9224470989938833129480) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 7305658340891777351716) (lf 3473693) (lf 3473693)))) (node (node (node (lf 43433863553039) (lf 3359063) (lf 9076680881059448520742) (lf 43433863553039)) (node (lf 12416622757) (lf 9298086849239174463532) (lf 12416622757) (lf 12416622757)) (node (lf 5436416017) (lf 1157552658723962918) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 9002956940865608237068) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3383707) (lf 9003056036550084984874) (lf 32437673631771)) (node (lf 16845856939) (lf 9371873833230728282170) (lf 16845856939) (lf 16845856939)) (node (lf 14430134471) (lf 1157560359734657128) (lf 14430134471) (lf 14430134471)) (node (lf 140204310192311) (lf 9002893891570336563214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 8043618169236979400728) (lf 9224416980828165046342) (lf 1368103)) (node (lf 178125984563269) (lf 9372026969911710318676) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369933) (lf 8560036922513145774088) (lf 8389369933) (lf 8389369933)) (node (lf 140204578889951) (lf 7748398207562563272730) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 95119232770189) (lf 8855364983772758523934) (lf 95119232770189) (lf 95119232770189)) (node (lf 181424653697099) (lf 738678859104550926) (lf 181424653697099) (lf 181424653697099)) (node (lf 15638257863) (lf 6125012663782550487052) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 9002776810074652622884) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1188972293469110281) (lf 3359035) (lf 7748542328248197529636) (lf 1188972293469110281)) (node (lf 96218744414351) (lf 9297996775047603634216) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 1098956383061966862) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 9076536751577721241612) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82209907429036952849072140) (lf 3211625) (lf 9003056034351061729318) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 8855337970971087274030) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718264915) (lf 11409825834) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867123) (lf 8559982882616152113166) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 33537051025421) (lf 7379409277394614468624) (lf 9224263857341322543172) (lf 33537051025421)) (node (lf 16980091037) (lf 9298086864632337252424) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 7748263089678137262088) (lf 14564384921) (lf 14564384921)) (node (lf 2056315) (lf 8781596013080202592270) (lf 2056315) (lf 2056315))) (node (node (lf 89464347826477860678565896) (lf 8043564128240474112028) (lf 9224416983027188301898) (lf 89464347826477860678565896)) (node (lf 1035945575865450695) (lf 141302814277665) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8523603999) (lf 7748524298456525225992) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 8781541976481743814682) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1269903) (lf 3211591) (lf 9076843009546522525732) (lf 1269903)) (node (lf 3288703017) (lf 9298140890235679752232) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 1157552657918656538) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 93467883945996) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295474329) (lf 3506545) (lf 107763548586026) (lf 14295474329)) (node (lf 8120639541) (lf 9371765743541136310324) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 1157552660871446598) (lf 14564368595) (lf 14564368595)) (node (lf 139104664330421) (lf 9076536752677232869390) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613844549646) (lf 8855220860888101011472) (lf 9003056050843736145988) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 9298140910026889052236) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 6051225685288554807304) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578791643) (lf 9076897040647423164430) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 128105521160329) (lf 8855419025868775440412) (lf 134154512400466) (lf 128105521160329)) (node (lf 57729259970569) (lf 1157552656710696968) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 9076743914961557405704) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 130852219371546) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11611021453) (lf 3490125) (lf 8560054953404329705510) (lf 11611021453)) (node (lf 8855234388183685070992) (lf 8043618180232095678508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781587041621250719886) (lf 17248321572) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773485263) (lf 108861046964236) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14362787998) (lf 3219847) (lf 8781559999676346351658) (lf 14362787998)) (node (lf 67624059232283) (lf 9372062982216054931510) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426915254343) (lf 1157562556744679498) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260727) (lf 8560054940210190172174) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 9372080975723843518480) (lf 8781560015069509140550) (lf 29140078370853)) (node (lf 1548449) (lf 9371927887421373104206) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 7453223270889304653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 7231871359099246788634) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550791339) (lf 9371765731446508404766) (lf 9224480049914646020200) (lf 12550791339)) (node (lf 128106595131529) (lf 1157540562351046668) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925349) (lf 6124958620587021942796) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 91270471270436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1216014783430770703) (lf 3539291) (lf 108862791794726) (lf 1216014783430770703)) (node (lf 1548469) (lf 9298140892434703007788) (lf 1548469) (lf 1548469)) (node (lf 16174948559) (lf 1157559255793827878) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 9003056020057410568204) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738724379) (lf 5829855753602429288464) (lf 134151828045866) (lf 50031738724379)) (node (lf 4094124077) (lf 9298122885732774887482) (lf 4094124077) (lf 4094124077)) (node (lf 16577716439) (lf 17248977012) (lf 16577716439) (lf 16577716439)) (node (lf 1117028512710705334) (lf 7748524301755060109326) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 161631833538599) (lf 6346391615862070296604) (lf 137452242026566) (lf 161631833538599)) (node (lf 125907840344261) (lf 9298140915524447191126) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 7305676339897124077576) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 9002776804577094483994) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846773498580123812) (lf 9298140884738121613342) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893214411) (lf 1157518572252381198) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 7748326142271943819276) (lf 16040911015) (lf 16040911015)) (node (lf 3522857) (lf 7453367401470543560740) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 110511187435657) (lf 3408193) (lf 9002920925262728740900) (lf 110511187435657)) (node (lf 105015105872015) (lf 8855337967672552390696) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989720716) (lf 1157562552718147598) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 136904835670185) (lf 7453232280287582666764) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 3342697) (lf 134151559610406) (lf 97316511015049)) (node (lf 16577454263) (lf 9150512897748741242926) (lf 16577454263) (lf 16577454263)) (node (lf 14363033811) (lf 1157559256062263338) (lf 14363033811) (lf 14363033811)) (node (lf 66528305913909) (lf 9076491716680959082510) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280076) (lf 6420241635954756255760) (lf 8781560013969997512772) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 9150666034429723279432) (lf 4228309039) (lf 4228309039)) (node (lf 16711885001) (lf 6051171642093026263048) (lf 16711885001) (lf 16711885001)) (node (lf 68727732068443) (lf 127552879132686) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 128104447402149) (lf 7600896313666168111132) (lf 137452510462026) (lf 128104447402149)) (node (lf 126458200178887) (lf 725156514947497992) (lf 126458200178887) (lf 126458200178887)) (node (lf 14967070879) (lf 9076689871766028861448) (lf 14967070879) (lf 14967070879)) (node (lf 3514795) (lf 111061009776666) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1663131) (lf 3342663) (lf 135250937036836) (lf 1663131)) (node (lf 7583703081) (lf 9372026945722454507560) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1157559254988521498) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574767) (lf 9224137725765430362124) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14228357272) (lf 3162487) (lf 9224254835848416624682) (lf 14228357272)) (node (lf 12416639157) (lf 9372026952319524274228) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 1157560357452955718) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982617780) (lf 7305658328797149446158) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14966579343) (lf 8043618164838932889616) (lf 134153572876356) (lf 14966579343)) (node (lf 516153) (lf 9372026965513663807564) (lf 516153) (lf 516153)) (node (lf 121510733439131) (lf 7305604282303086018568) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052860663447770) (lf 6272631660065350516762) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8560118005452542083208) (lf 9372026939125384740892) (lf 9076870056433054236754) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 1157559253780561928) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 9076842994153359736840) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 9003083049351756234778) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13758734477) (lf 3227987) (lf 9076563787469136674854) (lf 13758734477)) (node (lf 1491124) (lf 8855355984270085161004) (lf 1491124) (lf 1491124)) (node (lf 1712209) (lf 1157518573862993958) (lf 1712209) (lf 1712209)) (node (lf 131407143362735) (lf 9224263826554996965388) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10330573028833030774792) (lf 3342715) (lf 8560235099588448108586) (lf 10330573028833030774792)) (node (lf 11585104751533025091610) (lf 9150485882748046737466) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311441748167) (lf 1157559258746617938) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086666477846582) (lf 9076563774274997141518) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 99517413531813) (lf 6198817661073102192664) (lf 8560235114981610897478) (lf 99517413531813)) (node (lf 2105529) (lf 9298276019115222040654) (lf 2105529) (lf 2105529)) (node (lf 9224371956382669815962) (lf 8781388844198808289288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204125884) (lf 8560036932408750424090) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1417261) (lf 8855274911780210950174) (lf 137455329034356) (lf 1417261)) (node (lf 7969930299079227113608) (lf 17248124940) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241477) (lf 7453124193896525578252) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 9224119724561060380708) (lf 3195173) (lf 3195173)))) (node (node (node (lf 113811198713999) (lf 3440993) (lf 7748542329347709157414) (lf 113811198713999)) (node (lf 2007221) (lf 9372062976718496792620) (lf 2007221) (lf 2007221)) (node (lf 14027432081) (lf 1157562554328760358) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 135249326424076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6107389979) (lf 8043465042451602014224) (lf 9076870034442821681194) (lf 6107389979)) (node (lf 4094074909) (lf 9298140900131284402234) (lf 4094074909) (lf 4094074909)) (node (lf 5973401673) (lf 1157559260625666158) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393817) (lf 9002902898769591320590) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 100067236446375) (lf 8043492070646436053020) (lf 9224471024023693590598) (lf 100067236446375)) (node (lf 116561924391109) (lf 9298276023513268551766) (lf 116561924391109) (lf 116561924391109)) (node (lf 16980353237) (lf 93467615510536) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 7453367395972985421850) (lf 1056895) (lf 1056895))) (node (node (lf 846773498580074636) (lf 9371720700947792756776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15772278987) (lf 1157533965415399438) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 9002704739286475030540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260715) (lf 8781532974780047196196) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 109961364504713) (lf 3522881) (lf 115459727441956) (lf 109961364504713)) (node (lf 8781442908838841073806) (lf 9298077839840896450600) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534087) (lf 1157518573057687578) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150634525732254580904) (lf 9002758782482003574796) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 114910844559501) (lf 3285391) (lf 9224443984833743274022) (lf 114910844559501)) (node (lf 12819292327) (lf 9150566940944269787182) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 1157533969039278148) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272185396) (lf 7231862345302922264590) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 12684861581) (lf 7822194185559232315408) (lf 8560235113882099269700) (lf 12684861581)) (node (lf 8523341855) (lf 9372062992111659581512) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978123) (lf 7453124191697502322696) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243696187) (lf 9224416950041839468558) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 128105521160359) (lf 9297996768450533867548) (lf 9224471026222716846154) (lf 128105521160359)) (node (lf 57729259987013) (lf 639585922534457352) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587343) (lf 111059801817096) (lf 17114587343) (lf 17114587343)) (node (lf 3211529) (lf 9002956948562189631514) (lf 3211529) (lf 3211529)))) (node (node (node (lf 24740957921293) (lf 3539273) (lf 9224443983734231646244) (lf 24740957921293)) (node (lf 11879702673) (lf 6862972516317008347180) (lf 11879702673) (lf 11879702673)) (node (lf 113813078204559) (lf 1157562553523453978) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648386740367253550) (lf 107761535320076) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 12282224793) (lf 3375481) (lf 108863060230186) (lf 12282224793)) (node (lf 12416622761) (lf 9298077847537477845046) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 1157540566511796298) (lf 14564368581) (lf 14564368581)) (node (lf 2023543) (lf 8781397854696597929998) (lf 2023543) (lf 2023543))) (node (node (lf 270365) (lf 7896107262643771342864) (lf 9076870048736472842308) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9150539936938691559502) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 8781343808202534502408) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052309766652090) (lf 7748371185964799000602) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 32438747504683) (lf 9150341752166807830558) (lf 9224480037820018114642) (lf 32438747504683)) (node (lf 128107132035271) (lf 1157509776025010188) (lf 128107132035271) (lf 128107132035271)) (node (lf 1777873) (lf 137448081276936) (lf 1777873) (lf 1777873)) (node (lf 3522841) (lf 9224470999834437779482) (lf 3522841) (lf 3522841)))) (node (node (node (lf 918828892453732493) (lf 3424597) (lf 8560172046994641551398) (lf 918828892453732493)) (node (lf 64325255864357) (lf 7822347323339725979692) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436448841) (lf 909818394999078950) (lf 5436448841) (lf 5436448841)) (node (lf 8855513644349823500462) (lf 8781559983183671934988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393353) (lf 3441021) (lf 9076743933653255077930) (lf 12416393353)) (node (lf 12819325099) (lf 7896134307331279798330) (lf 12819325099) (lf 12819325099)) (node (lf 14564384967) (lf 1157562557281550418) (lf 14564384967) (lf 14564384967)) (node (lf 140204444672183) (lf 7748515294555805351950) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 98967590600869) (lf 8043492068447412797464) (lf 9076743949046417866822) (lf 98967590600869)) (node (lf 9445588753034933305504) (lf 9150566961834990714964) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 6272640657369000624136) (lf 6241869853) (lf 6241869853)) (node (lf 69827243728959) (lf 9076545766473557393434) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 33538124849165) (lf 7600959365160463040542) (lf 9224480053213180903534) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 1157560353560641548) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 9002650696090946486284) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 7748398213060121411620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 113811198828687) (lf 3539297) (lf 9002920926362240368678) (lf 113811198828687)) (node (lf 1499191) (lf 7600878309163263246382) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1157533967294447658) (lf 1728595) (lf 1728595)) (node (lf 1153054011328954544) (lf 9224443970540092112908) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14698127515) (lf 6862891436130552741904) (lf 9224480015829785559082) (lf 14698127515)) (node (lf 12685107381) (lf 9372026955618059157562) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 1157562559563251828) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 8560199055398266290190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1384489) (lf 9371702679952213475356) (lf 8781596046065551425610) (lf 1384489)) (node (lf 1630279) (lf 9372026973210245202010) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 9224137723566407106568) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 8781532969282489057306) (lf 2105599) (lf 2105599))) (node (node (lf 61026049810471) (lf 8043591156435308150824) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132458688581) (lf 1157536164438687758) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129453998121) (lf 6272631652368769122316) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391789) (lf 7453376408669798318116) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 40133852274697) (lf 3506485) (lf 9002902910864219226148) (lf 40133852274697)) (node (lf 97318524477583) (lf 8043618178033072422952) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849541) (lf 17248141326) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835915977) (lf 90169349013516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 44531361898509) (lf 3309923) (lf 9224317884044176670758) (lf 44531361898509)) (node (lf 1515703) (lf 9297996778346138517550) (lf 1515703) (lf 1515703)) (node (lf 63228026216531) (lf 1157540564364312618) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 7231817309306648477710) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698373275) (lf 6198817656675055681552) (lf 8781541999571487998020) (lf 14698373275)) (node (lf 12685058205) (lf 9371864833728054919240) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 7231754255613330292744) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812229816) (lf 9224281842053018107918) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112224777) (lf 6862972507520915324956) (lf 8781695125257353756746) (lf 57727112224777)) (node (lf 179226167328839) (lf 9372063014101892137072) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376054863) (lf 107761266884616) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 7748524308352129875994) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1269901) (lf 3293509) (lf 127554355527716) (lf 1269901)) (node (lf 3288719405) (lf 9150548923247225389096) (lf 3288719405) (lf 3288719405)) (node (lf 52232104501263) (lf 945840589646340122) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943787) (lf 7453250294686092181516) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674638256168252833928) (lf 3441009) (lf 7453367404769078444074) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 9298276001523035996206) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230532) (lf 1157562556342026308) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905641074869) (lf 90169483231246) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882915343) (lf 7527055287578597376016) (lf 9224317900536851087428) (lf 52228882915343)) (node (lf 12819292335) (lf 8043735291414593568844) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 9002650693891923230728) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204713140459) (lf 9003083042754686468110) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 128105521160357) (lf 8043708243428550230044) (lf 9076843034835289964626) (lf 128105521160357)) (node (lf 44535120437257) (lf 891801246032773128) (lf 44535120437257) (lf 44535120437257)) (node (lf 729169) (lf 115457848393736) (lf 729169) (lf 729169)) (node (lf 3244303) (lf 9003056027753991962650) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1207006484530069517) (lf 3293515) (lf 7305676356389798494246) (lf 1207006484530069517)) (node (lf 11879653521) (lf 9371729710346070769708) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 1157533966891794468) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 7453376395475658784780) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14362591384) (lf 3506553) (lf 7748542331546732412970) (lf 14362591384)) (node (lf 16711622809) (lf 9371900852629469298742) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 1157559258209747018) (lf 16443416773) (lf 16443416773)) (node (lf 69827109511223) (lf 7305676343195658960910) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319065) (lf 9371873810140984098832) (lf 7748542346939895201862) (lf 1319065)) (node (lf 2105535) (lf 8855419053356566134862) (lf 2105535) (lf 2105535)) (node (lf 138003407855771) (lf 6272631650169745866760) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 9076536759274302636058) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102816082665643) (lf 8043564129339985739806) (lf 9224444021117626990696) (lf 102816082665643)) (node (lf 114912455598217) (lf 891801246301208588) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445732885817342951584) (lf 9224479997138087886856) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490077) (lf 7453232293481722200100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43433863667727) (lf 3424599) (lf 9224254833649393369126) (lf 43433863667727)) (node (lf 1515701) (lf 9371873825534146887724) (lf 1515701) (lf 1515701)) (node (lf 7583965201) (lf 11141390374) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 9076743917160580661260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50029859676187) (lf 3506559) (lf 9076843012845057409066) (lf 50029859676187)) (node (lf 16845856923) (lf 8043735281518988918842) (lf 16845856923) (lf 16845856923)) (node (lf 16577650899) (lf 1157562558757945448) (lf 16577650899) (lf 16577650899)) (node (lf 1144050661371723990) (lf 9076680867865308987406) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1324087980348211239) (lf 9371864807339775852568) (lf 130855172161606) (lf 1324087980348211239)) (node (lf 178126521434181) (lf 9372062998708729348180) (lf 178126521434181) (lf 178126521434181)) (node (lf 6241755165) (lf 91268592222216) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824415) (lf 8560054946807259938842) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 97318390243469) (lf 9371873817837565493278) (lf 97318390243469) (lf 97318390243469)) (node (lf 181425459003467) (lf 1157515273717448718) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638257831) (lf 6272586616372495335436) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 9076563786369625047076) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1188989886728896521) (lf 3506491) (lf 8560199067492894195748) (lf 1188989886728896521)) (node (lf 131403384971431) (lf 9371783751342576058408) (lf 131403384971431) (lf 131403384971431)) (node (lf 990906280989769924) (lf 1157559254183215118) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 128108474212521) (lf 9224110704167666089996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907429036952849072136) (lf 3228009) (lf 9076843010646034153510) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 9371846805035894243374) (lf 16577405111) (lf 16577405111)) (node (lf 12470512453668972429395) (lf 11409563690) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 64329148440629) (lf 84671925010446) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 51129237069837) (lf 7526983229984559317008) (lf 7748542345840383574084) (lf 51129237069837)) (node (lf 4228341815) (lf 9371873840927309676616) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 8559919828922833928200) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979507) (lf 9002956941965119864846) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 97318121824421) (lf 8855220867485170778140) (lf 130855440597066) (lf 97318121824421)) (node (lf 117661570236615) (lf 2105377) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070935) (lf 8560181037701221892104) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 9002902905366661087258) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1400975) (lf 3227975) (lf 9224416962136467374116) (lf 1400975)) (node (lf 3288702993) (lf 9371927866530652176424) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300615) (lf 10805788698) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126030764498567338) (lf 8781415867995595816972) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14295670937) (lf 3539313) (lf 8781532978078582079530) (lf 14295670937)) (node (lf 3825541145) (lf 8043618184630142189620) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 17248600134) (lf 121510330785989) (lf 121510330785989)) (node (lf 134705544077493) (lf 9224110705267177717774) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579279) (lf 9371729694952907980816) (lf 9076843027138708570180) (lf 10671579279)) (node (lf 17114325167) (lf 9371927886321861476428) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 6125012661583527231496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578791611) (lf 9224470993237368012814) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 6789194545579406164104) (lf 9150566931048665137180) (lf 135254024044626) (lf 6789194545579406164104)) (node (lf 99135754527527676485877828) (lf 10805641224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827025) (lf 9224317867551502254088) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 134150754304026) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13758505101) (lf 3359055) (lf 93469628776486) (lf 13758505101)) (node (lf 12550856885) (lf 9297996777246626889772) (lf 12550856885) (lf 12550856885)) (node (lf 8781650092566125297806) (lf 1125990074983677985) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407411798191) (lf 8781541968785162420236) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1253401) (lf 3244411) (lf 9002920928561263624234) (lf 1253401)) (node (lf 67624193450027) (lf 9372080996614564446262) (lf 67624193450027) (lf 67624193450027)) (node (lf 65426781003847) (lf 1157552661676752978) (lf 65426781003847) (lf 65426781003847)) (node (lf 65428660084791) (lf 93468018163726) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 160531650773029) (lf 6198808653873847435288) (lf 9002920943954426413126) (lf 160531650773029)) (node (lf 2105533) (lf 9150666037728258162766) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675162) (lf 7748371176069194350600) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 7305658335394219212826) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15772016811) (lf 7600896314765679738910) (lf 134156391448686) (lf 15772016811)) (node (lf 128107132035209) (lf 1157552656979132428) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925351) (lf 6272532573176966791180) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 8781397866791225835556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10671497359) (lf 3318163) (lf 8781541983078813581350) (lf 10671497359)) (node (lf 16443220149) (lf 9371927868729675431980) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 1107976778603741222) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 9076842996352382992396) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 3959676955) (lf 6420151563962208682000) (lf 135251339690026) (lf 3959676955)) (node (lf 4094124061) (lf 9371909862027747311674) (lf 4094124061) (lf 4094124061)) (node (lf 16577650887) (lf 17248993398) (lf 16577650887) (lf 16577650887)) (node (lf 1144050110474928310) (lf 8560181040999756775438) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 100617059377319) (lf 6862900449926877265948) (lf 9076870049835984470086) (lf 100617059377319)) (node (lf 125908377215173) (lf 9371927891819419615318) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353243) (lf 7453250292487068925960) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 9076563780872066908186) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 792728653582860428) (lf 9371927861033094037534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698520779) (lf 882794047180668942) (lf 14698520779) (lf 14698520779)) (node (lf 16577781959) (lf 8559982881516640485388) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 7748515306650433257508) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 110512261177481) (lf 3440961) (lf 9076707901557701165092) (lf 110512261177481)) (node (lf 131403384938639) (lf 9150485872852442087464) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 738678859909857306) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 8560036924712169029644) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114908697059465) (lf 3211631) (lf 135251071254566) (lf 114908697059465)) (node (lf 1499303) (lf 9298086850338686091310) (lf 1499303) (lf 1499303)) (node (lf 14631469267) (lf 1107978977626996778) (lf 14631469267) (lf 14631469267)) (node (lf 68727329169461) (lf 9224065669270903930894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958028) (lf 7379472327789397770256) (lf 9002920942854914785348) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 9298239987019668127816) (lf 4228309023) (lf 4228309023)) (node (lf 14564270233) (lf 6272532570977943535624) (lf 14564270233) (lf 14564270233)) (node (lf 68727732068411) (lf 8781695092272004923406) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 97318121824393) (lf 8043618171436002656284) (lf 9076870052035007725642) (lf 97318121824393)) (node (lf 1646665) (lf 1157502079175065608) (lf 1646665) (lf 1646665)) (node (lf 14967038159) (lf 9224263824355973709832) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 8560235090792355086362) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1663147) (lf 3424585) (lf 137449960325156) (lf 1663147)) (node (lf 7583703057) (lf 9298275998224501112872) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967695) (lf 1107970178647597082) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856700463) (lf 7305793435686459179020) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116560313417880) (lf 3211639) (lf 7453376411968333201450) (lf 116560313417880)) (node (lf 12416639145) (lf 9372080995515052818484) (lf 12416639145) (lf 12416639145)) (node (lf 14295916741) (lf 1126008769299300422) (lf 14295916741) (lf 14295916741)) (node (lf 1117027413064843444) (lf 7453232281387094294542) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 8191210140627843104910) (lf 9297996761853464100880) (lf 135253084520516) (lf 8191210140627843104910)) (node (lf 516145) (lf 9298276018015710412876) (lf 516145) (lf 516145)) (node (lf 138003542139083) (lf 7748326140072920563720) (lf 138003542139083) (lf 138003542139083)) (node (lf 1144052860663447738) (lf 7231862351899992031258) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 8560118009301034123400) (lf 9372062967922403770396) (lf 9224444009022999085138) (lf 8560118009301034123400)) (node (lf 119310502125765) (lf 1157560353292206088) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 9224416946743304585224) (lf 1810641) (lf 1810641)) (node (lf 3424537) (lf 9076870025646728658970) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 9224137740059081523238) (lf 95118293082253)) (node (lf 1523892) (lf 9150503889449974857772) (lf 1523892) (lf 1523892)) (node (lf 5436465229) (lf 882796797234806822) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 7748542315054057996300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573028833030774792) (lf 3375485) (lf 115460130095146) (lf 10330573028833030774792)) (node (lf 12685107371) (lf 8043699252721969889338) (lf 12685107371) (lf 12685107371)) (node (lf 135804250415315) (lf 1108000964973576225) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798705064518622036022) (lf 9224137726864941989902) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 125905692598437) (lf 6420178589958019465240) (lf 115462009143366) (lf 125905692598437)) (node (lf 1450145) (lf 9372062995410194464846) (lf 1450145) (lf 1450145)) (node (lf 1810525) (lf 9002749773083725561864) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 91269800181786) (lf 2089087) (lf 2089087))) (node (node (lf 26941055131685) (lf 9150422816960100646942) (lf 137455463252086) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 1157555955514064908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241445) (lf 7748272099076415275020) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 7231889378995314442276) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11745353871) (lf 3473761) (lf 8560199068592405823526) (lf 11745353871)) (node (lf 12416622757) (lf 9372080991117006307372) (lf 12416622757) (lf 12416622757)) (node (lf 16174948553) (lf 882798996258062378) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 137448349712396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671595675) (lf 5829873768000938803216) (lf 9224443987032766529578) (lf 10671595675)) (node (lf 4094009373) (lf 9371927876426256826426) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 1157560360137310318) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 9076689875064563744782) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 126455515512999) (lf 9297870667660967264284) (lf 9224480031222948347974) (lf 126455515512999)) (node (lf 125358017413317) (lf 9372062999808240975958) (lf 125358017413317) (lf 125358017413317)) (node (lf 14832803997) (lf 8781415865796572561416) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 7748515301152875118618) (lf 1056893) (lf 1056893))) (node (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 1053962173398221003) (lf 909805195020738574) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1908841) (lf 9076491715581447454732) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 9002893903664964468772) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 109962438246537) (lf 3547567) (lf 8781596025174830497828) (lf 109962438246537)) (node (lf 8781505959783715651726) (lf 9371864816135868874792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556295) (lf 1157532866709061658) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150666052579047833768) (lf 9076545758776975998988) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114910844559497) (lf 3309935) (lf 9076897053841562697766) (lf 114910844559497)) (node (lf 135802505322663) (lf 9298140893534214635566) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 1157552660737228868) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781667380) (lf 7305649321597894688782) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14832345229) (lf 8043555114444149587984) (lf 115461874925636) (lf 14832345229)) (node (lf 12819325111) (lf 9372081006510169096264) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978075) (lf 7748272096877392019464) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 130851414065166) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 128104447402121) (lf 9371783744745506291740) (lf 9224480033421971603530) (lf 128104447402121)) (node (lf 40136939708425) (lf 1157516372826439688) (lf 40136939708425) (lf 40136939708425)) (node (lf 14966972575) (lf 8781559980984648679432) (lf 14966972575) (lf 14966972575)) (node (lf 3293449) (lf 9076743924857162055706) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42333143965709) (lf 3162443) (lf 9076897052742051069988) (lf 42333143965709)) (node (lf 16174686383) (lf 7527055302971760164908) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491851) (lf 765702107411333156) (lf 131406606491851) (lf 131406606491851)) (node (lf 1648379043718479918) (lf 8781532961585907662860) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14429708441) (lf 3408249) (lf 8781541985277836836906) (lf 14429708441)) (node (lf 12416622745) (lf 9371864823832450269238) (lf 12416622745) (lf 12416622745)) (node (lf 16443449557) (lf 1157552661139882058) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511283) (lf 9002758783581515202574) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 270361) (lf 7600977371862391160848) (lf 9224444001326417690692) (lf 270361)) (node (lf 1564861) (lf 8043744299713359953998) (lf 1564861) (lf 1564861)) (node (lf 122610245066907) (lf 9002704737087451774984) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072701) (lf 8560027925209495666714) (lf 2072701) (lf 2072701))) (node (node (lf 1342104577880981547) (lf 6420241643651337650206) (lf 130857453863016) (lf 1342104577880981547)) (node (lf 114912455614601) (lf 747686058225090572) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105561) (lf 9003083039456151584776) (lf 2105561) (lf 2105561)) (node (lf 3375389) (lf 9224480007033692536858) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171471) (lf 3473749) (lf 107763280150566) (lf 1171471)) (node (lf 64325524299813) (lf 8043708252224643252268) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965261) (lf 1157536166049300518) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762365821102) (lf 8560235083095773691916) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14563877001) (lf 3473789) (lf 9224317886243199926314) (lf 14563877001)) (node (lf 12819325083) (lf 8043708259921224646714) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 17248878696) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775440055) (lf 8560172033800502018062) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125355869667493) (lf 7527046284777389129752) (lf 9224317901636362715206) (lf 125355869667493)) (node (lf 1613893) (lf 9298140914424935563348) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 7231871349203642138632) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 9224119719063502241818) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11068316686594672508940) (lf 7896107270340352737310) (lf 9224480056511715786868) (lf 11068316686594672508940)) (node (lf 1663051) (lf 1157562552583929868) (lf 1663051) (lf 1663051)) (node (lf 1099005867796758692) (lf 9076437672385918910476) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211559) (lf 8560054952304818077732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 927837191354318991) (lf 3162467) (lf 9076707902657212792870) (lf 927837191354318991)) (node (lf 65425170161703) (lf 7600896323561772761134) (lf 65425170161703) (lf 65425170161703)) (node (lf 63227757764691) (lf 909820594022334506) (lf 63227757764691) (lf 63227757764691)) (node (lf 7986913395) (lf 9224479999337111142412) (lf 7986913395) (lf 7986913395))) (node (node (lf 120409073885339) (lf 7379400270195359711248) (lf 7453376426261984362564) (lf 120409073885339)) (node (lf 12685107373) (lf 9298276008120105762874) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 1157562559697469558) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 111060204470286) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26940786663461) (lf 6420241642551826022428) (lf 9002956974950468698186) (lf 26940786663461)) (node (lf 47834058006599) (lf 9298276025712291807322) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 7305793433487435923464) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 9002893898167406329882) (lf 2105597) (lf 2105597))) (node (node (lf 61026049810447) (lf 9371756729744811786280) (lf 61026049810447) (lf 61026049810447)) (node (lf 42336231399437) (lf 945833992576573454) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 7231862344203410636812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457325) (lf 7748524313849688014884) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 40134926016521) (lf 3359031) (lf 9076689887159191650340) (lf 40134926016521)) (node (lf 131403519221903) (lf 8855274917277769089064) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 1157555955648282638) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 8781388846397831544844) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 3342691) (lf 127554489745446) (lf 26939175854089)) (node (lf 16577405111) (lf 9371783754641110941742) (lf 16577405111) (lf 16577405111)) (node (lf 6107619411) (lf 1157552658992398378) (lf 6107619411) (lf 6107619411)) (node (lf 8255332435) (lf 7305604285601620901902) (lf 8255332435) (lf 8255332435))) (node (node (lf 981886983952629915) (lf 6346391609265000529936) (lf 9002902928456405270596) (lf 981886983952629915)) (node (lf 16980091061) (lf 8855365006862502707272) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 7305541231908302716936) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 8560235084195285319694) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57728185999369) (lf 7527055294175667142684) (lf 9003056054142271029322) (lf 57728185999369)) (node (lf 118211393167559) (lf 9372081028500401651824) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 9224254817156718952456) (lf 6376054815) (lf 6376054815)) (node (lf 3252619) (lf 8560181047596826542106) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1400973) (lf 3342661) (lf 8781695104366632828964) (lf 1400973)) (node (lf 3288719377) (lf 9371909852132142661672) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 945840592800858138) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846250187) (lf 7748398199865981878284) (lf 16846250187) (lf 16846250187))) (node (node (lf 679963) (lf 3457393) (lf 7748515309948968140842) (lf 679963)) (node (lf 8120639543) (lf 9372062977818008420398) (lf 8120639543) (lf 8120639543)) (node (lf 119311307530437) (lf 1157536168196784198) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 8781388847497343172622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52231030431771) (lf 7600842263873569800208) (lf 127556503011396) (lf 52231030431771)) (node (lf 12819292319) (lf 9371900864724097204300) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 9076437670186895654920) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067163835) (lf 9076870019049658892302) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 128104447385737) (lf 8855364982673246896156) (lf 9224416987425234813010) (lf 128104447385737)) (node (lf 57730333745221) (lf 1157533965012746248) (lf 57730333745221) (lf 57730333745221)) (node (lf 106390194915959185433296928) (lf 8781596009781667708936) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293455) (lf 9076843004048964386842) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1207006484530167821) (lf 3342667) (lf 7453250308979743342630) (lf 1207006484530167821)) (node (lf 16174686377) (lf 9371765739143089799212) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 945846092506480676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735727) (lf 7748524300655548481548) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117659959279768) (lf 3539321) (lf 8560199070791429079082) (lf 117659959279768)) (node (lf 1531963) (lf 9298239977124063477814) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 1107996569813041226) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 7453250295785603809294) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319057) (lf 9372026932528314974224) (lf 8560199086184591867974) (lf 1319057)) (node (lf 1548473) (lf 9150566958536455831630) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 7231862342004387381256) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025499227422780) (lf 9224110711864247484442) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11745468587) (lf 8855220868584682405918) (lf 9076897090125446414440) (lf 11745468587)) (node (lf 128107668906181) (lf 1157533965281181708) (lf 128107668906181) (lf 128107668906181)) (node (lf 2900082) (lf 5682236762817187397644) (lf 2900082) (lf 2900082)) (node (lf 3359007) (lf 7748380198661611896868) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1215997190170869775) (lf 3490135) (lf 7453376409769309945894) (lf 1215997190170869775)) (node (lf 16443187381) (lf 8043735273822407524396) (lf 16443187381) (lf 16443187381)) (node (lf 14027448525) (lf 17248337958) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323209264) (lf 9224317869750525509644) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3959660571) (lf 3539327) (lf 9224416965435002257450) (lf 3959660571)) (node (lf 138001260044443) (lf 8043744288718243676218) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804653068487) (lf 17248927854) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371723958) (lf 9224254820455253835790) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 161631296618535) (lf 9372026936926361485336) (lf 134153707094086) (lf 161631296618535)) (node (lf 178126521466949) (lf 9372081013107238862932) (lf 178126521466949) (lf 178126521466949)) (node (lf 8389369885) (lf 8781397851398063046664) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824383) (lf 93468823470106) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 103915460010125) (lf 8855419026968287068190) (lf 103915460010125) (lf 103915460010125)) (node (lf 181425459019851) (lf 747686058359308302) (lf 181425459019851) (lf 181425459019851)) (node (lf 16577847527) (lf 7231817308207136849932) (lf 16577847527) (lf 16577847527)) (node (lf 3457321) (lf 9224137738959569895460) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1188989886728962057) (lf 3350935) (lf 111061680865316) (lf 1188989886728962057)) (node (lf 131404458746027) (lf 7600959370658021179432) (lf 131404458746027) (lf 131404458746027)) (node (lf 8117504253868195217548) (lf 1107974028549603342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 7231871351402665394188) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 3260777) (lf 9224416963235979001894) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 7896134300734210031662) (lf 12819292327) (lf 12819292327)) (node (lf 120410953392339) (lf 17248370730) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 8781343811501069385742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478020867438799962124) (lf 8043492064049366286352) (lf 8560199085085080240196) (lf 10478020867438799962124)) (node (lf 4228341791) (lf 9298140907827865796680) (lf 4228341791) (lf 4228341791)) (node (lf 16711885013) (lf 76974940848136) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979483) (lf 9076743918260092289038) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 101716168335525) (lf 9371729701549977747484) (lf 134153975529546) (lf 101716168335525)) (node (lf 126457663258823) (lf 141303753916449) (lf 126457663258823) (lf 126457663258823)) (node (lf 14967070927) (lf 108860778528776) (lf 14967070927) (lf 14967070927)) (node (lf 3449251) (lf 9076689881661633511450) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1663119) (lf 3260743) (lf 130852890460196) (lf 1663119)) (node (lf 7583703085) (lf 9150666016837537234984) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967755) (lf 17248239642) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 9002776796880513089548) (lf 1957999) (lf 1957999))) (node (node (lf 14295670941) (lf 3178869) (lf 9002893906963499352106) (lf 14295670941)) (node (lf 8120639529) (lf 8855355988668131672116) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 1157555959406379078) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 6272640660667535507470) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14966579355) (lf 9371765723749927010320) (lf 9224416979728653418564) (lf 14966579355)) (node (lf 17114325151) (lf 9150666036628746534988) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 6272586614173472079880) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578660539) (lf 9224480000436622770190) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8560118009301034123428) (lf 9298140883638609985564) (lf 137453047332946) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 17248092168) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105567) (lf 127552476479496) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 135250265948186) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11611119757) (lf 3457359) (lf 8781415882289246978086) (lf 11611119757)) (node (lf 12483739828) (lf 7527172396562072010796) (lf 12483739828) (lf 12483739828)) (node (lf 8781650092566125265038) (lf 1125990075454144548) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 9002902897670079692812) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261038684137005064) (lf 3277179) (lf 9076707904856236048426) (lf 1261038684137005064)) (node (lf 67624193450011) (lf 8043681238323460374586) (lf 67624193450011) (lf 67624193450011)) (node (lf 12617996333166656897094) (lf 17248698450) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69826975031351) (lf 8781415869095107444750) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 160532187643941) (lf 6862891440528599253016) (lf 9076707920249398837318) (lf 160532187643941)) (node (lf 1515697) (lf 9298239990318203011150) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 8560027915313891016712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 7453232287984164061210) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15772115115) (lf 7896044219945569435678) (lf 135255903092846) (lf 15772115115)) (node (lf 128107668906121) (lf 9395511308) (lf 128107668906121) (lf 128107668906121)) (node (lf 15705358564) (lf 7231763265011608305676) (lf 15705358564) (lf 15705358564)) (node (lf 3522847) (lf 9002758795676143108132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11745239183) (lf 3375457) (lf 9076689888258703278118) (lf 11745239183)) (node (lf 1482917) (lf 9372026947921477763116) (lf 1482917) (lf 1482917)) (node (lf 14027432137) (lf 1157560355305472038) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 130851279847436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107160603) (lf 6862873421732043227152) (lf 137450362978346) (lf 6107160603)) (node (lf 8389107771) (lf 8855419042361449857082) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 16778535034) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 108861181181966) (lf 2039929) (lf 2039929))) (node (node (lf 127005338443943) (lf 7526983236581629083676) (lf 9224444002425929318470) (lf 127005338443943)) (node (lf 125908377247941) (lf 9298239994716249522262) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853149) (lf 7748398197666958622728) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 9224137733462011756570) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 846773498580123788) (lf 9372026940224896368670) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15772262603) (lf 1157532865903755278) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 84671790792716) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 8560172045895129923620) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 110512261243017) (lf 3473729) (lf 9224281854147646013476) (lf 110512261243017)) (node (lf 7010555477762724118670) (lf 9371846801737359360040) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 747686059164614682) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063144) (lf 91268860657676) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 114910844559503) (lf 3244399) (lf 137450094542886) (lf 114910844559503)) (node (lf 16577388711) (lf 9371873826633658515502) (lf 16577388711) (lf 16577388711)) (node (lf 14631485651) (lf 1157560355573907498) (lf 14631485651) (lf 14631485651)) (node (lf 13724936103172250681428) (lf 6125057700878335901710) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537361549) (lf 7527046280379342618640) (lf 9076707919149887209540) (lf 10537361549)) (node (lf 4228243487) (lf 9372026963314640552008) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 7231763262812585050120) (lf 16711884953) (lf 16711884953)) (node (lf 68727731871803) (lf 9003056021156922195982) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128104984289447) (lf 8855274910680699322396) (lf 9224444004624952574026) (lf 128104984289447)) (node (lf 44535120453701) (lf 639585916092006408) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587351) (lf 7748542312855034740744) (lf 17114587351) (lf 17114587351)) (node (lf 3383707) (lf 115459056353306) (lf 3383707) (lf 3383707)))) (node (node (node (lf 909820593553129612) (lf 3457353) (lf 9003083054849314373668) (lf 909820593553129612)) (node (lf 11879702701) (lf 9372062974519473537064) (lf 11879702701) (lf 11879702701)) (node (lf 122609439695047) (lf 1107970179386490906) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826438094895) (lf 7748515293456293724172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14228553880) (lf 3252619) (lf 7748524317148222898218) (lf 14228553880)) (node (lf 12416639129) (lf 8043618185729653817398) (lf 12416639129) (lf 12416639129)) (node (lf 16443416787) (lf 1157562556476244038) (lf 16443416787) (lf 16443416787)) (node (lf 1135041811574325428) (lf 7748380186566983991310) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1318945) (lf 7527172381168909221904) (lf 137452107808836) (lf 1318945)) (node (lf 1056831) (lf 9372062994310682837068) (lf 1056831) (lf 1056831)) (node (lf 138003542139035) (lf 8559982879317617229832) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052860663316666) (lf 7305649328194964455450) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8560118009301034107016) (lf 9372080982320913285148) (lf 9076897078030818508882) (lf 8560118009301034107016)) (node (lf 128106595147973) (lf 725157614727577612) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 134149546344456) (lf 2105565) (lf 2105565)) (node (lf 3473689) (lf 9224443978236673507354) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112710479126669) (lf 3293523) (lf 7453367402570055188518) (lf 112710479126669)) (node (lf 1523894) (lf 9298077842039919706156) (lf 1523894) (lf 1523894)) (node (lf 7583965263) (lf 891803996489564198) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 8560199054298754662412) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253513) (lf 3391869) (lf 8781596028473365381162) (lf 1253513)) (node (lf 12685107355) (lf 9298077849736501100602) (lf 12685107355) (lf 12685107355)) (node (lf 14564384979) (lf 1108000965712068690) (lf 14564384979) (lf 14564384979)) (node (lf 13798732086116386258998) (lf 7305793436785970806798) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 125906229469349) (lf 6862900447727854010392) (lf 8781596043866528170054) (lf 125906229469349)) (node (lf 2105521) (lf 9372081009808703979598) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 9076536749378697986056) (lf 6241869901) (lf 6241869901)) (node (lf 69827243729007) (lf 8781397861293667696666) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 33538124898341) (lf 9297996769550045495326) (lf 9076897093423981297774) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 1157559254048997388) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 78074720927756) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 7305676355290286866468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13892837519) (lf 3490145) (lf 111061815083046) (lf 13892837519)) (node (lf 12685058213) (lf 7600869301964008489006) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 1157532867782803498) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731607728) (lf 9003083041655174840332) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 102815008792731) (lf 6198808649475800924176) (lf 9076897056040585953322) (lf 102815008792731)) (node (lf 8389107757) (lf 9150666026733141884986) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 1157562559160598638) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077753) (lf 9224263827654508593166) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 126456052383911) (lf 9371657643955939688476) (lf 8560235117180634153034) (lf 126456052383911)) (node (lf 125358554284229) (lf 9372081014206750490710) (lf 125358554284229) (lf 125358554284229)) (node (lf 16980353229) (lf 9002776794681489833992) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 8560172040397571784730) (lf 1056889) (lf 1056889))) (node (node (lf 26941189316623) (lf 9150368779262130241576) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 909815644944941070) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 9224065668171392303116) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 9076680879959936892964) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 109962438312073) (lf 3178821) (lf 9002956954059747770404) (lf 109962438312073)) (node (lf 8781505959783715618958) (lf 8855364989270316662824) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 891801247240732698) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 9224119711366920847372) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 9224471006431507546150) (lf 7674566190327676371080)) (node (lf 16577388711) (lf 9371927869829187059758) (lf 16577388711) (lf 16577388711)) (node (lf 64327672045637) (lf 17248583748) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028053) (lf 7453223274187839537166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939724) (lf 9371720687753653223440) (lf 8781596042767016542276) (lf 8117414157133615939724)) (node (lf 12819325103) (lf 8043708269816829296716) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195851) (lf 8559928836122088685576) (lf 67626341195851) (lf 67626341195851)) (node (lf 67627683373115) (lf 134149948997646) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 97318121808009) (lf 7527172387765978988572) (lf 127557442535506) (lf 97318121808009)) (node (lf 57729796874311) (lf 765700456466169864) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587295) (lf 9002920909869565952008) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 9224317877447106904090) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217707533) (lf 3195211) (lf 9224471005331995918372) (lf 42334217707533)) (node (lf 11879686313) (lf 7600842279266732589100) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 882795697723179044) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740299874350) (lf 9002893890470824935436) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14429905049) (lf 3424633) (lf 9002902914162754109482) (lf 14429905049)) (node (lf 16711622837) (lf 8043708257722201391158) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 13557309514) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440377431) (lf 9076545759876487626766) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 270353) (lf 8043699229632225706000) (lf 9076897070334237114436) (lf 270353)) (node (lf 1564857) (lf 8855401038958056620110) (lf 1564857) (lf 1564857)) (node (lf 138003676356811) (lf 9076491713382424199176) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732084829) (lf 90170288537626) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 163830319906859) (lf 7822194193255813709854) (lf 134155988795496) (lf 163830319906859)) (node (lf 128107668906183) (lf 1157518572118163468) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 9076870015751124008968) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 6272640672762163413028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 25840603766799) (lf 3490133) (lf 8781532975879558823974) (lf 25840603766799)) (node (lf 1387172460931514421) (lf 8855364991469339918380) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436448785) (lf 945847192018108454) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762097385646) (lf 115458116829196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269787) (lf 3506557) (lf 127554758180906) (lf 1269787)) (node (lf 16845889723) (lf 8855364999165921312826) (lf 16845889723) (lf 16845889723)) (node (lf 14967038163) (lf 1157555961688080488) (lf 14967038163) (lf 14967038163)) (node (lf 136905775308983) (lf 107761669537806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125356406538405) (lf 7600842268271616311320) (lf 127556637229126) (lf 125356406538405)) (node (lf 46734412161093) (lf 9371927890719907987540) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 7453232278088559411208) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 7231889373497756303386) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11068316686594672459788) (lf 7600977379558972555294) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081294923) (lf 725164211931660302) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 9224011624975863758860) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 93469494558756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1187857) (lf 3195235) (lf 9224281855247157641254) (lf 1187857)) (node (lf 1396149973103861798) (lf 7896044228741662457902) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 5839167571) (lf 909820591874850858) (lf 5839167571) (lf 5839167571)) (node (lf 8255348851) (lf 6051225688587089690638) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550660251) (lf 7600761199080276983824) (lf 7748524331441874059332) (lf 12550660251)) (node (lf 12685107357) (lf 9372062984415078187066) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 5239505895649074839560) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 8781559984283183562766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 22542605918217) (lf 7379472334386467536924) (lf 9076743951245441122378) (lf 22542605918217)) (node (lf 1468220762757857351) (lf 9372063002007264231514) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087631) (lf 7453367386077380771848) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 9076680874462378754074) (lf 2105593) (lf 2105593))) (node (node (lf 61026049777679) (lf 7600878305864728363048) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688525) (lf 945844441963970574) (lf 51132458688525) (lf 51132458688525)) (node (lf 1621361844068098120) (lf 7305649320498383061004) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3506477) (lf 8560181053094384680996) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p40742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa631485cea54f176c20652a598a2314c1ad52998c424a62951c6710cb54a8613780b0a44f0f8c91381c0a53f0c7c17447a38f46232c41f5255a4aa1f72468c86d11a1490e2e3924302cd4a7603587a510594a6e8f6883ea53317a42e752978c4a4a562f385cea52701ac948c7df0f4b22dc3d2528f8ec2179c376480b91c6202a946c6210b9d4a2e2f485e3204d4a263bc866b250f0cec45388a9102d4a1625a8494a50723644515281916e233293fc26f04e63822642c8e310c5213645088e31099282613c8160940f1e043be877b16ae18cc5a7484183f607fc5f5478586ae0d14311862b04311cc63c0877f1412280c2fb8a0680f7058c3c0877d0ef60d5c1a287310c421ccc39a8519058e0b8c42086570cb210540fa821700f6111421f87849903497c1c0478990da20c23c2c789190231ec1f3883f0f0a1f744158c84a4ef1324065478983861fbc3fa87850f121f74415884507ce329c642c38502d6132413d80ca8f0f1e1c642527383ea070a581c1f90385210661787310bce33b439886210efa1dec93985df0e6a0b1c3c0877f19ba210432e81f51606070c3f787f10f0a1e1c3ee882b110205ac0b3927724fe17ec5c286cb0b8d49fe93987310c421df43bd8735058e1e04420865d03ea2c0c0e187ef0f0a20ac3ee816b0fe21e1c44083830d9a171a93bc6c70bfa0e0a581c7310c421df43bd873505c60d140b183570f02210432e82170e6617242ef927324ee16dc2d7854b19ba17a40118b02a4fb059c93dc14f177f48dc3ed4b038b8216f42db8359069a047c9058c930de22c0c93d84b507b20dda581cbbf19021dfc2e085bd0b6e0f442078c7707360ff4581527b896a328606b80b2908349dc2d787310bd2170422484150c421df43bd87330a3217242ef92730b6e152c66e8ca10f0e21041f38cc0994320b44408381070a0e541cd84c9092632842598c9e994317042db8c1b19420dd493cc023082149de05392768f171e2c3fb52778e6218843be877b0e66150466752758f16209a939c7310bd232b2938c3e7244e070a937d215070149b63c587e4a4d71f941c292698f1620ca933c8cb0f4549962e085af0a821124931c4e3019549863c0877f0c2a185c1ca817b0702059c92fc83110da1f8a92ec5df0c29496e1ca839b06ea328a92ac8cb10a148c691885c693f322dc42047318efa1dec398873313f2495292ccc31014e334292bc78b0fb149566679253814e30ba928c151249f48dc3f6485790da215a926c03f17a5492e2e3888310ab226c42a524983f606fa923c165248b171c921c7dd119621fa920c181029d48fe0ff816a93f31cc43be877b0a821cd417189f8a47b33d420e8cb2a4770e6c1c041c98392058291cc4b30d5d48de46487d0a46b488c1f2521f95362102905c77f0efa12dc35749f999ce487c163851913f222043c387f123ce323a4fcc9f90bda323c8f387f50f12211466091e3195927e62e489f9241648ce3bf877d04e21ac24fcc9f9191d48c6442922fa44a0f9a4fcccc123ce1fd43c4884507ce107465685e3189627e40c08cdca45b220460d521f858e14646738cc1243e323a915c3e5245348441b1521fa3ce487c913c7f5244b21b4422521fa43e0f9a911c8450b8e1e244424a2f83f647fc8f349f982c60d141ab82190f021dec1a981af191e07ec8f389f513f21fd43188789198221141f347838f06207c1b249f78f021dfc3bd8a37145e18cc4fb47318efa1dec31386290e621cdc66085b70b5e152c28c85cd191e339c0fd921f07ce20fc3c287dd244329e412b521f882a1074656921d89c60e4a90dc41d24330f9c90bc385242b481441f521387ca0d9c908c83d241f232440f520d8efe1dec27086e4a3eb17042d784e30726032c03b844c94f309ec0b547318c52189c39882c70b9a1dec3bf8a790dce47d46478ce723ce1fc43c38881241733b460d8ceaa40309bc0b051ff8fde1e143ee8166a3eb172c658c77f0efa09cc3584c1b8cfa171a53cc5cb0efa1dfc12686b104f60b1c53c8cb123fe0a6460d849723fa13249008c97192231ec33e91f52413171c1c2920790fe4816465882aa40307ec6734c858fe2070260dd201190a07ec60d51ff858e09ec2e5877d0efe09343588a79196247fc14c91fd190a30e46148c1b0d0a480e2e38a9d0385334e45b87f0990b334c2938c84a40330c4661852719a147fe1a2824d04f60b1c0b18357043217042d7844714ee47d464891f7a3e2070a8fac27b058e47dc1638c7b0532479c65987f10cfa47a63c38cf39102171a53bc77f0efa29dc5498691152932c664991f519e529e62e5877d0efe1ac40b1834506ae08642e085af23d2111c8ff8a79152232c4662841d19e547fe2d785c1088e339c3c0877b03f631ec640841d169618cc5a251e98b961df43bf86b123fe0a648fe91e8a3ff058c1a28357043230cc6188c1b03f629e28fec4e3092d334e6698cbaa3d33214675868119ce171c44087870fe247a253cc77f0efa29e2669cc81198633148f3868123f132166698cd919a2321433e91fba3ce47e62e38a9d8fe22a6e45b888094f32a6c54e869114f147de20e8c8123eb07ec8f9d1e723e305ac8f7c7ef23db232c3ee51eb8f021dec1068658a3d3479c0538c84a3cf07ec0e151e583f605aa8f1c41d07cd47861ab835302da06ba8efc38707a1) (ReplayFast.packedGroup 6 0x352561c62523d52ae62e0835906ae00540524ab18ef62ae41378ab0957b17543c0877f0bca064c30b4ab98efe1dec59b877d16721a449198cea955718a4523c77d0ef64b5a500c5c7243e0f8a4e5d275029925963bf877b166e1df459c86910d1e2ac459380af015a268c4b2813b0ace0be408a85030562035446cc7bf11b21eca4c8c791114d2586385877b0efa2ce42db85af069a0d14174854f15b21c5c596492f86ae0d344c848bf8212074c01d805b17a522963c0877f0c2e005c30a461f8c3e172430e4667974e2e8c1cd8baa82b31dec3c08ac90cce2ae4230877f159617dc0ac8a470ee208bc33688a50f1e1ed44978961056204f427f80d082b31dec3c08ac90efe2b2c3338ab90bee1df45668357069a22fc3488aab19ba05644c8c1eb004e07ca0acc7810efe05640a9861e917f22fc675492f917e28043bd877f15961df45668ceb0d2202b455548bf94021dec3c08ac90efe2b2c3338ab90bee11843be8acd0ee21a244e585d10d6222fc523822f05ee19b4451878d11ae1d242b380af132122fe4e585d10efe1df43c086670c2a1ac42f2861f0d1228043bd835706a60d349678153000207cc98180390ef61e04564877f1596199c55c85f709fe11843b882b10dfa22fc3c78abd027a1eac4c88055125e08d40474abd8ef61e04564877f1596199c55c85f709fe1df45668771261128063be877b159a1dfc5658ac50d1e4c3c4e5c77b0f022b243338ab90efe2b2c2fb8cdc9093175c1bc46b98c6a339a333c5c10cce00042de89cb07b217d4500835d0ef61e0456486b9157a11743be8acd0ac61dc41ac8357158600e420088490f1a228c3368235125e4ab601180a29397272c561c77b0d722af433380010b820d641ab8ac294031dec35c8abd0cce00042e0835906ae2804561c0a5263e24ba500c667000216f42e083d313971dec33380010b820d641ab802500464b340518c05139624bc0308ac3070e032a35cc5c10b6e4ab43be877b159a1dfc5658ac50d1e1e0456486b9140217e466e930f99d6174499146b98cce00043bf877d0b8216f41ab8353261e33ac98e85f507b606dc1b4836b04f21ae298ed30f19d617042db8cdd0c1a4c8c1b4931d08254c8e3bf877d0d5d4c762e085b706d24c4e014840ca61f1dec3bf8acb0efa2b342e085b70d1e2b14956c369081a00a42094667975e1dec3c08ac90efe2b2c33385f914024c3c9898017002a2584497813d0a0611949568abd263a4c7e3bd85b706b20d5c1a68bd3007a00fc4c88a47023e00c40f752ad8ef61e04564877f1596199c2fc8a01002a24bc00b896126264c3c2e085b706b20d3498f841308220da41b58bd3255a291c01d8991264300cc08f52ad8ef61e04564877f159617e4500877d06ae0d340f992ad02a61ae298fc77b0f022b24232877f1596140c09e931d80724c6e04793118f561e3c3da80d28ccf1dec3bf8acb0f022b243be8acd0ee22ebc66e83c107964c3c33388a50f1e22fc9899311158a1a3c27d86fca6231dec3bf8acb175e4c4c66e83c10796327c656839509324c4427a931987064c5e1b29315a41e20a2989c2af0562280400b8960a6232ebc66e83c107961dec3c08ac9261e199c452878f117e1ed45c6877f15961df456687710dfa1a4455580d32605199e3bd878115921dc42e085b70b5e19b4333845d08ae11943178abd158624bc2098091089d4c3e119823514020054497530d8a5632ea985c23508ca19b2984c2f90ace1bf43a488bd260f236446b5305a3f20702981c0ad12c14c0634784fb0abe1bf4251885911794bfe1b392fd904e495c0a852ed977e05a293ac7d7104b21b441247d98fb249d41b346078c0e173a956c77d0ef62b343bf8acb158a1a3c3c08ac90bee2ae42fc8a01002e4bb495680b6a5f71e543dd52f98e92236c3c7880304bd4bde26286aea5eb03ac38b8c3aa5e70d8c40fc5c7103e4bc6464887c8cbf323c5e981d91895197632f85cd0cb94bb6018835925da00b496652ed97ae030c06b802d25d94bbe3e2879311be1d22976cc0d0ef617041ac83571766028c040892ea5d70b9412b52e9991e339c0fd8c66a467176491952e785321b9a971c77d0ef616dc2d7862125c61ccc082854aa5cb179c32b52e38efa1dec3108734a5c317a41c952df8efe1dec2f386e4a5bb0094617522b87fa48aa96dc16725b300343ed879991921e62934c77d0ef61ccc2a2807a8fcb1f949348382a5af0b8c39a52d58ef6166c2e252d38ade03ec08f52d1864203fc09a52b98ab615f495c52cf847e054c0d652b9a572045295fc5af0ef64afa966c3450b5e04d2965c5a70eba238443749db8baa057a4aac06300c225524afc23703dd0fa6234858f12be276c2e283e90a1a0de233dc78108ea19ea5e0cbc117860d6a964c7810cf5257e2b4856b06f125664ac805f12bd4b06409833a953b171c54e81be93b711a496085c49383276c03180611381276e4ed805f15114b1e0d681b7258b17940bc52c382a606da960c3b508914afe224844f0c46196295ec79510f54aee3c788bea573169c3df88d910e14ade46c87fa90b3236442c48778f2621dc2d3484b90f2212a470c8e311c14ad68118527202d4ace28987069883310461f835aa563174c1bb52af85be0a3c12b46138c261c22956c23f0606054c0f452ab822a09843e088c11005)) (q (ReplayFast.packedGroup 6 0x1dec3c0808315661dfc5c2810916e213d404388130efa2e1c17c813b0ee20cec3de86f90d8e056405d89ef061e093457d40878f021dec19c8231045a28cc537877b0efe1e045c287710f7a035c04386fc82131dec3c08083156622f4409877d170e0be409d81130efe2e143b885c106b20d5c05e80bf13de0564153831506761ef406b80ad014a2d8c4a384fb046208b437e8a3314de021e2fa92c28107204c3e487b30efa1dec3c08b8705f204ec089877f170a1dc42e0835906ae0aac2af89670212168427a8b71017a02fc4f78159062a0cec095805d0142251c04387810ef60cd4041812b017a27ba043c77b0f021dfc5c2810909fe2c5c27a8b710b421ecc2af89670556204c3e4877d170e0be409d81130ee202f405f89ef02b20c5419d812b0462021c5198017172904263bd877f0f022e14155877d170e1a443b888bd0dfa1ecc2af896710e223642fa877b0efe1e045c282ab0efa2e1c348825905f2159c09d810902261dc42e085b70b5e0d641ab835301ae02944a3803d12822b2458b928308c606dc2d38149017209845a88803096a1e3c3e088db02221d1406f852311a92b262e085bd07b60da405c48d98bea1dec3bf8781170a0aac3be8b870d220be42b3811306ae0d4c56480d702922e540db81851465157e155813b0a060342089c77d0ef61e045c3877f170a00e40898967027a140c15893230efa1dec3c08b870efe2e142af8ab30d2201444f98cea8f7f1dfc3bd85ef166d157e46c877b0efe1e045c2811312ce0ac4281813d00721df45c3826f0abe008c66280d50f661ed43c6878f0f7e1eac08a89b3009e01240288a6f128e2584116845f011d33163c0877b0b820d641ab8353000206dc0518a330006251a46cc77b0efe1e045c2811312ce0ac42fa8273004a00a466288d916c533163be877b0f022e1c3bf8b850ee216dc2d7868f260230cc662847b0a4e152c5bd48d98efe1e043bd855f170a044c4b382b10a0604f401c877d170e02bc46c89b28fcf1edc45487e6a65304f4994455f8efa1dec3c08b870ace157c4d980af16c548e63bf877d24714cd646087b4a64726cc2b388d9822a23640684815902a0cea46fc35900464c8a46ac70b0a9a2dea42fc5d30c2920263c0877b0b824afc32e47c7827a4c6a3e2cb63015e2aca3c9c79310bd12962ea8614822700e43c0877b0efa2e1c3bf8b850b8216dc1ac8023004a00a499a92cd136627bc09d8567022a1f043c7885b0f7a044c99b815913e602fc2068b7106ba131427a84a516c51ef63be877b0f022e1c3bf8b850d1e1a445b180ad15651e563ca88088f2f07f463441138efa1dec3c08b8705f2159c09d87710b6e16bc18a88d502261ef43e287970f261f1c46f81290e8a160c385854f16f5235618a877b0efe1e045c282a70efa2e1c17c85670ee216dc2d780e516f6153c385807b0e8a09fc46a933991c6201a99bc77d0ef61e045c382f90ace0d6496689ef0efe2e143b885b70b5e30cc60680e502462dec2a7870b00f61d1463588d5052a1e5c0ac8807054e09fa99ac77d0ef61e045c3877f170a01444f980ab16c61a3c6754b518f021dec2e085b706b20d5c1a6840f07da00bc01983eb16f6028408f92cd16a2251c4d989ef00c203945f0533390f21ee2998cc5918f607ec65752758bf649d2984c7810ef617ac10a8658993732ac65e841d19bd2cde14f86e6822b0be408a4667966e199c64d83a319394a0e3c0877b250617dc98452838f021dec9418b16a5870d5c1a992c2960b17e458253218b6e0d641a6932101654cbe3da88c110e51eb63c887ac90d71e5443548a19142238c3e3532d81ae25a2994c0d511b2045245ac8cb116901d61ac8179018601d4994532b86b20e4c0628077265303d496653278b820d641ab838f0036012403880a0a63f1dfc3bd931e93e727cc97cc27313fb0a5412949f38d1225843bf877d0ef61dc41ab8353246609cc658892f0ba206bc66e8c671896060451b8a3913fa27cc2b182f105564be2992c44d07254c8e01292cca63f13b4372531d81ae032259bc66707562cda987ccad199e133467653098bfa28ca981c5d902bd4ab61c792ab80461132941c5f9142d49d60038baaa43f1df43bd877f17121e045c385c10b7a0f6c58e85f7000a2eaa8f5c77f0efa1dec5c486c716ed2e9e3be877b0b820d641ab834d014a07cc4a5924d14e92cde1ce8caa965b1e043bf85c10b7a0d5c1a981ad07a6179430a4849898a212256cc29f0dd12ac61e5837493470d9c4b2d275029d25864b089a3128200e4000896519d629662e88cb0943b1e043bf85e5033a185a4d1c94115620d644d18295125e00940118ad9259a030c054825293472ebc5588c4b0ef60d5c1a98a1c92832ac43bd85b706b20d5c1a681f314b2197c59b8941117e2cb44d14a1d835a319c0bf8a1c966f2ac43bd834d06ae07cc52c865f0b820d6401680a0966705fc6314b0580062eaa4b0cab1125e2ac43bd877f166e1e0459985b706b20d5c1a9834d14b233742fb85f9160a28740db8001002a250445f89a312c2197c596c031023d25863c0877b16662504232877d167229645c682f7045e1dc401c8965011e009c01480250f5225843c688d70e852c9e90385c68ff708bc17b81df0cda4a0c3fd4ad98b820d641ab92ad00b52b2609d92aa941317645044ac58a06) (q (ReplayFast.packedGroup 6 0xd3456181e90cbe29d2092c1890ef61df42e0835706b20164051894b05ee174c3c0877f06a604940d685df0c2d0ec63bd877d0b820d5c1ac80590146252c3c085bd0b5e0d141d883d9157a04942ef8809042e189432b8565806a11221d8c0d30ef61df42e0835706b20164051894b0efe2e240418b1d0bee0ec46018bab01022f321d8c1890bb61dec3be85c106ae0d6402c80a312961e043bf8abd07610626069877b0efa17041ab835900b2028c4a587810efe16f41e98189163a199c55e85d50763497409241898b821df43bd85b708262e9c59c40d38efa1dec46f89f10ef61df42e0835706b20164051894b0b5e00a4224808916ad01663be877b0efe2e24041800100b217dc2fc8b1d1472109400b801512d2252c09e82b10a06119498d877b0efa020c3bf8b8900b217dc58e85f9147200544a58017084a00040698191024a18bc04184650efa1dec3bf8b8912d2140c158813d0ee203543dc8879115619a2069c03901061dec3be877f171201642fb8b1d0bf228e400a894b08ca005c4b48503056204f42e085bd0bea0f44212800106b216dc2d7834d01aa1ed446087ab011a034c0599321023e112407a874316ad034e01c877d0ef60d642db8357069a0da459c803d007e26dc53a811f006207a202cc77d0ef61dfc5c480d31146034c21283b10796015c3bd877d00b2252c09f8001031221e43d7808f0b4622b440e87eb0f721dfc5c485651472005c56289688b47020c3b8866c8acb00e43be877b0b8216dc1ab834d0316052420981f3167200fc53a41898ef61df402c894b01a60ec402b842500021dfc5c480830ee21fa4455866b0c5e04940b1819d14720abc0c4405981a600043be877b0efe2e241ac85c106ae028400a8013147225a4157877b0efa013459c877f1712140c01c8049009626dc53a85651075015e000877d0ef61dfc5c4808306b217041ab85a50b46119422e894b1672028400a801300b2015c01c8a3912d229d44db82af10770bd499443b181a61094041877d0ef61dc41ac85c10b7a16bc1ab8c0307a232ac1d8883b0cd6119422b845d12962d5c59c80a1080e112241dc0010efa1dec45388a9265a1edc5c5877d0ef61dfc5c487bb85622b12212c0830efa1dec1198235147200544a540d38efa1dec069932c87631df43bd85c10b5e18bc213844f16ad04962e085af06ae0d144b340d38efe1e0406680d30c3e06744bb40d38efa1dec3bf8b890ee20ac458e84ff000204f406987b910f2231437d86bb010611843dd881d10760ebc43d83590b8216bc1a28c030762169c092842513e22d5c09a803308910496601877d0ef617042de85af0b12161c2c1812516ae2ddc5c08c2b0892150c27743b181061df43bd8b1d08c200043bf8b8909fe04f415880d30f76207441d83b1019a0d642e0835700360284026802916720fec65e4977803617041ab835901421e043be877b0b5e0d1401480270892085c554865d25d1259e227821f1281251e10f8aa892831df43bd8b5701062aa431a877d0ef62d5c3c08aa90cba018c603491f9156240e43c87ae91bb08d4232808a91b704f406948d98efe1dec2f086e491af252c5828a3891ab32f42a58c2b117b149c5c048a3855e0ac451c87a9802e25a23a4c5c10b6e27cc65885c90b96175c98987488f2317443c6c5e10b9d1d0e03089f085ef020c3be877b0b8216f41ab8353036e0f6451c9275163904564f98113007200940148051009a045452c8a0919ba1df43bd877f1712020c1ab83530bf217dc51c8b1d036e005c13980b0822b1a24041877f0ef61dc41ab8353022a26d44c08903045e0bdc09f84650e86235c46e878d0f221ea445187fd011e4c2c0ef80010bea17e40a481b712f50456344877102760be42b392ef0229204e27180c490070ee41ba48018bae48e23e2c4990d5d1e3e2f183da8e9317042db85cf0bae104a2afc55f1362267407889768abf1e3c4ec80e515e90aae139825482270aac017811287df03c461d42ab8b6e0d341ac82ab023e17041ab80a10f8a044c01a826107d60fbc2af8357068a08742e0835901421dec6478bd3180a339c0fe892d131e00ec522426184c225823a1c77d0ef626dc3b885b70b5e1d243a185590e16153c4d847c98bf20abc943866c8f8b0d5c1a6923303e51ef6041877f0ef62bfc2fc8a0c8f1f03ac07189ec8dfb175c2e743398ef60ce44c745a185a207022afc7810ef6118e2f4865686731df43bd8aa9153e4bd4543433381d630ea155c033022509863bd8357069a2f4c0f782611206010448f4261807a00fc4c041138b8216dc20889f281070d3408985b706b21dec3c08083136609844f9811f0b8200cc208426199d61dec3c0808313661df45c3877f170a1a3c34887c4821300ac08f408980c23012043c34d068a18ac31382e881071dec3c08113069a0d5c04181f314de16dc2e08087082200d432f40878106044c3c0877b06ae0d344b081f314de02160208bd281070524041878d10021df43bd8781170e0be43bf8b85010a09bc55940858d220aac13040838ef61e0409d877f170a1ecc04189670a060ac4068408382261dec3c085c106b20d5c041894701ae0292041c77b0efe1e045c2810916e213d443887c90efa2e1c2b3813b02261dc40418333054e056405d80d713de161c2d3812b011202145ca4083917a) (ReplayFast.packedGroup 6 0xd1402980570782028c4a58075002604d405e80bb159a1ba48f58bb5010200945ed401380260164029805707820edc1ac877b0efa17041ab80a3129616dc1a289f100be01845548b5701a6087c10b8439081a2ce40138ba681a71df43bd89f100a601642e0835706b2015c1e080a3129601845ab838701130a54065407580260d4c1ab805900a6015c1e0877b0efa25a42e083590146252c1db80750312000c51c81ad02c602043bf8b890a060ac409f85af068a0a540688acd01861ec43da813511c6230406f88070f8209fc198830d021e2c0407b89b680eb1df43bd877f171225a428182b100b2014c02b83c1010617041ab83590146252c2328235027e178c2fa837b0ee216bc1a2847b09c648740688b77018a1ec43dc813511c621e443188ab099e19ac2be862f1702150c226405780a61df43bd877f1712020c03a85f91472020c009835706a606dc02c877b0efa00544a5842500ae00043bf8b89002e25a428182b10ee204fc06a87b910f222ac334862f035e17c41ac85af068a0a540bc80c3043a00c409a407580a6004c3be877b06ae0d4c624807512d2035c5d581b701122ccc51c40758efa1dec3bf8b890a0601d2044c0130e92338402c877d0ef61dfc5c4835706a617c43df829519c605dc37981b70f5201d6044800100ae01d2044c0130efa1dec3bf8b8901060d642e0835706a6028c0db88d680eb1df43bd877f17120ac45c580830ee22eac06a84250f7221e4455866c80a701641bd877d0ef61dfc5c48083163a11842fb84ff00a60ebc41b88a90f6e01d45c5808912d20ac406a40898ef61df4041877f17122c742fb805300ea035c5d540758efe1e0402c85e30c2a174c1c887490b7a16dc2718189098e035c99380b280a71df43bd8b1d002601643a4877f1712020c3c083590b8216f42db835706a60004051894b027e08d40408005000e25a451c81b70bc60e441c7861509c602f405f85cb0ba627c456684c7054e0c545b3805317862f5c24d8bca80a7020c3be877b0efe2e242fb8461002617042db85af069a0d14012892f0052009c53a844d0a9618bc399928905d20bac580401380b21df43bd877f1712020c1ac85c10b6e16bc1ab80130146252c0698053163a02242fb8c0301022f34092802500522354666405380ea033406980590e921df43bd877f17121e041ca80530bc617541db861702f60bb46068bef001e1e7c407882706ca1a4c1378ab485db0bb43be877b01a617041ab83590026028c4a5834501022f4c46f802713e2085c02f8aa880a70bb403a877d0ef6034c2e0835706b2004c051894b0efe2e2404185bd06a60f6c0da85db1472057c0ae85f9015a300c1bc808100a62f32176c0750efa1dec06980830b820d5c1ac80130146252c232813f00b21d243bf8b890ee216f42d78345157a0f6c252838716ee13d42d1813501ea03fc05d8101136e2c043748b8105da0bdc04092b88b47176c55e80750efa1dec06985c106ae0d6400980a312961d243bf8b89010627c4065829f05ee020402f8aa902da28e40af815d0bf202b45e6805306f1129655e80590be201d43bd877d0b820d5c1ac80130146252c3a4877f17122d5c1c980bd09da27c403082f7981a300c3788c1080eb1df43bd80d30b820d5c1ac80130146252c02c85af068a25a40028003163a28e417b85f10326487c2d18387128205b406180750949168e2e0835706b2028c2d78345018a4cac252c13511be02cc018836904c10bde3bd877d0b820d5c1ac80130146252c09f877f1712140c15880d10f7221e445580d3000628e40418465046a1dc41a981b50bea19b2069c01300b2034c55e85d505ee0edc04442f781a6178c0c484e30e922ecc3c0877f0c2e05ec5ce88d9176a19f48f582afa48a05a20c5c8870b8d06265d1874917661df43bd85bd0b6e2ea4263849b16cd034e3a48bb30efa1dec3bf8b8901060d5c1a98bab0bf21bc451c8bb5036a13b456c401382921df43bd877f1712020c00080d3084a062400a8013147225a42fc82af031604f428187e701a906260698057084a00043a4877d0ef61dfc5c480830ee20d5c1a2894b027e06242fc8a39002e06444b484a518d60ac428180d5181a1ee443c88ab05ee19a2252c77b0efa034c3bf8b89010606242fc8a39002e25a40c8894b027e015c21280010ee20d5c1a286f70dea03543dc87b510f2230445587ab011a19a4317821f155207fc63343b1807a2ce20c4c77b0efa252c09f80d300ae109400081490efe2e240418771031218bc33588a7115a22a440e87b70fd6062c51c80170f7625a20c5c2af0315062602c80d3078206240c880d70031062666f8c030efa1dec1ab83450312318a069c00100b20dec3be877b0efe2e24041877106ae0d1458e84610bee13fc1d7883910f222ac0448c0301a6252c00e8235032219ac63182f78c5e06260ff894681a70164044877d0ef62c741ac85c106ae028409280d30bb60622092c0590b8216bc092838d072200a42f4844c831301341ba40d381061df43bd877f171217dc3a485bd0b6e327426380d316cd0496271805881a71df43bd835f009a2ce2044c7810efe178c252405981a60d5c1a2877b0efa17041ac80590146252c2d7844f128208745ab8031026a02244f840d38ef61df42e0835706b20164051894b07620bdc09285e501a6)))) (q (q (ReplayFast.packedGroup 6 0x47c0c485c1082216bc1a282e90a9e20d440487b5107330bc41bc52b19e120d61ee85b70b5e153c3be8c2f19e214ac3f34809985e0b4467848078b8216bc37a844c810b02143f5cc05005e330231bcc2319960b442db85af0a9e1df431b8757199217bc62e81fb0f9f2a043878a848c6f1dec04183390c6a2b8a207c39b06c502160e28c8f0b9a1e043be877b0b8216dc1ee87cf180a008c01584110fd6103c03d87350e660b1c28c808512c20f94422886d0fea070c67386370c662c82042c5b7069a0d6408f81c5191e0d5c1a28ce7010a07d410c92710be21ae620e8cac810b1e0467383dd038a323c35c8807010a49c43188bd300822632042c7810c6e18cc04289a6900f17242e081c506b20d5c0c4865f014a319c3d7c19102b91ae63c081c10fea21b442283e70d7218c431b8a428d731dec04186b91489103e3f585b7069a0d64011802b023e17041ee8411038a323c2d78357068a0ba42a7880712c220243dc87af066618dc10c806f0bde103a3d7c77d0b820f742db841112c21ebc678480992c21e045948ad5163e18c43db480787ba16dc2d7854f069a0d6408f87810ef633c461782d10a562b74577899515ea292c318804117a91fae01580230f020714647877b0bd6179c32e81f500de103c3f4c07b18cd103e1ee85b7069a0d6408f81890b8210443be85af068a0ba42a7840f19e21fa43f5870f0e3a2b5a3f5c9a1117e24fa3f4ca490e3a2942207c3dd0b6e16bc2a7834d06b2047c2e0841119e2103c61782d10a561ed64ca88bf1265103e1ee85b70b5e153c3be81bf0fe222dc44087e707be103c29587b48fcf292c3888a6a8f9f1f040118c048f8307141ab834d03dd0cce19987bb8c6e18d404143338f020ce43188a83131a1c7419947b9986214ac67b47b798620b4467b47b5987630e42928c1b1852200461947a9924a24f4032890c838b1dec2e6877d25ae0d640168031004e0d5c2e080a1006a1e043bd85b70b5e153c0e285e9089219740e384110f5233042db834d06b2047c5e98c2f19e214ac48e893f008224023d4c02d006200d401381c50f021dec2e085af0bd2112432e81c7180a16dc208854f06b20d5c0508cc10b6e0d341ac811f185e33c429587a9134a22fc52e47a9883e32b20e2c0350b6e00c42d7854f06b200b4966834d004e047c1ab85c101421dec1a2844d038a308c6658bfb19861ea40e5821f0abe17bc3ab8cc88f531e043bd87a90f6a31740ff892b124e18c449647b58ef617c42f78ca71992109c3ab89448f531e043bd87b500c2018c4e386311391071601a85b7006216bc2a78359005a4b3401383570b8202841a281c50f52108c20f8c3119ee32bc29585f1043e1edc487806512511ede030806313891ea63bd8357068a301c5f08c13083a14ac5f985f10bda087c6088757010618d454f41c5806a16bc01685c1089a16dc018854f06b24b341a68027023e0d5c050877d0ef61ea46188bd5180e33dc2958b49134a2d2c4a189e10e2200ec02f8add14ba071454847a9806a16dc01885af0a9e1ea467847b58f62017c4c480e515211ec63c0877b13ca278c31989c28f53009c01a80310f5214ac2928c29250a103e2958bbb0efa17042db840f183a0ff44b087af8e1e2c8a3d4c7810efa1dec5a28b49169618cc3888a9103962b723a7c5cd0e931df43bd8735020a1cca3a3c26f01711d0e295875716951bde2e3920707011bd62e685c10b5e19ac2f484488de72a245868633160d1a9e4e089388cd71e043bd8357068a197432b85eb042d035609d82ad01a918ee35385ce8b4b090405045a38c7a0f8c296d225113914862c8876e89eb18ec2fc86d2894b036c05b43d78522095c19080c287ab0f542dd83d6894311bc2b585c488b71de4335442588ee02821d8c2290cd10ebe35585730e9d0eb617c87468663174c55842f78b5216b420842ed8a0e165423485c484ff0d7c22d8400821f04a4296886b0f9d042625b849481470ac428185a7265e0342009c013005a028c0118012814716dc2e080a30212103c01780128213004c3be877b06b216dc1ab834d167207bc53a8bd3008204244db40a38b6e004c015834d06b2008c08f85c106ae028c016802f021e02940c4c5c10b6e1044130410f8ba60f2c208837481a71f940b440a381a6004c02e877d0ef61dfc5c4808306b217042de85b7069a008c015811f136e04ec05185f70bf22c7451c83d9002a00042128017129625a423282b10a064c4404640a38efa1dec2db801300460d341ac802b023e00b41ab8bcd190e043c25a80b904de31240f480a2821f004c0178cbd005630ac3be877b0b6e16bc666854b11790436208837281a70d74009877d0ef61dfc5c480830ee20d642db85af069a0dec0698b1d08c217dc27f83ad171620d441b88c1115221cc42e8023179a00ac0178c2b023e32f44db810d0b4e14845c0854b08f612d42508b6681a70ee41a983570ef61df43bf8b890106043c2fc8a39036a034c092c26f13f9043e00983b901a61df43bd83590b8216dc1ab834d04de008c0528bcd0056252c08f89b715920ec2069c0130efa1dec3bf8b8901060d5c1a9834d036e28e42fc8c49004600b45e681e9190e028e0ec8a7480eb1e043bf85e300b30edc42f40578bda4832009c0131809014e4e58364802701643be877b0efe0d642e085af06ae) (q (ReplayFast.packedGroup 6 0x187602787810efe17042de835706a606b41e9861c946309bc13985dc945b0e6c414920f06c1289e1ab835302ae06ba1b6c5c10b7a0db41e84a2198f6321c1cd8c76943f09ec4434a0f8de21b5242fc78110be283c2fe85f9160d283e3c0877f169a17ec5844a0d830605a2504c77d0ef61504399482f870a1b5441788b9913622e2467c89b119d26c612686b0924b26c467a485f8f021dfc42f45478a8e1cca398c77f124a1cc24d9ccb7136633f24f6c9ed18dd27ce6558ce3099a33324f8cc59084e31a24e5c34d068a01ec17449a79396269c65749ef8efa1dec2db85af16862d044b487110a9a0b8456d47978f2e07e40ff8c908f2f1e5c62949ed98b2133463049e3870a276690287ee9397108c2138ca6938f09bc12a49b784de094a4dac7dd11961f4c0a849b3899a336a4d8ccaf099a33424d3c41f198526860a887d18b8e4bc43e8499d933a4c34614499d8a521494611498f8efe1dec0418b7f0bf228b24c6c77f0ef61d5c3638b7e93171e043be808316f21c445774981870a18f44bdc947105925de38c870d16911bce3c0877b0de525a63be877b16822d0c3878b3c92cf32040b547eb8efa1dec3f5871515da1c3c575494b923a20b24a3c8b7112d251634187571251250e8f6882092831a0c3ab8722927f207c1b3493d872a05ec30f4939985632f4495c52b07cd1fae3be877b0fd62b9a494c72323d22332493c0ad018d24962fc8ad292431d5c48ec8b7112e18fa486cb55152618cc5a648358f021dec41a8a8e91c7105446fc1f50cb9235e42e87810efe1ee4388873115ee17f456847b98f021dfc3be87b891ab1e241c2485d8efe1dec041928310ba17ec58d48d3825a032a45fc77f0ef6020c5ba85f9144d22f63438cd8914f0a6412b48a38f761e043bd8adf0c662b8a44ac29504ad1fde3fb8723101e234a441c8830b8d221e163825690f72a0c3888aa290d71df43bd8a97152a218e388870f24e1217e50f8a210bee283a42ec77f0ef64a0c51b483b8eae18fa41acb430c662cfa404c8cb1129201e935816a8fe333e466c880119451fae5b5871116d91fa6922816a8f9f21fc2e347c189920e123dccb83146217f458a474f83a6489a38ac71d0e2e004a37ac71b0e2a004a35cc1c516961c445a4466b87ee48d2329c75719d90fbe35c8ce686731eec3bd8a070e222d2a0e2c77d0ef62b74571870f15c106263be896115ae1c3c56a408585a230ba027c5cd0f021df43bd83590b8216dc2d78357069a0d140e28c8f010a0174329821d009e1cd4399874f25a20fbc01483f107da028408f81ef04c219ac3298ce6809f0624027803319810cce3bd8013153e1c5c543404f86ae021402e8345038a194c10e8c8f06b217042db85af069a0ba402783ef0052028408f8333089e0fac1f885f104c2339c3dc81fd0fd602140e28c8f0ca616bc2e0805d009e0fbc199844f0be200a41ab8345043a0fac1f8834d05d20d6405085b7023e09843dc8c6719ce07f420a825704f61f0491f43338b6e0d341ac8029023e01741ab85c101420d14174821d0f021df437a83ed19ce07f419983390c6e249c4c48a7d107600ec5ee46f58b6e0d341ac811f00ba0d5c2e080a1068a4b3410e878104c2339c335c1fd0c6e19ac49388bf131119ae318892b00c2271a31bca430c6228fa1f7c1891981013e042805d038a0d5c1a6804f0cd6201a027c6f5069a07141a282e906b2021402e92cd06ae194c10e8c8f0efa16dc0278029023e18dc19c87cf06661ec454a8a9107de29f23e7c77d19ee1edc3e7433386721e041998631153118de0e981c50ca6021464781fd03f233dc3db8c69038217bc3f88cf5116e1a0c679404f869a07141a282e906ae021402e8653043a06246478cc3006e013c31b46f5838a16dc2d78357069a153c335c02903dd194e042805d038a323c2e6877d0ef60d642e085b706ae0d341a285eb0dea19ac329802900660fac1f880a1023e1ccc0f782e904c21ee463381f90fd21fae4c288bf12411fa604281c5191e17ac02e86f500521df42e6866b07d6194c01983f10ef61ccc1ab834d03de0d1417483590b8202842db811f04c21ee463381f9082a095c13d816b0f831f8c43687a700d201ac3e080f10e3a30ea3e0c8bf13151ee61ac805d259a1ee40fc8a41137a28ec0788c2e8f731df4639880918310626042805d038a323c3be877b06ae0d141ee87e90dea08743dc874f03121fac67381fd19e22a5c54a870f15210626042805d06ae0d642e087b9004a02843a78345038a0f7437a821d0fd2323c3be834d25a604143e081890fd620d46738cf1107607f453e483b83761c4454a48358f02297c51f863319cd1fae1ee808500ba071437a842319cd1f063dc80250f811ee6042805d038a0f7437a87e9191e17343be877b0f7201ec39a8733058e14643f583e7108a21b43fa81c303fa339a3f5c423083e31a42f88cae8f730d5c02e8345043a0f742db85af069a0ba42a787eb106a29f456e81fd0f7120d61ee85b70b5e153c1ac805d259a108c3dc89d100ca2a023f5c3dd0b6e16bc2a7835900ba4b343be877b0f6e07f421187b1152e2a5454883ef8e220fba042c0850fd21faa404c2d10fce1c3c52647e9838a323c2e085af07ba201c011802b00e2202422385f10fd120260e28c8f0bd61fa63e087e90f6b0f742db834d06b2) (ReplayFast.packedGroup 6 0x2802564c517016d2b1616381c0958702040224ac1873a0e0a55fc27312b12ad63aa866092ef25dc1c74ab3830a0532558c17b02992aa60538fa2953f132420a83929537029c7c34a99842a05d2547c17902ee07d40bd8a84951310541c74a85837e29d6927814c94df07d4331865a94d70a540bc4a5d858e225252cd22907c5293614a92ea9443029c7aa4a1d8de21f3c45a86d4940f09ec4db49f1814e3d324f7c27b25d526360538f3092ef10541f1495985ca09524aac3e3072a0fdc1ba48cb8772006a457c1c1058e22ba464ccf319a607044d088c1858e22c205dc0bb020d22c612c8254915f0954454c25902a1226e20f83848f93045c05c47b58cd226442d3423383721ed2087c139021d04f611987c8814704f405147fb8eea1fea445c95512b121e602792be90db013c9304867838a288206ac4fd01a90ec63bc83b084ff157413f43ad8eea0eb237dc1c52661184e3bf861282771ddc37d4111827604423aec7730eb91d7e3b9875e8df31ddc37c408f827e023a045c13f011519b63bc866c81a304f406840cf827a033a3a2c7750e8919a63bc8668901f21e443347cd90f21f323cfc80f0f3d1e8643687a08f3b21b43ce484f9152213a3fec8a90ff92196460886490b7230442d4889913622c2442c8cb11151e6e465879a90eb23244574873919222222e3c8850b8d169e43a85a690e321cc2d3486f90e2169a40cc86f0b4d0cee40c833a902f205c19d49698f02013c3bd8656825304e4094408d827e0232095c139025514863bd8520875f1df41d749258efe4aca2d2c1470b4910960a3842491bb04fc46e48d98ef24c2a452c04f1149235e027931e919b050c96948bf82824b4245ec2bb259d22de3dd8a06814b051c052409f828e027a050c1470141047e0a1811e8cf31e0433c46778f0219da3a9c77d0ea51c263bf87088edf1dec3b747078efe1c1a382c77f0e091c0e3bf87028e031dfc3804135828204d23b6c77b0ed91dae3bd876a8ed31dec3b447518efa1d423a6c77d0e991d2e3be874a912f071463d48818bd62b0a43fc73d0e71206e19d85a7257a206a422c0a705a52046408833a903b0cec40e881a906317a4222839288a306040b4444b899a149490c42218b8e2a6c44b421b83fe07f4822421188a216b422541cd84360d0411041c5839a071410884e511b1084655582108e872af402787810efe185c50e8b2c842327bc1088cac86b313244694211806a16dc2d7883106b200b40e2804f0efe07343c085cb0c2e05ec30a83950b8208442d784470ef6125c01884c9108a09ec0698c6f18e631a462e8c1917d227c43a1484586b2073c12b4359805a0d6241ac77d02b22b043878abe906300c42a74359839a013c2e785d50ba61874108834506ae087c1ac85b70b5e0d34018813501ae009c49780c3023e074412680b0838b2aac0e247eb87021f7690287d2838b32b435c88bf006a00b4108834506ae087c2d785c1089e16f427781c519ee26cc52c8834838b07143f547238d0622f20e2c5b70b5e15242e08211088e16f4277877d0ef625a441887dd083a0714170899d169625dc39185c68fbb33242668cba8e4721fc46587dd0e4600c40e2899d0f7610740b5898d19911c8e44088b7119a22144368845058e0b844ce87230eae478c66447eb8b6e16bc2a485bd09de084467b89250fd60b8446b487d8fa20532199c87d0b8d073665686b9039a0ccc4f78aab18e5291e28c9230866700d419948d18e4623444224333839a0ccc52385c1042216bc22389ef149929664d3841d17f529363bf877b0b8216f46318c6f18ba1d5c20e808316aa1bc42fb8c6b161a20041e84a478422073463489ef912a013c14a81cb02f127b690a83e692d316dc2d7870b0a9216f427789ed18ba10744b44333949a22fc1994939841605e245fc5bd0b5e13bc0278359052a05e4065820b259a0b8412b48318b6e16bc38585490ef625a43f5841d05c233244ce875716d90cce2de85af09de07341ab835318c631bc4f68757066622fc37881af246631aa199c70b0efe1df43bd85b70b5e2dcc5ba87110e1e2ba45b482e10a9907360e683330b96291c6784333806a0cca415c39b06db4c5c1c04339a62a0d8a199ccad0efe1dec02792e7039a058c415833304aa289c01885c1042216bc223870b039a16dc2a781c5092a269c64d836d067220c2199c031066520ae2e082110b5e111c38581cd0b6e0b842a78333092a125c1b684c91056269c4f78831805a301a415c163070a20ac41888cb10da20fc3f1893910be05ec51389f382d209ec1294333842216dc38585af0a9e267419989a711ae27be20e802d17f5235e1089258866716f42d784ef0b820844223870b0efa1dec4f78b4b124a27cc4bb87810efe1dec5a58b47168a17e43199242838b071438a8332839b073435cc04f0efe1dec973433990ba18c446b43338efa1dec35c41cd806201ec02785cf14ba33c431581cd0b6e01ec2d7854f0b820844223802d19ce29643ab833311461c5419c4a5d809e073c2e74a598b6e01ec2d7854f0b82111c61c8c111992269c0ff852b152129361088ce69487013c2e745478efa1dec2a34a3f873628ee24d836494730e6c1b04a33809e1dfc3bd86e70dca09ec26488068f4f4a4c0b5456590da1e9a108c04f0b821dec3c086250cae16bc32c82110ac9))) (q (ReplayFast.packedGroup 6 0x2e8259bc67f166d31de0c0816697431ccc39a8519058e49c251acc7707562e823dcc3950efe1df43dc85fb0bee28d299ec67d0b8d4cee90787eca66f16dc2d7848f0a910d8640f8360a66306040a68bbf02cd4cbe9368892a4cb4c2409a829524c92d260a88afd84f628ae12c825294172d241f147bd94161ef438a898e94171e043bf877d14561c543878af915fa17e45054a2b8efa262c99685f914561c44502532d8efe1df45be871115e11fc633f87f0a657013c1ab834502ee0862994c0250a9d1fc634186870fe110fe02787810ef60d5c1a28219042e10fc32b532787361bda991c6f10da14c862a191fca5fb4bf41b1531f809e1e043bd84390cad33e63c483808fef1fdc0e147f3919e1fca59bc04f0efe1dec3418b3719f1283e33e8a0ea63707fc0b35317893230ca657c857104a126c66d8caf06c9336e340849b09191c8e3918cfb0cfa1a0467e805719b54c4e0fd81668f77334c4fc81c30f760f9a53aca75038132de0a687d7196e1f52988caf517822bca43dc7810efa21ea986d30710dd4c2e40f8364a603337c36b4a8da45e1fd2486ca8d0f021dfc3bd890c95272a343bf85c10b5e11344208a92954718c4551526f8cfe1bc43ab8ce58da6337e45c8882996f489466983e7194b1c540e04a7d950629f2543c4ed07252a0e3c0877b15062a1a420c35706a60d341a288410f6e4a92541c631150532660278a6a98e74bb40a64c498f9e2214301407d818201f254ec1c5134e2a72620c41d17e749bc1f14be99932324c33f86f69427108c20e8bf28df707141ab8353069a0d1437d8a1317d64a9454ec79710d9284e3db886b10da31ca3dbc1fd03f62fa237dc8970df621ac65b46378f021dec31b473183f62a7222eccdf1922013c3c0817518d2117403d89cb14261edc3984bcd8a320b1c39b4bc7832205d23d5c08d0562140c3d5933511b52f06386870f24612a363dd87810efe1dec5508631154d2a2e65b8ca507363392522c9f90e1a33ca389c7130e32004a433c34d038a0d5c0f485bd0b820f443c0877b0de6219c5458a8d03b218de52f863714892a361ab8353069a0d146248c4107363112545c35706a60d341a28bcd178e0e6c5e04a5f8f761e043bd8a5f0c662992379c7810ef61bcc3dd8a8b0c622a3243ec1d910f90ce61cd8338a5eb4c541c04bb18f16070a19cc339070111765d88cdf030631a2200c5630ee21c3c28f808308ba100443b84ff09f60d92978c2b90e0d4bbe050809f048a007a182c11f060a02da96bc57505fe047a969c5690a9d0c2618481eea5a308f433b52cf839a087411c8176a59b0cac09a52c38a1a14141c552bf872a18628f9c25504a60b1c13d91f2a57b13341c252b9852a05ca959c4cd16654a4e20e83e2a50f0e541c852839bc649d60118e809857126461552599796316419492590ea54986264925d8932124a92cc5a90edd48e62a291fca453151424b52218b3a04d290fc303046e0d6a61dc5e9071d2f2e39d87350ada30ea426cbcb17920d6a215c42b109a116a906c6f10c05481e35587388d331bc434c51eb88e24b22134c26915a147a667985c713f21e244aa51e3804a38f282cc8b90fc1332e2f28cca99ef035c05b4ce383a60702670c41f07c533661ce8d3699a313341c14ccd88d60e3a665c19302e933164fc83e4998709c41294cbd814e3a1265dc7270d6d32be1ca84c907212d265a48846995717241c74ca78f16227a651c5e3071d32761f38c9b8a32125c2648b32990f0f2c9584c7b95120f9a630c4e3243a0e442348391092e0efc5d34b4588622d1262cc7390e6a0ca42904c538e761ccc180875298770c1c3a94c3985721c12619c4e3092530c621883bb071d30ae28c849492ab107c4aa47878f0e1f52614c3b9071e10541f183f706e5308e14a8a8e92ab25541c043998732132c1c14c1d83f22ca45814c1b81e201aa60cccf30b8e27e441283e5181b14646064c13896a4ac2608c2c70e75303624a8c0389320d9a5fdc6d703ea2ad2087c583021d2fbe2e983b706e92f8620a921c97bb12c424a4bdb8bae12cc1bc4977872a25da5ebcbbb07092f562648496978713242494bbb89922e025dac2c30e092ece3108bab8bbe173a5d4c6ad0bb92e9e298853b0b892e8e39c8753067a1dba5cec4ad09292e5682c81f91db52e2e25a8492970f12cc2494b8587ce2e0628c849695d333cc2e389f9104a2ba25bbc48106cd2dd61ca838e851317941444b738b8e2dc620f88d48513066c144817696db029c79a4b6b883a28025b4c0a71e6d2d9e235867696c71e241c14b578c421bf25a8c5d10b9d2d362b287f496931e2c0df4b4787720dda5a2c3b3071d2d0e2f183b7071d2d060bf814c967f2c9c5994b3d83fa06fa59cc46706e92c7e2f18b1e966710741c24b2d883a0dfa594c2c724412bb66798cd315da070a591c51907cd2c861ca84992561203620a8ab485a70b4c09487cd1019213e0fc816a8b4f213c2d34b1f876e0e4258ecb2707052c5e3108b158bbe2c262e985ce960f48441f14b0599e607e466981be960307e457dc17f24852bde1cd838295db287c3f44aeb84b20946163825095d30d9c24083e495cf07e40df4ae381220072570c0d7003d2b7e1d1838295b70eac6994ad98322056a56bc6f10d352b5620f921707c52b4e1ca838295a30b6412a4acd882a) (q (ReplayFast.packedGroup 6 0x18760e285cb0f02170421f802f10f111762e58a09009e17042d78357069a0d144b48033243a087409a82e904aa095c5508295017e2a94563845d0c3a00a405080190c1a006a22ec357068a172c4b4821d158e289c2de85c107a2172c4b4801f0052199c433845c958f172c4b485c10b7a17540ab83d1003e199c379845c954b0d3425a8495016600a44664aa1892602b40624a938cfa1a045524a618efe1df452f8a61037e334c679868b14c52a2e1fb8bf294e307d45d04a358cfe33cc91a8cd30e2a070a1bfc4c906fd16066588cc1041617d42e085bd19d616041e88a35038a32b4027877f0ef629c467686e704f60e0c419920524da1f3c33f8cf10f7e173c633862125d205aa538c1c5191e32b4027877f0efa1dec378867d16362c643e785cf074e4814678837f0c420fba51ac5bd0b8217d42c083d1196233ac66081c5191e082c027877f0efa1dec2d784c90dca33b4378867d16362c643e785cf074e221467886030c420fbc0bd844710bd16066588cc1041633ac2c084c917161ae49874581995a0714027877f0ef6173c2c0867d0cfe33b467886e70f7e188413d92e918ce0fbc4b34581963a32b218cc77f0efa4bda105c5c10b0216bc105804f0b9e188422381c5063216dc1ab8345195a339c4868a7124f20872105c20b19e11606105858119e119ae3df866a8f2f013c946464d8f2e301a2c0c395009e16041c884e30c9927d63be877b0316171c3c5922503862f341f3464d999e17de0538a4d185d160618c8aab18ce01ec1ab83450b020864673802b1525160602787810ef61884326865688c31e043bf8357068a08649748aa08633082c3be877b08c2146418c85810bee33c439b88d705ca01ec63792330de24cfa2fbc20b0bee013c9548cf0936307fc92145f786320e54027838f041617dc2c085f506ae0d4c0d785fd0f0233c418c83450c9a086497489f48c9b013c3c0877b06ae0d142228621042e19622c0c319072a013c1c785c10b5e3264326820b19e2160466045a39762227a2c0c77d08c214643bd8737058e326418c8395009e0e3c222858103ea26c420a85f71516324451a837507ee168a545c1c30fde202431e8ce693630c641ca804f071e17042d788810d8700b422645818b020e5418c804f071e082c3c0877b0b8216bc361801b1362024422686590c4233c24d8c3570b8201c405046c38b020e5418c804f071e17042d7801b00e61936226864d0b9d16061ca8319009e0e3c2c0817909fe173a2c0c3950632013c05f839089ff17042d7864d00f301e422643198d72082c1ca85f506322a2c67e83770de2131467d43198efa118428c877b0e6632b431083190bee020c35e86c30f9e171c902922514e217042db83f70822330444d83e3083a008c60343198b8216bc22385f7010611842c084ff04161e043be8771171e33246598cf5247a0e7c92d8b4f07ee15642d18877063223943ae48df8322007a335c04f19fa4aa464b446188c217dc04186bd009e1dfc3bd8ced0dce1b9427684c919820e542e085b7195a0e8c5388baf07ee104456a8c05012202fc00d446199820e5402784610b8e489463d456399d61bc46764461995a19ac538420b84161c2c02787810efa3304230856316f21c4c29287150316171c6678af90f16489446f8ced00ae071465685cf191e29c431683f704fd237e3be877f0f022e0c04186f10d8a33ac4d88ac68ac71df43bf8781041611845c180830e16158c67686f10d8633ac5b793370d5d158e2db85af0a920e54027877f0ef6015c65686e507364cdc1bb8c9e88c3330410580830e1616dc2d7870f074e323c0e287b919ce1d5c6768057199e15244c582e124a50e9e386870f0e221e043bd8bc1031633cc20a878b0f76070c46f8ce684170e542fa835706a6082c1d386830cfe1c346768ceb10ba48cc3df81ae874f33041ca85f704162e246478b8d08c2013c3b885c7244a32941fb856324e6339c471822f0cd222ac5388cad06ea327c1d388770a3e31ea538c395073629c2939c70b0c5e18b45214ca58b8e48940c5878b140209fc635c41515120fba5c4c1c5009e1ee4673839109922df43e788b50da213b467646d18eae1b425bec6870d062a96667805719d92a26027838e9003013c54447b9809e1d6631285ce8d2f490c635427f8f021dec1f183e5082a1c54939865c84171dfc2fb8cc1072a013c3bd8aa516fa082c6768057195a1b941cd84c9193e0dd401183f715aa3012105c3950bee33043dc8b7d00722a94105822f0efe1df43bd8b8908c217042db86830eb21d5c4418669111222ac13f8b35081a0ddc40084990d2e33aa13fc84b171a1dc413f869719d6200464f83a707f621da5bec77f0efa17042db841117a64d1459a4a7186ea327a105c77f0efa1dec5c485f514e2082c59a8aa516fa33b43ab8ce7194a2f4c9a2c37507fa327a5bec70b009e0d5c1a68057038a173c0f78ca50c592a96385877f0efa16dc2d78ccf0a9214945be420b8efa1dfc538877b171217042db85af06ae0d4c1fb8411194a339c3198631154a282c5a98c8f089a078c10581ae994b1dfc3be8357069a4d140f58c8f02a6238c33f86b119d5238e0c58cf30f1627e465288e2a68b0d5c1a981e3110206ba471c7810ef606fc47183e6a68721d41995341898a0dda99fcc6b00f633ea5d0c77d0ef6) (ReplayFast.packedGroup 6 0x18da039c6d50baa174403c817b06ae0d346258ceb00e6074c0f5814d038a48dc549833280e7170421f804f0b5e01cc0e286c3071d06ee9218c6680e701e436a8c6b19ce17442e9843f0efa17042d78357068a323c03981bb088e2c2c45b8a091546067410c41bb8026327c675843f0efa16f42db85af15260d84678875719da015c2638ccf0a92126c2928b5c80e710fc6738c8f00f205ec36a85d50b8216dc2e9840d0ba233ac64f86f308c220dc625868f007217d43bf877b069a0d1403992e9033a1a2c58d8a73141206ec5498aff06c219b601282e8880348dc0a7407399ce323c41b83f9171a01e40bd85cb174233c465b81d50cda22ac481884b00e61a440a787d7104a489420083e680e71dfc3bd8357068a2a9c5aa821d00ba01cc46e8948906f172c319863110c620da230c07902f610fc2e086d50ba6175462585d119d6013c3c0877f0b5e1a2c5898461033a4ab4504468b8d161a44400485f90c633c2347c7810efe1df44b0885f16621a3c597485f8b9618cc3188a35106f2e84678468f8d221a3c4d146f398961dfc3be865f17a605341fe87d714ae2954412868f06cd1b5621f8079009e1e042e085b706ae0d4c36a85d70bb210340d7892f106e323c6738c4b193e1bcc32f8bd3151e0ff48f08961147a18cc52946f399ba339c2e085af06ae0d140118a19089a087437948018fa2053a36accdd19ce33ac42f80790daa10fc2ed817b193e286c1cd8a19195a2f4c4008a3787fa280250dc04f0efe1dec62486f119da1b9426485c70f122cb446b8cac943317042d7839b195a4aac544499d8f021dfc3be8b31165e1a44557485f8b96217c675886b8cfe1a046788ccf24d2319a42fc85f19d51b56675807906ae0d4c0d786d510bf19f442ec7bf19d91b56625885f106e1b5432f4837887e17042d781c50d862a2236ac5dd007200942e3922500f20d5c1a981b7185e217454483ef07ce1b5441b485d887e013c2e085af082a111c1f3885d1851217e1999237156201e242ec77b0efa172c28c8733087e2f4c67884b5004a26721b5c43f0b8216dc1b5840c8dab1dec3be85cb148e1cca1b0c77b0efa172c39a82c70e6614643dd8cf282b34aec4384079887e339c2e585c10b5e0d5c1a28cc100f2071422383ef191e05645d08cf110d64cac10c82e7053e33b2173c83b0d0608820acc04f03ea05d4974407999ce172c3bf877d0ef601e446b8ced06c233c4399873505ce2a4c35e86850d821b546758ccf02b2123c12686b285cf0b9c679436199ce235c6768079087e33043bd85bd0b6e16bc385875700260d8442e885f0a92263c66e85d30ba2131c675868f16bd217e46b8ced087e330442e8945058e1a0c199920f0f021dfc249849904ae095413d86ad19d649bc25a8cdd193e187c1ca836490bb14642928497199d0d8667388d7087e330442e852506c121766768683110622e43ab84c90dae1e0e13d86d1910e25121b0c4e3199d01e603c8c4b19ce0d842e985d719ba33ac5498cf30da2217c17387828da31dfc3bd8a3710ba06141dc8bae86c301e46258ce7009e1dfc3bd83610ba2337446b8ced0da21b544418cf311720b9c67887570da628dc13d818102ee319a173c9f9087e33042e5804f0efa1dec2db85af0e661cd428c82c70f76323c173854b13ef2f841f346d5887e33042e5804f0efa1dec3428683199e33c493487330e6a2aac6338519058e323c0ba839303ea105493846d199da10fc66085cb009e1dfc3be877b09920e1c67887330e6a146416386d10d0a333c24792690d66319c12681768da333b41c38cf119e61eec2fecaab191d0e1e3418cdf0da10d8603c8c9f19ce013c3c0877f0ef616f42db85dd19d6187c1b08ced0dca015c1c384c7199e126c5b08b3b0c622d921b0c395152610fc660804f068a0ccc441920f11720d941b1849909360ff46678bd3092613241c386d5121a09ec0138023259d01e621f85db0bb2175464f8ceb0bfa01e424c849b1866333a03cc5db0bb2175421f85fd19d62a4c03c836106651e0e3ab8cf086c3176c3c18c9e80f3176c2ec8ce70baa337421f85fd06c228642e085af072a17ec544807913ed286650c8cea86c31764675843f0bb617542fe8cdd06c22866378885f91ae33b21b0c5db193e10fc66085c10b6e4a9c2ec8ceb0baa33741b083fd17a617f454985af066621cc2ff839507562a245d78ae3089917f666e8cc10b8216f42d7844707a20fbc42f43618f021dfc2a38b2f14321a2c34785fd06c1151e3c0877f0efa2cc450d85f9166910fe21f85cb16324c7c22ec1c5191d10fe2a385cb087e4c7c673443f995a151c2e587810ef6013c57c81b908ba172c21f87bf261e172c0dc843f0f7e2b1c2a3804f0f021dec6738ced0cae1a1420a92089633151c6734af98cb2339a563c45d199d2a8e00987810efa2a8c54a4aa584b21264359498b83a622a22a3c45d199e262c678854724a5262e22e8ccf006630bc4c58035191d29f6922923e8a8f172c2a3498b8372037c3bd85b70b5e0d341a2870b0d0e14a4168854d05d22bd44c586332405289e0bf80d29147070c33f91f890f3070c5a6806a8c3b228c53e445d8c3a013c90e81c5005e117230ec61d10f128266568c9f073a2eba43cc3f1092d219e25b84928c3b138c0e285cb14120d341a2861d052a095c333c03305d1))))) (q (q (q (ReplayFast.packedGroup 6 0x33cc2e3849913f2215c1f38a9f09190c4666e815719820d5c1a98b7d05de0b1c3de932d036e06d491987bf0ac50bbe67983a725021c82114d24b091a13241c9841524610716341818a82af005c2c08cdd05de08a41f7815702c6071400b804f0f021dfc2e085bd0b6e16bc1ab83450c2e18540d3802b02f60e541e9854f062207d410c8cad02ce1f8c3c4838309924b7c1b0849713650d861ae87f124850c6616881c286230fbc1778229038a170400b8781009e1dfc30a85bd0c2e069c1e9877b0622105432e862d16110c4618883ef19e10c46660815707de0bbc01580170f02013c3bf8615072a11742db85af0a9e0c4441681c513961df43bd831905a214ac988431987023082188ccc107de0bbc01589f910720f9a177c3ef02ae058c0e28cc1002e1e043bd85c10b5e0d5c1a28449042e19741b5831906c21bec6484229838a0d341ab81eb02ae058c00b85811982013c3c0877f0b8216dc1a9805d05de0dac30b8615088e06b400083cb081a008c0dd865f147a245c4b08a53045218cc232845b123e0232177c157002e16040fa82ef19ba005c21f42ef802e160466e83ef02ae07142db85af0056272c2a781c5069a0d5c0f5815702c6330400b804f0f021dfc3be87710b8216dc1a986170c2a111c0d688a50796103401181bb0cbe245c4ae8a5112c2292452a8a5714a604fc22c82350a060ac42bf855906220bbc40d43ef87de055c015807a888f005c02787810efe0d5c1a986170c2a00540d643ef82ae058c0e280170b8216bc22483ef06d60c641b08897153a2faa1b0c163002e0d8421fc86d19590c666608a13134e301a0abc1c51982013c3c0877b0b8216bc1ab8353069a0d1418c8415088e11240ab86212612196453892a482af33c423080170f02013c3bf843f0c2a185c2e085af063211240e28357069a319c55e815703d6008c01585c10b6e10443858cc10efa16bc1a6834505d2153c08f826110721f9a230c43f0b8216bc18c844918ce071455e80230cbd10fe18c80170b02318c2e085af088e1124027821514d50c6618c836a87df18844b4431998ce005c3c0804f0efe18541ca8617038a33043bd8abd0e860fbc32e89690c4207d410a816d087e225c5f5841f06322fa221fc1c5198210fc32f8cf1195a301420f815525b910fe0e2834d06ae07ac660843f0efa1dec532885f14c510fe660804f151e311420f8be487df33041f78ce71982005c3c0804f0efe18541ca8abd0e8610fc0e2834d06ae07ac2d78345195a0e044168cd313f20f9c230865f004a008c09a8c2f043a03bc3d8446194be06fa21fccc1038a005c44b8c91083a0c641c08be91926481438587cf0cfa19aa1b5c0170b0233721b0c1b90f6e1932119c6830b8d055e0118ab880e72bcc07189ae802f10fc6608073004e323c2e5877b009e1e0400b8657082a19640fa8ba119e21dec2e5804f0f02005c32b84150cb207d4647815525ba01ca0aac52b05a249c2039c5cb0ef6013c3c080170cae105432c81f500e62e843be873505ca1dec3be85cb0e661e0402780170cae10fc2db85af06ae0d4c1a6834500f6152c5559265254901e6295867f246901ce039807919e206ec2eb8ceb0376174c33f8c4b19ba0554647865f11c6005a0aac5cb0f021dec02780170cb207d44408c6700fb0604921407980fa01e466e85d119d501e6039843f0b8216dc208801702aa01e467841558bea0d341ab81f30efa0d4c2a38a57035e220432f4079887e17042db841112c21c3403c41158e1a2802039c5db037601cc03eccf10cfe01e63bd85cb009e1e0400b8acd0cad01ce2ec8cea802f18dc03e807306d601e408a85bd0c1a17042ed83db002e009c673819107a2055c2ec817b19e22df467581550377327c1fe8bd282ab25844ce8633037501f65558017822a01e42de80730c1a17042ed83db0322176421f85cb0b5e0d5c1a9834d068a01f422680170e1600ac03d933f18ba31a4952886b06c1005e03985bd0b8201e430681150bb601f421f801707b600540aa8c8f0b8216bc226802b0466330203ec11500f216f4039860d0b82176c1ed819106ae0d1410c801507a2055c027839308c201f412944618b7a170403980790c1a04542ed83d1009e118434b921d0ca51a5e2e587488ca701cc03c85bd0c1a170408a85db07b610fc0ab819107a217643298357068a08640bd872319ce30144208cc1084629dc34b46538b7a170403980790c1a04542ed88d707a1118600b843f006d005e08a80790b7a01cc30685c10bb60f6c00b83d102ae176421f804f0b6e16bc011844d016e4874263411580e601e4306804f06ae0d4c1a281af0d86045436a865e822b16f42e0807300f2183408a83d10bae10fc2d78447069a0d5c36181eb19ce33046758c8f07de298208ac34d06ae1b0c0f5843f19ce0454012865f0056118208ac43f19821b0c647807900e618342db843f0b5e1dec3be85cb0ca61ccc2a580570e6a0b1c28c817b072a1b0c1a98357036e0ee467385dd069a07ac3dd888d19e633743018ced0d7a0452329c8d7068a1b0c03c80730c1a0d4c1ab81b7077217740d7804f0ca61b56011821d14d5194e0898ce70ca633c2361c07306a601e41ab860d036e005c0d785af068a00b401881350d1f0a540614073887e01cc6604637887e3302230c5c10b5e0d5c1a2844d043a) (ReplayFast.packedGroup 6 0x4d2345c081001919e623a86788cd7064431b465f8a261c22329c5eb042a05e2326c57101210bb613b82ec8c6f0574181815e8c6713b406446318f5e0644315c5c902ed18762cd876c8c2f0e741b146138be205e2303c43f0c0517f62c78595092d17e62a084968bef06740ba45c59172223a0ddc5070375170621183e68b7b22e444c45b7880a0ed404845af863a160615a85588ac7108c1f387a300d5156611f82fd002d13fe0a3814509fd151e0a081450d1d13fe0c880188943050c0a292a088c30b8c2a6445d8bda2a1a223c143028a02ca21fc7891121101e2f8838e87f3179c3b086e487e7033413d80c887df47b490283830d8e05a21f4c6df18710e9e284870686d718842ef8b5086c31394249435b8586184a1abc59706521b8c3b5435386a600f4020891486a725fc01f88fc869b060c301932f02d10d16283851501910c46306860685df2d443a942ed823602c2166c599117d0b2628b870884ff03741e4801a84c3150424a42218ad615c424a419b83360a2c0bb40138026487a10cc01318c107560098ba68377004c250413d80260bb208ac01307d1024600985c4802f0d6c009c013002e189c048408793b20e02041c07313d5013e072899a802f004c00b804f010618ac2e740838026005c02780830c46173a041c04f010607d453592e8810708846738cf1191e2e3408a877b0ee20d5c1a28083058e0b34164825704f60a5410c8c67121a06ec0ea8711152e115c09e9246810708846788c8f03861fbc8f68083002e004c02785cf052a095c01980868107005c009804f0b9e339c3c0877f06ae0d1410c8c670c3a243404386b9005633b460287572636020c0bd85f90c2e3372110c013002e013c1f985ce8417088431f41d78f0e05420eac8b7154506ee43d8082822b33c40098017009e173c3158623022a1efc3c2877f0ef61b9c37a867f0efa2df46758c6719ce4ba465686b114660934541418992ca0d920abc4150701029620383308123005c52140858b160c6c965407b86361d7a03ac0910035015e3d687c28027015c67680130d0a333c00b867d241633aa009c01319e2055c03a8ccf010a319c91c807a810b005c0098cf100ea333c3cb8157009e0a548fa4075802633c42fb847b002633c4971801319e233042fe8ce718ce01ec0fd89f5084600ac602405791ae055a009c157198217042db808500ea10340528b7d002625843ab8ced00ae333c089c5252469004e0ab808500ea330438585b70b5e06ec9948cc102ae021403a81bb05de055c0428075193e005c3c0804f0efe18545be80a5072a185c0bd8113157a312c42e877f0efa1dec3ab85c70666004c5bf8825246e1a2c1b2814f154a33aa089ccc102ae021403a81bb193e0fe41fe80a5002e1e04027877f0c2a0f0430b85f50e161dec1ab8353035a05240898ced0eae020c00987fb14da078c45e831104a9044e0ab8057031102960528113031348cc0a48cc1199e14942db870b0b5e15240ab808500ea327c2e0840d0f0217d43be877b0b7a33ac263849b164a2d7c5ae8b5907fa0fe40dd87110ff62b9453381e30621044e6608ccf0a4a16dc38585af0a92055c0428075193e005c3c0804f0efe185c0bd877d0b7a312c08987d7029e062467584c709362d743488b5a8313005c658411399821dfc3c0804f002e021430a815700ea327c29283950efa209465783650f8a33aa052ccc1010a055c03a8b7d002e1e04027877f0c2a0f0402b8ce7014a323c6768c9f171a0e5430b817b0bea1df467985c70666238c66989f9104a48dc0e9827f06ca0fe424c8113157a312c0ea81d7029e09643598ceb0d2a1a4c12d801317061d6c944411386ae0d4c00b92010359029600b87b8810b005c0278085191e02943ac8ce6814b055c0c4805719da2df40428c8f19ba005c1058cc1009e1dfc3bd85c10b6e0d5c3ab80270822044c5e9896119d606ec378926f100609ec0528baf0f9e252444280810c0630140c1893918cd08a60c18166831306240428027191d06260c48ccf0d0e33042e085b70822055c00b804f246a08a40dd849906f106266608525199d021666080850e261c54295836119e6334c0e092dd19ba02142e085b70822055c00b880303120d5c05281b9069a07bc1a9865f02c205741bc81b506d602bc130436b83720d5c1a681ef002e197c0b08cc107be1c5428c804f0efe1df438783a7049a0dac0bc85cf09fe2d4a1d3c77d249a24d21b5c1b906ae0d340f780170cbe0584027824d0f7e05e42e78ced09fe1b1441a418983720d5c1a681ef0e2a146400b877f0efa0d4c4b081890e1e151c59a81b7036a05843df824d19da1b1455d4361810a1c4c66087810efa17042db840d06c206ec4b0870f166233cc5008cd313f218c413f8ce686c3021466082ef8a564b72042ccc10e16055c02785b70b5e02142a4805719da1a0c67989f913ed04563418cec810b33043be85c10b6e0454206808507ca25845228b2a810b1c2c0dc8cc1022a06ec188802506c2055c6608b7d010a0bba1b0c77b010a2bd208ac115250a0d82188c34d068a19b208accdd02ae0dac08a83b90621045600b820b1982055c027877d071e2c3c20a811486d7005c66e820b1982055c3bf877d0ef60d5c1a9898f12c22c441b483b9246a06d43578b3686c333040ab8017009e0fdc5be8ccf06f2)) (q (ReplayFast.packedGroup 6 0x8d423280a300e61d443a9812301a20bcc17a810b155a292c3e386a90002000c5028153117a06dc0f585e52551048e0a28963028e24cc0a089d102860c6c0918317062a157c3d58a81156e04ec00080030f7a2812068c23510d5028e11a850305620be4051812710d5028e2b384650145021606a80f1028a258c0a18995028e24cc0a089d1009e16fc1a88137069616e40ac80d1055a0a941548a05156e2ab4307833715de157c232858b04621d4c382835b00e61aec56785670a020212118c14512c6050c4ca814113a204dc34486a50d422b94039856109fa1a5a06ac0f10282274402781430696170c2dc83550ef21dcc3ba8b9115de157c03987250cee4b2432182ee81a303c422d8159046205144b18143132a051c499814113a2013c09b834b0b720cec9609333260e0344502800301aa2b9428e875300e6159c1d640d181e2116c0ac8231009e034222dc14113a2050c18d83150abe0cdc55b4159828603c44ca814113a20d2c2dc82f305f22ab422d807281a305144b18143132a051c499814113a216fc09b833b25824ccc9838159159e0d6c28e8ae509fa03420acd3330a02056228ec6890d3e01cc2b387448463051c4998231046a28143078aee88b71a843a943378b7e16c41a883430db61c1c48b8c38866b18a439c42cb8b860d54323867682b3001446d40f181ce03c209dc5b106861c943c8891681e305040a180ed12e5020e40893390501013e2d881410686051438580830ed6013c36d86d9018d03ae438886509a1013e04185b906961c2c3a88141028604ec02780f101d61c5c4ba404f8e1616c41a1876b0d761db40a381430b0e0b2c027833701ca23ec2328459132e19144c9404f866a140c15885b906961c2c3a8804f0eea148c28e8147026e050c2e1835502b221dc2fa88c525921be43a0881b08b6039447d8235132d116e0a38141121208d44e942cb8e160cd42d883430eda18bc3b586bb08b60b2a2c3c141028627540728998809f05040a1804e88b7051c0a1833701ca0c5c47d898508ca191c4cb4337828e0504484846508b2274c32289cc866b05040a18145129e03944ab42cb866a0cdc291851d028204dc0a185c306aa140c0ac88770bea22ac964866913a603944cb413b8e1616c41a180830eda18bc2dc834b0ea2051c2e18355028a04ec9648655059624cc4b18af115de0ac4281823508ca116c167d2fb01a10b2e0a38141026e0b2c167895b01c627a44f5890f0b0e279a32ac147026e050c0a28995135e26b4480895113560b2c16785878eea0ac411a8465103a116e456866882771c2c2d8834301061dac35d876d0b720d2c3a88141028617d44b282cb059e1cfc09d89ad01c627a209dc95b0d76051c09b81430eee0ac4281813b1176230c4639339132220744b4815908b6038c2c48587120226944d48281044e1954371898288b718bc0a38141121e116c11389e70c8e27124b4c62f028e05044b480e3121e116c22c89e70c8a27824b4c62f028e050c480845b08b226ac32289a48e7f0b442dc834b0e161d440a0814312d226bc39f8ce9191618943c8496981c6159c4f5495b8282050c0a2895b01c625420acc7770562140c0ac813a92cb18bc0a38141026e050c0a289d112662bcc4ca896315e21dd42b382b10a0604ec46188c51322116c577864515ba162422c887692c3140440d460f8b860d5430792c8810705040a180830abd1c3e3d68816810716e41a5870b0ea2020c387814113a2050c0708994810705040a1871d0e22020a387c14102861c3c027c04f13ad25763cb809085af0b5c12a494983b205323a1c90d0e8524e61cd8b1c926b07f431e492f8ade047a48bc76b06d61dba25fc2bf0d4a1c2225cc4b9097e024248ad2e1037630ea486c39108d20e4a47ec8850fa5238e1dc839091bf0b844e348dd84e21ada46bc2550566095a3c7c5ab0b5a0e4c3c7838c917f189c6294581863a05842c09302916f107459992151255229625392b085270b7c14982569133178458446198bc60edc2e98618912f1d84972488f84e24c0a446c4c9018922066548543183d21ee5df814c902705040a2881290db1bfc358486b81a24cd440a485f8ba21bfc30d485da66a0342425c72d0ed9210616c873490730adc0bb483785760acc0bb483587561bc41b2865d0c051fee13789da8fe30f041c745a58032007c23b85a483e3094c17d825683db07b41a481f08fcf0d3c1a382b303de056a3e2c01f0032141c23b80908f87109c91d445b846a119422d47bf8a0e13ba3dec2b5047205b40da47bb8cfa4c023dbc7b704ae1ee619081350f63137c3d847b7864e030409a87b18b26125a3d1c5cd02f205dc1298257063e08e415d826d002d1e5e2868505072111362d485b508991e160f281e7002d1e0619485970dc61dba1d7c307075d1976412889086af0e4c32d865d0c420d5a3bfc67b199a4b223bec5eb15311dee28487008ee306442ea85e51996057c3d7875b82ee0c9415980128c571d6415e82b70c56057a3acc019084a237a3a4c74d0ea616a42b6876f0e751d0e1ed83908e470cbc2cf81348e2b15b43a8471386521db237dc1750b92057237ac5d50bc24aa2379c5910e5e1daa36ac657047b198411e92c8837716340dd46c387fa0d8a35cc59925991a5e98687448d2b0ff458383668d230eac1b1468f8b32) (q (ReplayFast.packedGroup 6 0x409242dc85b094526064c0919e933b460c2e8918e93371e843eb4999a026174480649979c0a176c71d4995a356176480d498f8bae38ea4c2d11d0bae46aa3e0c4150f81260e7d085d11f5926062e891aa92ff1d8439d49758302252243dc87b18ed253e4a78332862b091418a49738032109400f49698bb238124b2c2432591258e48085db224d256e75185db1db9255e94e838092a306d40ad494fa41e103a30bc39d0c2d24ce0fe8427130121fe37786028d3b21fc34e491fa26617448934917834609d40ad490f84b2053a484c5cb0b921b5230bd2f50c2d24067f885d3204923ee1ce838082af48140ab42b18c7a0ac463b48e7830206146b0423d8b9617243b0823d097d1d263a48c58915b3b8c3408eda8b033aa43408ea08117022c456858091b7163c9694741872a1054203458181161d042c0410b8216180243bc18102fe347a3a0c741262e21da463c117016521de12c8ea51d7221dc690817f1001231614c80c89187172c2e492a28b03022c45685808093142c28380b30092006a45ec2bf0e1106261d58188903f207c18b4189830a062245dc79d0fad22b61ae85dd0512172413582950a8e095c0bc8177063e065c00b489782f6053a2c0c7410b023bbc0148896915706041cd814f114b1f741c148978932125428c84930992171c3c4922507060d7c1f28efc8b033bbc0458ea504b23ae42c08d2110ef0ccc91b920f029e0d94435c17b10cb0e54570481d85324baa40dc73d0a452036234861e8fe30cb437347e7886e13743c747c7863a1f1a3dec5c90f791f1e18f86128f7b134c3cb84928f7724e478b47b58a5648d23d5c7610e651dde0cc81768eeb10747674773883a3bf208ec4b1023a02e23afc145028602c23acc2fd00b519be337846f0c3d17f62b6874a889317f422443e9872a0fa2045c9fd01151bce30586ea874b0a5c1294325814e39fa045c08b0eb200a4192931709320e9437985c70f12124c26480b716660e0c1ce80d71a350e9624c8eff1de2124c2e3849509921e24912851907060d7c1f2432589321d7c1d2849b1d6e062c93680271d9207ec192477183f631da3afcf2509363c2a3acc7410eb2022c3a080291e3a3bbc2e387891dfa107459984c9148e125a38bc2d123cd1c4e38986ea8e1f0e741b243bf83f63b221ccc3bf09b60e42045cea50ebe0e643b886f3262e126404583a58e2e3c32045c49909362ff460080b7019a035c68e85c7031605fc3ce925724da490c007800b029e05340b4822506260e94045825b04ba1c3a379c4991de6126c3798eea8ee3126475e8eb3093630cc75b475f87323bbc3a0875989c617242e38825250e0d923a0c0250e823c223a2c0a71d051d060538e8c8e7f029c74946f989ae12ac24943999d4a08c41cc86f90e7e00a424c87410992124c05b80cd01ae34741ce817f001e1e6c3e747419e1212642e38789244a0e0c1ce835f092a14641f28cf71a351cfe24c849b0e2f029c3e48e908df3126475e849b1d6e1bce24980b70db702fc12945a786ca4c5466843999e3e3ae4317839900523c842e38825244a0d9477e8f090b4e13241be8b848b4f062c93685c70f120c9412981f504f6172c2e48385101a1eea2bfc39d26310e6601483991e4110a617182548733133444185c7127e21543c4848d073233441c28557072e0f7c2bf842917f22fd42d346d98676125a36bc50f09251a962b480908d43062c93689f28d3f062c13d926d02d11a6637783f88d2f029c748466987820e4232ac2e104a9191e27683908c8b250c1b2464388fe0d92315c0a71d15183e1cd930a8b6f06041cd81888b0f10e422e4581873a05fc0c44567814e3a1a2b0c1fb23e50bbe0c88758827f0bbc0e840f1827e03c210cc5e30431157e0c8862a86af17a41ab45538bb216022a8c3b30b6d148e33e86988a3b19f456b410b846a042a280c2b50fcd13fe310929480e7178403941b38bae4d020d8c1b3069e06c225fc621112d0f1e1e388a4833717840cd446d8bd230c20d3c323034d116e28784be88b317c41c943ef8bc61fc21f4c5f107210eb627f877085930b14164435b8a120fa219dc3230de50cde1f78602864b29e4129431787560d9218ac46d01410be62f885ce85eb109c0ff880682171194045891f0215035634180d485df00b416542cd8aa616a42a842cb81ae4c7416680c28563251c3ef42ad8bde0a7c0bc42318532094a113ceed1e2a107477d41eb84720c940b68216834f1cbc0acc5910ed9054e0ec89a082770e041ca8374826f139424b412789c2125a091cca70c7d042e11a866881e308d423287b481ab1d5c36b40d189661252001c1410286041c0018c2c81470d2c1aa84a103d502160d3815c80e7174437f8614809f108c0fe8a0a8007013c0798002809f000c0a08143009e03a44b6404f81de000e0a0814301e227440018aef009e0c6c18b855f05962a02027c14301e226540a089d10b860d540018aef0cee4b24051807305f2159c317814512c602145788503056203540a38933009e04dc068855f0b161d7c47288e710ee207422c822715ba192454040d18b860d5433b8147126605044e88137059619145408add044e162422c881a80f7162c03d40a3869616e43a8836b0ea5000e0a280f112c602145788503056203540a18995028e24cc0a089d106a204dc1a585b906aa) (ReplayFast.packedGroup 6 0x14645f58bc9176e1a142469255109d2fae28c8beb0d0a492c2464beb97fe2e440ec8be98942311a429c3550686085c62f8c6d17ce2ef4342848d10a627e45f2c3e507ce105401e4be1997231f46638c5b17ee1a1442787e310ae123424c844697a720fc42391ed179b1e2c60e4bc198ae2e3e5c78b02949f05040a1814516fd267e8fc85a0926f051c0a2801a86a7051c0a18353133e24dc01d8a4e975f050c0a284b50165270625a83609313050c0a289c092d71794584491980d24a440b3491382fe059a483c3b7256123fe0a381450032006c47cc17b072a034a47ac5e70dce190430a4041828205145d7403d828e050447f803d11ea01044838065122523d60a38141028623e403288f4807b05040a1803f00c200f44b548ff91fe00f44c448ff828e050c48c804111fd29c63418a70977f07f41734bb1884607f441d4baf8532030a5d3c3a317431bc41a64b9195ce2e3e8f7884e931305040a1898900be25c25c6c67d0e612a3654681be971307e49984b85814e317a5c1c0a7188d2dfe06289c1891e02ca491c42707091a9e0a381410d4d242e0fc81668d4f2704353892300ca242a353c14702821a9a5becb4116f3493c5734b6f83f610745054b659fb613060538f32897712ec260809096c308fc0da4b5f86460ba25aec26304a52d6e2da83d896b3174c30d4ac98a1e2b2259ac5d516692d5626285d70d692d4e12b8341063e0f5c95c80d7258d2d3e59781790656005a59dc39b26312cde1fe9212818f14440634b3593b615640b0474d8b22125a383c5ef052e2cba36bc74d0ea614c42b98494874f1c1c1d386d69663109c31f4b2f82ee08e40bc44af8e9a1c54257875096570c0417445218ede14842cb8496964b142c2888492917b142445e4b1b8a0e477a540ceb51d76107475940858baa02124c8c0250052153a193c32701911ff62a98f83150245122a9c55322ba14ac7c245538a4e14947c844fb8476087223cc1350b52047a07ac0f5026909c607c92d6849311e4124410784e2154a060c24d092e125405780c1020d12be2578494854f06041cd833907020db44148833240a157491b887324da053c301816905e20a9c27d869304be20143c984a30763120c3e7422f845e1ff44c881dd03f60ec2143c28704ca094a58cc79d104a003c1b280cd1627126405b45a581ae1692588c29f02ed2c3e05880b70aea047a585c5e30b9d16be129825502be16bc0b04b078ad216440484aff82fe49f204ec09d03520f34010420f8c521cea101c20f04052be657c8aff0a4e14a488c4affa24a14ac8864af99f023dd42928f7292bb25747a38f3b0a4a3ce24aed2b50a5614a4805444f92ba113a57ac4df092d2bce147817294a7294c8428f510a5641ca529ca530a5214947a74a5394a63d72324c46b0c924b42578c263050e094a577c2990dd9249e1b084e50532249c1184add85062b741294ae5907e2b8e404883a95bb0a1415e80c28df7063437d457b8af6047a124c24901411bee0f082010df5154e2a9825481774bac17280ba95af0fe427f928f0572174c38447ab8c421eaa0ddc1bb06ed2b3e56486b4959b0ff41f241bb86f206ec24a4ac78b1e0242326c37706ea14143264abd8776333430a4abba15a07fc8214ab983f207f48414ab7a3da2832558c1fb0fd12abe2ec85d521c52ab62f185ed21c9289e1ce8a26811700e40454a478ba2291a024c505009103c63bc80f08abf0d3c2af4aab8cfa4c8a436c5d110d90e662f183988cd3178c33446478bda191a553c033006a3d22552c1fb1e492a8e12c80b6841b08342f581748407080c00b4a9f848e1dfa54ec943062d2a661d581850d152a4e0c08c72951f10e497041938baa064a536c5e5033a05da523c5e107de0f04523443b88760e4a31ec63d240a47b41c08a6d02cd225e12c8896951317ac8ca467787360604069447188e219da543c61b0cef091c33b4a838c464a520c9c5e503252a06294915094f322443014a778a4e0f9a539c5970ed129c63ab87f694db05ec95f4a6b83f23c2a197c32f0edd299e00f801b14cb09140d7463d8cc618f2531d26d247d29861fe8e1694bf05ec0b44a579ece07ec7d54a5583fa070a43fc25910fe1ad2529c52720fd294697886b493e727cc343868521f5292e7de868513ed29263f181688e7b165c3b647218e7a1c8230ec61d0dc9291e37f80730c36091c5b34a45910622e406a4a438dfe1ad2407c80f100928d637f86e4946714ac1f24a1ba3021a0c8bf475b888a0fba0c9cccb0326057c3ad815c86af0c8c3b74215888a08541ab865294331adc3578a13857e0e9a504c3950719281631385ce93ef3e743418f9e93eb4084341902293e7436c34190dc93db07ec8f38ca70c7927ae276883093d3172427686ea93cf07fc03549e19e26174478f499b933605424ebd15f0ba2459a221c443086602424eac7d712ef2094912897706c5274e211923093a3022c6eb49cb8d521cd243dc18103f621ea30ec6eb0652187226cc4d90721271615c87089367107c4f6889a92c744442ed900e920324042ea8962923f247c2eb85d3237d26be4d985d5135d26ce4d98f3c933326642ea85d9230d26ce2e88f42935f17647d249ada422103a4d5cdef134b008c74649a3934a268a4d4d0870ba2424a4d3d0df0ba243aa4d2c5d50bb246fa4d1d0310ba2)))) (q (q (ReplayFast.packedGroup 6 0x24c628480c8922b123c35b44ef8b3213ba487c599018510c62188090864f0c9c09a4905a03623fe0538f3e91ef076470b48719bde07647b3485b90b621c2479d0c907fa42aa477c4b5037523a62a292eb0182256246dc29f09ca032c08084968f1f163c3c744598be21164486858f0121012e06b85a50096006208ac58f0ad2129c2218091022a2ce2446c12d0189220649384e5114e040c24b48538bc648748fe84e304320e642c78787121a14cc04848518c5218943b6484d88462b941f347f78d061d5c16881fb0fed204e06b80c48f8b0b443fb4199832a066400b47bd8c4225fa3d1c46707860dd23c3c49311b6125a3c2ca4b0d0e27da353c50509dd1a9629292308c9b07e443c45c39ec2029c85b45bf8d022dca2dcc0d70b72095412b80c101f604045bf45b98056035c07c81050596030405841bb8376124a2d8d26b02cd16be2348475097d15660c1883486ff0dfc2494003800616ba083c003020d06ee00181ba8407000c10145518006193225dc0030975152e0018b068a93000c59a444f8006113a2a3c003169d064e00181928887000c22144b9800612e2250c0031229118600187848893000c3e2444780061e8a1c4c0030ab10d5600185508027000c0094219800608620eac00303a904f6001813c822b000c08a435180064b52048c0030121005e001801686972f2c12a4343800617241c9858f121a124c3de86a486230ecc2018cab06e907ce2668ad483d3000c1dc84e3071a0e442e481e906ee47f41108467094e2b1a0f4c5c907120dd20e4c41d1255051e25b82730d6d051692b890e828707643c389488283076445440e3883e33e202fd25115cd010e28c8cc480830b1c4a2403b858e075a004c0e10085001e1718256800701041ca893700062eb2002c1ff05cd000e2a3803b0062000c60b8009000a001a004c547007600c40018c17000201041a883550942017a002c0410a8e204c5d78c57073a3152001c987000201040f48813000e00140a081450186204c2a3803b006216c41a885b906aa06b40da85e30baa4aa42a68003049a0722003c041007600c42d881470282050c2dc8145000e002447488eb01ca038c479846111dd07a6020803b006216c40a38141028616e40a281e90622001c00488e911d6039407188f311de0b8c2a681f30942310a0f9c041073a07ca188c3550a8e0d440008311094206b2188c005008107a6020817f06aa151c1a880010292017e0d680058282050c0a2805f000a2534070895280bf051c0a081430695010601d802706aa151c1a88041000212840d6805f028e05040a181e906220d0c5e28c57188602040bf834b91ee0384482434386220d441a583550686204c22380a71099111e0f48041010205040a280c304f6204c18884a10a8e111c5c283d382fe0f4a223c81317050f4e96c8168862301040f484a10a8e00ec0188141028a305c5dc8c15010205fc061800d04f61e7452441e9807600c40f4893117bd07a6498805f17e2204c2a4404180be16fc2d88141028a07a45d28041018a13bc5d781450282030c22385b1007600c42dc8003062200d42a74311807618a418841e9828a05040618813007600c42d885b9006a152c223800280bf05140a081e900bd07ce2508baf187d017e02f854718c9017e0a08145111a07cc000888106f616fc2e1838301a620cc0bf926d02d61124353805f07a62ebc5f4405f828e050449d805f13b91a9e498885317fd11260f9893100820dec2df85b109de214c2df837b0b6201042778383106649b40b581f503e624c4000803b0b862ebc1e986a7006a11221a9c625162907ce020837b03e616fc2d88141028a21420f9c141028a22341c18829241e00ec01381f2862316fc0a385c3028a24dc00c831107a107ce1bd85bf0696170c2dc835511fe2e4c2508baf03e60f4c209835291ff151c5d789cf131223fc5de49cf91fe31524c4c36300760ff401a8cbe930f00ec0188c2c926300b401d488180820dec2df85b10282051423d885189de03123f2c17f029d1ea63f2816a8ebf108c53b403b8076000c0a08145088e030a2a4c0a717fd028e0ec92268077028c0178547014600ec23d88130a82150c1a1834b05d2095c13d875f0f521524428885311fe2e62429c4a1175e2f8c5138bec90a300ec3d485490a8e028c23d88130a82150c1a1834b05d2095c13d875f10a2150c1a1834b0a820ba412b827b10a62e7c2508baf187a289c63a485383f2213c3ef8cd319de0c6461648518f52152401d8547014611ec40985410a860d0c1a582e904ae09ec47f875e8f53152401d8547014615042a1834306960ba41aa821717ce314460b8c7105a226240a3814114fe273c02f89308ebf31e44408bf1196a0b445e04549828a05044464447849a1d7a0f4c27b018500f60ec81d68077028c0148355069600ec25081e880770d541a18547042e028c01983ed07e200ec5ff80a717bd00ee01d8bc9014e2ee201dc1470282050c01e87a9088e28f401d8986888f017c03189de8147151c28c85bf0b6205042dc8355068605140518a4f0a96152497589590056009413d8299018a085c27784c917c2111c24c885310a232546078bd9176e20fc8f6884e976f14645f24851893214642df81470b7205145db8c830d0a123442891ed094209cc0b48c3d098e05fc4658b9e976f) (q (ReplayFast.packedGroup 6 0xc1c5214cfd8dd6165c3734cfb83161e2c59e4cf9852a032267ac253015a030a678c02f003600a4977444f8bc6113a04fc477013d33be75281d91bad33b60ec8ecc8ee71dcc78e40a18142006a675c5950b2e195a235c46b0cc104ae2c5812a99d33b840fd8ec299cf3acc0fd8ec48143024428580a1013e09142244cdf89362cea66ec17f1933076464c4cd98fba0532667cefd1dbe0ff46eb4ccd9ec213347b14ccb83aa125a478d24508a123b62c98321020604d21abc59706ad164639c85910e69004e18f801291d715ac2c680909117222c47888eb00ca23b2664cc951b0606046ae4cc7884e2efa65fc42724110e2e2f684e107152d8e5b182328dd30a6445384e5034e116e129849709261ba437685e108b5192e3b08b5e853b0a6445385ed0c96173a145c29d0516005a60dcc1b203632fc818867d206633161b084e5053208c4660c0ad019132fe60d901b1973219c1398253017e32de13984b7016d306e3428681206630cc8184bf58c4e15041fa47258846306c2e044378e4a2c22216c437085a02442878bf495c729540fe8ae30fdd32d600b84611967067c0ad4cb184f202e2657c3a319f208ca656c82724ae20848f68cab82d232a657e814e994b07e48ff8ae6993f17c40ba4c99a62647bc92449078bc60edc2e986150a1e241a4bdc97b1075113e1db844e992f1c6431f48618e3a18fa1d8c38106da48141d8427f81ae006a06ec3c904fe03740508195003d0b3e15484a3059e218264acd471fde060c7e04c93864e0312648c17f030235c249dcc911276359a648c17f030236c2647cfdb1fc6126c7ea4c8b8e521c523aec31b0eb9321614a8c6e9907485c1f04c7d8c4e0fd263dc83f240a2cca219c43307660e3263cc403012131d60c08bb68dd3095c37586e90bce069a638c6ff0b961734039861b048e06b221dc6870665045622e84ed0bda0d841a191fd022a10ea637c253106e095a188c42d062131b624d931898d702fc05849df8dd61b9c191873c906f2cbc0bc883713bd318617d85f10f8e2cbc6304c698ba623ba633c26b15a1045e08b80b098cb19fc6bb4c63895a024228ec67d268614721c4c5db04de0e241294c61906e005a62fc5d711dd2456394891498bb0a5c9754ba58a421cca35ac5c90d691a762e5895905ca096434e47e78b921bac35182528f4719f46bb455187362e9457b444f8ba60e441c787a30ba6154221dc7970e86243490e885323fa2a3c21d87e70a5e113a62dc5d709660dda62bc4c9263931560968c5181ae030a625c26f0005311e2838492988b13245c549dda63a035c1d289dd121e1efc1bb4c43829e09641184431888210c25f0c8e317c20e3a61fc571012130f620f86a4986709cc1184c318aea131a617c27304a530b61398c2984aa094c1638c2184f62e3a60fc26f0461305e2c6854e95932b243804c15873633420d0c01708c206840ae4c0f980e46e434191b6980f1a1c34291dc980b30148a086872241301633f8681224925ee4bd838496bb0a0c5ae484b8b264b32383c12124ed0e9614383a50bde0a5c383825713be05e240cc5ed09c2163e24b8493072624342c785690f2e0242325c5ed07261bb42cd83230c96212a267c819190a133a600cd2f1ec20e8c7b245138a261c122a8c5950aa12ffe2e98669190e200c1f785050ae216543d1809087130c740b0815f056a0e2251ac5e114692ff6102817297f30cf41a482168cb3179c32c4bf7883e0e025f0c59517c12fd624a84930a5e1354048460585721b7430249258bae1adc12a80b9060203e42bd46058c0a2492043cb3d084e021a5f9c239035a0cfc10b4bf18cfa1bc46244bed83b206fa5f5c42307fa0f8a5f4c24d18b12f9e14882db049d2f962f88176897f1d8431084bf0daa19cc8f547eb87461fac5594be38102002a52cc3fd14b12f861ba837708ce12ea078c39b0fc61e243e180f097bf13942fc4a5f84f6297a5ecc39d1a712f5e06b8497102601b42c9832695b72b6c1cd8cd895b72b6c7c34bc981ae2f1600f801908ee0f425e0c541250904060808496977b2eb42e341018202204a5dcc3fd1c512ede976814e975f14649094bad8f1220941c18ba5899249741b24339883e0ce25cfc1d926092e6620e86f68a070e6c5cc40f18fc61f6c3c4879d104a21cc1c08383001a003c1b183650c0618042c285030aba03c25ccc3ab1b152e4e0fe9202970b171c3c48bd724610d0e27183428d374d0c34d4b8389ca138c8a74b7f860a02ca031c16700c600321a1c343092d277606b85c913ba27f24e5c5cb049a272a5a7c8810f6e249a59cc2950c251eb63d6808e8cb31d84310865888af0c74129442b88ae10aa59ac2df0e760ca412b421d867a0d2410e4b0790060ee46554371876e2d0c58f83990b2a10b425c8091080a0dc2196c32d0ed52b961a0876a958f0c741c44ab98fa6481444d4107820e330a33cc2470c2219e253fc8711e7d29de2b88a4f88de02423acc2ff0eb10b1628b82c50e09292e80090bb147b07647254a279d6e2ae482449f783fe07ec76a49df85f60c7c00b44478bca0a542e884470b9d044e34381128d4b1a1c35249dd906e0a5413585470185273e20e81fb24e126263428b2719a1261e0b591ef037d246621381ff123125fe2f4921c92a711a4048494d8cfa480a49dd089030a3f3249bc12d0185) (ReplayFast.packedGroup 6 0x483c1b285b90932125449780b2845f035c2e585c9005a00ac038806d1c562f5c32d80c3099239bc13d81fb0f5103f603b835d0bea177407e899d1a1d03f603b8e7103060eac07e87e30fb61e244128873062e28ec30184991cbe1bc424985511ce6138472540fd80ee0d742fa85dd140e283205ac633059227a203bc68912d2019c5e78bd100ee343c05a92011c2e08bc07e8344845f0eac0c2924303161f3c2e3879f24ae49b44428825001a003c5a08a0d0c021a44116845f05520bc41178313102d0d1626186892402385c0338e4b068a24e2261c68900ce480470b80771a1e0eac2618e4b068a183c2e3847f175a397a28ac2a70fd5130e26480770ba20d742e4874307221e5c28a80771a1e2a8c05a407780ee03fe1398cf680ef130c2a58e4b0ba20d742ec8ba904a6095418e85c90f2e4804532809101ae13a4062839301fe01da532c3bd13f72b8413f88a5850a29922a5c68900ce0e6c4fd8e5f114a1324249849906ca2084902854a914b1a24033839b114a484624c9318914b27ec72f88a504b21ace24a85d104aa29dc35948a5914a25a40a7817b13f6397c249837b0ba20d7426b8bc8914b1a24033839b114927ee3448067073625a49008e17030227ec59d8383093220a491b80d71546053a4fdd2011c2e11fc344806712d2263e0c08641873618566568364868b25a43448067068a12a472f454b8d12019c57b84c910cd12a60c08cab195a12064198550868b1a240338969030206261cd8cab195a20cc1b2847d15ed03f61bd80fd0476397a07ec5d106ba1a141a28e72816b25a4344806707560624344896900ce3adc3e984990952397c3cd8185000217642e8800f019a029c2408def240209cc0d88255016a03f44fd44a992d23adc3e9879b030a003c0668cb6884b263c738423b8686392a037c01f003201bc11d842482b3124c24b85e10ba21e4451a81590dfe12a4320854b079a1852905c2570e721cdc3108780a24f0cf41a482d9224e1cdc31085208daf1b5c1838ad0924b09cc4924195832a2ff2904c4c914890b5e13582d6a3ef109c4f18a549b6f1a0c8f949e1883e112a087c557021d275e5c380d11353132428c89b2934f1be45e4499d81ae09c613780b704aa09c4058434589da0d1414c87e70bb9030612b80c104a9260e13d82c723ed260673485d51c09019e48f920900ce009c4d34067a42248544f081f91352275c4c0816b04f6019c4ce841f123e482412b82c710f249c4077802513052606033899d242a27844d489d7083e1f8c8f68789244a1f3c1c283e70912132428c8497130126a690b891f004a482248fc91f13ae36dc90089a9242a27840fc89a2923f48544f08067133a247c1fe841f07c6019c4ce921513c2107c48f883f107a4814907838506ce132424c920a9417048462849a380ce267448f83fd242a27844d185c903b22fb450587f5083e25dc4eb522183ea2fb290ac02324124854910802d134d48863fa87d71346487e0ec88aea42b019c4ce80232412247c1fe8825244a0d9c24c83e50a322ddc24a89809b6f269c90a80a70062260a4eac3fd13aa2522033c067006a269a033c9a300ce36dc01789e10066260c05389812402035c3db89a9018609ec42780290fb6482490f92370281487e12a80d7016e4b5c05852179306029c90ac3431301019e4d1802f13c200a4019920913064844004c1d901022d040fc87d30fae499c3d0800900cd484690089a8a417124c23f8980995749b492b8caa9b6f36dc2e88daea41339c42e88e68a4030a548c946df84b227f2359c49304a61acc15c86df074d47fe2e4823105322d4a204c40906e5206e12c881b17d1464e2e48c6e89e7142c47544cf8b0a0df427984cea2d73c8c8b5841f232547e615a82bb04a547d615b82bd04a547ce922884e8d170eac34551e1a00217548af4dcba50600ac0128dcaa3bf108c0fe9270a37312d425b85dc95af172c629423d8bae174c11e85bb15ad3396378867d19c9463e2f88be096a71d8494784ff16a61b9a899cad104a60a0c00b512784ae1ce412a83070566005a844cc67002e09941428252a10b06a400b508385a22b8a839c183262510f621e8090969b2d340344f838b66142c03a810c89b346ac33f91ae876b0ed426c4839858220e27b9c40b06e533a619f81b68c37138447143098a4e274a120c5d9226501561208055061111c630d84710c292a1e543861495772aec6748eb095772aec0fc81fd20bd3d3e29780908dd71bbc30f41598dfe28d4375832902b11ac635886b70a1e4bc279cc18307562c622cec4ed08ba204c06b859d064d3c561d18183110a0cda2b5c17f176d01de03b922085ef15ac17b854e835b37540ec8ea082db08e40b681ac853f0a7c06544598ad21e5c22c4ac78baa09bc4e387fb04a62b1c0b043458bb2172414c864704a613b4375834504c61c2275bc185029d2d4e35188bc91eb172c47a4acf85222d4a25ec4bd159d287633e8a1c9d670e6c1d840dd8b76037249dc14912750b3e27e82ce897f179c25f4be187722f821b8c5d306e12496262892482570c6c0954d678a864a123aec58b0eb9301e3408c06968b17a45a24b1b88d22c6a5aac27316a92b1e15a8ac69917111461d4a778602322a2fbc50d14ed167e2f285f6865f167c1974a458d0629126aec67d0665290e37f85d10d5e))) (q (ReplayFast.packedGroup 6 0xdca1a8c46906a128c62718b8a944f34740c18f06943328640ff81fd208d286675a81fb1d8d0efe3178a2703fe0efa4d1c02f006a086c673461d8a1a311a2d5c52f1739124625a8490885b17b4216861c88df11bc1e845a98a0a318a2cace5f03b2406a209c5a90b5a16ac2ca80290825266e28385051f05261e1e28095003525fe2eb8a190ada03424afc4ad1ee50dde1d9837686af314c1ab8ba292a7178c1db85d3150d246e1e28090922310142568bf512a60dd2473c42b11cd24262f18b50880b101463c48e789c20d5a3d3c3f702251dfe2ed88ee8c6f0f141ba45878122075457a458381ae32da2bbc36109ca12645d784968a9b31ec94942d383f2261c4278b8f0f4e0bac3f1830f244a0f9c2c182d288b30ee45a380ad14cd10e62f8849308b2125a196d26d1799027e21580a70c4617a421c8029006a0e3c2c3832d0c22027c1c984e908ea15343048637006629fc1f7802f049207b42bb85ff1e7e1dfc6e38de316fa34023bfce8d1a723d54040817f122117fe0198f668aef0a545f2454d8bd21dfc57286d489b7029c7af4355999232541aa818520b510ae21c85e90c4615341fa838f151e141c2158571149d10ae21c85e90a9a0e3c54785070c460fd42378033005200d426d809f0b0e13a4527832d085615e430886090c6e17fa2a6c8e7013e00cc26d8a8f0b1a15342da84390bd20e3c01a80290c4615dc2c386110c6e17544848ae50efd18463088a9e8c6f057431b81ee91cf027c01984db151e16342a685690ade00d401485fe8c0307c417445ffa036435472f91af03b23e5c2d087ed246e22a405c45778b0e0cb229fc62316a102f61148a6f01790cb604f84390bd2188c32d846312be0cb226dc43912fd128629c8f4e88571b54196876b0cb60d048f544138122104c2c683f487b722d444286f1155617fc3aa866308c5027e21c85e90c462a8c04f83f50a7e14d41c78a8f0a0e02441d983bb1462173a1b4c8e7029d0d560bf8c94817b060c300409f958a0fdc5518439006617a4311802f071e0e4c27484db149e00a401a84a108de0da41aa85790aee0f6c5a8873301660af42f4838f072602fc05e84db07b6482c3b385f50bd20e3c04f8395243a0964317837b058e0bec63081ef002e2c2c111867104de230c0fa842b223a0d8c4139257123641246b787e51fb5246e5328e5e885710ac48d89a325fa03d44cd81510faa334c0de8ec3158635a24d1cc8f037a1fd43d08825137e0d8c6a38ac31d35246e48d8c8f134626fe704849b1bf9268e4d1849b1fe1246e07a81d900ce126c855442b8856029c53f458999de37346768e98885726fc48d8a6914b61624030842a958b10e42f48029071e2a3c283846f07720da456280910af23282562c5a908252a8e5688ac4949f0e3c1c984e9149d0da62f4838f06d22a8a562c029151e00cc36d8b0e954717a41c7846f0ae2104a532d01b03b24bf24afc62319d62a3a0f7c95f03de090c32d49e983f208a20c7c1fb23e249220c6c18d031e005a289c08112310d6e1ad82b90a260e424cbc36725fe208c12c8cd3158a0952498c705058a24c2063c505018d25a62e5896904ad26062e582df04ae0954194896993962f2a497c4cd1135197e305865e91d719f43429120917b19f4607488981fa0ff41f0430385aa0c0c0e8483583c232ca40bd1f921091f86100879785aa005a319c39b131103f60808981132e03f431947438b92095c129872f0d3b22f4373469383020d3665484508357035c0d54145869a180c13d8893028a094a038cae10b920e3c13f807106291a460c2883484770a6405a4101820237bc11d80a71cbd08ee212837b04750406080802b1bad040608080311c5603d41178633a402385a117c18103f2490a080c22f0cfe1a0473a88e91cbd03d607a92010202385a306ceb70fba2b7a2d3c49b0b4d109690080779c2e01dc725424581ae2c3a03bc60d048a11443f18789104a01dc2a880770c1a091422887e111721f8c91287890292109434485f50bba4a1425a8519092613241c18a0f072a39cc1b984d507ee23ac20183e51cb101de306824500ee109472f86810c1a0914478407788a21f6c43992370fc62094936818100ee0e6c33b814f06ca180c3498e6308fa062a30ac5cb0dae1cca122c2450c1b385c73485d3020238ea122ce1701fa09122dcc265002d152e33f8332848b09ec21282450cfa19fc2fa85c91ce639d412b8253000e2d4c1638e2b1cde1dc48f791e6848b09ec0c0825304b220020d5c5c9035503d673485d31c7501b606b827f003e091403681af067e0aec07a80b0845f109403b8e70835702dc05887971861040603b8e710202397c34085c70356392c03b8e710202397c24d86810b92209491280a7147637bc1ca8033071e396420a83e71106146429288890d3a39d20d5c0771ce2040472f849b01fa39a41178d0f01ae152c1ca8ae1035206ac0538def05ae0f5c00b454b80ee39c40808e5f093608bc6878c6d0992133498e82991ce5130e13d8c72820308ec26181011a1d130e07e898102fe08bc24c849309922b0422fccab106508be1ce80fd130205fc30a410180ee39c407e8e69045e183413f810109ca39cc33e817b13020d16655818a845f035c07e8e69003e01bc00c83950c1208bc4b98349068a1324080c10117ad0d1606b83831052) (q (ReplayFast.packedGroup 6 0x2ccc20e81fb16b21b3c105437786ee2e1a07fc0ff1ef10f360fd83cd083a09ec41d88870b4503fe7d780ff1ea90d7e266823310ae0d7a121c02716e903fe121852d01fe330a350d24104b21a82661cf931f6232de23d87851f1232ce44188550a4a13341afc989091a0d7c08940ff9e7e090c296847b0f0a3e4c7d8843b241e1e3469c8c7b072a28ec985849901fe3eb263dcc7b071d32a67b28ded183a288e0118e8a8ef7096412782c712521b1636286cf14521dec5114c9587fa25da640c3ef18f710543524b7581ae4bbc13f4921882a2dd2296c9211f5d048e0fd841d0e3a048c38d871f0c7e14b41f34123883a07ec4e781c30e32048a38ec1fb240648c438e820a98f3008c3548de29833114469b49219242090c7cb8c191f261aa40138dee98e3074c0e8413f83a604fa5fdc18b0f16495c3e791ed04a6307412c86a924822af2490cf93048624847aa8f9704f63d9c60c91f31d1a1aa45fd4c198d063ec21e6c1fb079924864908f54963f1a0c663841d1d0228dc0118de2924330bc45587cf031647b43c58257058e3d9c60e8b1f038122ae33e86831f7519266f880231d1d0f360b5841d12421f7a121cf791f5e090c1e688ab0c923cfa4e5c27b05c60954444c25918e91926342827b1f4223c47aa433987fa0ce2121c8ab079a3cfc12186490bba4aa2354c3fd1831192679f827b0bba19247aa43359d0e008c6f4432983020d12121cf9318e24aa431482e304aa009c12c82b30d522fa44e5826d066a0ca410180170a32074412181d30cb6054420a87d7244a2222638cf5518e23e5c7d084a906863e22638c27b0c933e847b38649251a1f6c3ef8fab246e334c0fd92411182070a324c4511f410f3645583cd1ef23ebc7c9864918e231e47d68f89099a16fc0168e8c98f33d547c98f3f0c9231c413d82e304aa09642b58bb71a7205ec1e08ae098e31a1413d8f551f5a3d9c24d91f318c724fc74683fd17f7008c6f7464984f617447aa92a90d0a3d9c3e791ed06d647947d543cd9f5e3de47aa8f971f2622ac324827b1e7e318c5fd92a904f61b5c1718429066a00b401382590a323e4c7c48e8d00ee107c1fe856b176e320c69c817b09920f325fdcf671f122d647d686210cfa4cf45d687cf23da22d45c2816b082a0df45fd4c6384f617445d992a91ece2d667c48fab083a2ac40fd891d82d6201c3ef86c9123922ae7d78b591ea91b660bd8ae084cf094c12b825904ce0e9c36c8f8911563e825acc007185e3d9c5ac8baf8cfa3eb25acc7cf031647b43c58257058e30749828b1f9d1a008c53f403b84a6095c12c803a957b3a2c521c0231bd91fc62c78f968d732ebc129464984323e5a309c17f055d139e12c856a89730334587428b81861ae4064419b874626220cbc6ff0ba617bc58f8613157a066c2738197051612e452146139686327c3248618851717bc14580170fe2184a43fc18b06664c2c92b8873093221fc0a74b118bde2c4247ac4cd158113d60bd8c9f17ca07d413d84f48edb0b1c45343898712271a21bc17f03160abc92b827b14563ada15dc5e10dfe1e446388b59067e0ad415d8cfd0dce23d443684370ed9314e1db864690a333f4428423b89da08ec14e443f887e3342623c14f246e357261fc4cd07462b7c21fc43f24192f5e21381ff0b6101462eb82730556131405c82ff00a20de25e8c1f101ae4c741eb84c9002e31b45e7c1a910c92f3604c81a900312ebe12c9240973b133466f48a584fe2b84452931d18a213a4036465d947619749064a35873a169a3c6c17f0f9e0ccc8f692370e5705a457e87e48dd317543c645938b92312a00dc493095615a440980d717ae164c5ce801a82b305643c8872b14691b9624b84930dd20a64493928f0dc90f365708493092e15a41e6861d0122164c40948fda41a23f40a74013832218c40098172975317946424ba389ae02762c3908901ae02723eecac10fba1f925cec3cd0121214637383230e5a21445af4b7d8b9223ba1bbc4e109ba134c2eb84b312fe0ddc0484a9d953a28324a1c317128608a22c7c4e30b1d2d4e2eb84b301a22e1c35b858d122a15b42a74b47852a330a51fc49b0a39252e599841d129528762668a1c847b1a0451f8f350f9e48145cc838113120e0c7a084151e8a132411e84fe961747fc27f4a3f8b8e209451f4af589922d8a218c09108620ef461d491b882a02f21e4c3c9123518de31b85a895cb1ba424b450f8bce1d841fc850f0af52b2e20e81fb149d1b6635d84c90db22b2a360c83324da20a44398183141a1b043014acb8d9a1b2435f8aca958b47dc43c8ac3899204860908088954709642f585e51f6a3db47d38265002e0ccc679923719a629547498bfd032a063469f8eb71e892a7e40e8f49151f0b8c4534a87a09a29be0188f5494d34754472d095149a3eba322c169073619122bcc467187d01462bc8051023d115e22b8254844f089c4729185083e4582472c4270846451a3e6cd0f1b0a0ff46cd418f83b2063a2cdc59b0ed104ae47287cd0255299e935816894cb27dc87a4a5b89ae0242267c48f16fd0fee1fd84ce949f0e8c6408228938b076465247b19fb647f47eb474b89361a6a372c7b125a517f63a585fd173915ee37289c50dd90c2e185857a887b35846d181811a9910be18e82e887eb188c1fa842f087904f65c584b5027a) (ReplayFast.packedGroup 6 0x18443be45b78b6e3ea24bfc1d906690a5e14b800690c3062c3c587cf101207f452a89d3084621822dbc6a90b8e1e247c8839b17ee16da486c53117b91ace13984b70d65234610e854718a122d60c5920324ae22c6163814f04b2093a436c6290dae10a45f480068fcf13243f34865990a01d2428c8d107cd1f9e13d8a448f831a1c2928f5713a6044c1fe8dca8ec710743524755883a171c918878919351bb61cd869387020db4416849913f22c8c24a407580ea3d5232fc5d7252906268f692050ec218840b4816704f607d494787c10cc101d6432818900ea197c376869d0f9e0ccc8f692371f421a4c79f46ed914e0b8c79f8fa11ece1bb40c087cf031621f48f6878b0ec5115e2eb84c504e60aac22b8b2b0d6d1cb62eb84c504e632ec15546ed8d023eb2287c50f0925139e20f83b797a60f9a190c27b09cd073e5dd889a831321940c485d300ea173c1db865f0642073c45343219e7e1a7411888a705320bec174878d0642314469c469d8d0e1a047dd465f80a206221dbcf3f00a2314c63385d309fe4aa42e78231114e0a6412c82c70e5a214437686ef09923d9c1db8681007a3e347d98df323ee008c74843b78f1a3eb434d9203093207ec6438d3a85772ffc1db82ba8b6f1f9c74a41898cbe062443280750b6e3cd47c08f77030210ec91b8c428b6f01d432f886503123e4c4368f3f0b6e149434388a70d3a0b1c3aa89288b6f3ea47dd849b046208ec12c85b71f2121b661980748cbf3de40c488650cbe01d23a5c5251111197e7c9874b0cbe3ec42928687053a3eb44448f888cbf174437f92970cbd1d2e4368fb10d0e3eb411888a70532096417d8b5f0dce1bbc3a5486d8dfe197c11888a7053221b2444c5c7104a215c51d923106fa336a436c26d0c97192c37346f39d0a008c6f3429d853213b432386f305391f9e0118df68ec73d9c6f78c1d13491c9e7c48fab1ece048c7d846e3a46e49021fcc18107f1197e453829913bd0fe61cd841d07020a9c66c4361896e0d82114cf9f1ec63e640918f8483133de44328f3f04520fe47d08181068a06247c443f9845201d4146c23b09da0a643f3829c816b13b432380b507f20a3432f422980ea219479f8f930dc62a3c1148f891f5a1a043c6886d1a7108a637f82290ec24b9a114c5d104511b8e03a8f930e4e18a4171800716a209545e586e30ec61d84016890d26491c9e44486811f5a1c9c48448898f1a33cc3e78cd323da22247b38c1d1f5a126c631488986d6291c69c486d85320a1c5e8472784e60aac393886c90cb21947cb469d84620a6434e8aee90cb01d4372c4e50dc921560c087f18ee21f6c5179237058e22c4920477b9f423eac7c48f67083a07ec15393308d8b00b40138e7f06723782305c4ed0c8e182c1fc463d883a185a208c17f073a1e346558bad104e1f5c387868d029d096e5b7929314fe2f4c4d2415989ca056424b42299f123eac7b3841d03f603fc3f7876d038503fe404863c80eb3d547c9807508223ef47a28c37186a03fc0288fb90cfe096c7d387cf23da09747ce80831a7e261c5148450810719fc0c592570f9e47b41148eb70c262d04189808284bb28c4444425b9f2631a47ce825b0f4e34fa12dc67f186e30d40bf818b0c262bec92b8313029e0534041c25d04b60894041441180ea1fc423d82cd0d0a3cfc07f8f930822014442a877b12fe071429287cf24da22d436288650d0a11ec1578a2984f6272e628931d0b32141c277486582f606047c384cd10ca2d8a362c1b11a6634f460c8d37099a06043628aaa92ff35047dd8f911f52060421f88a5872a16664fd85988ef71a14000817f03621dec7dd8f91187e3ea242acf3f08223e4c07f80750fe211ec166885500a222940e2852524ae25fc4c3c3b918f525fe0d88d3d1a6e1bc40c0814f1452096456448a59a820ee445248559e7e22cc3f8477b838a1494309925704f61dec0a744118fe21a1479f807501fe3e4c22788b30822149444188550f4e25fc69947a78f4e0cc24bfc685099a2d8c590848c8823350464383310ae20fdc7c88f9303e63a5406b8023130e1042483c3f7066122ce342878c8fe33cfc07f807516ea1fc445588b31f3e3e547cd81c503022fc49368395120e3e140b483a304f634d42cccc51263a16640364907914a1e3469a48b38b1e222625a92850926135c26f854f0b6a08842b7837319420f623f8c0ff00ea3cfc5ba85910f0a0ca47ca461983060aba02cc61900b2241c5da444b883a112a2c8c4b3170e03444bf8c1680eb01d47d7452d84f62222200ca93028b09ec01d407599ce3cfc07f8f93028a14b434284011f5a3e840c08bf1072a16440c08f67045e21f406b8e8d00ea37ba200c629000e0b8c13d825504b22f2c3aa8fa103023eb437886d3080222ca296c6850bae2d5c954859117c214b22c8c685199105166738f3f01fe3e4c67587f1028a3e5c5d785908d7f272c00344c3898600ea2c8c6d70d7e18a400382e30e72164429883c913f51afe7d68fa103022fc41ca81811ece14b4117887d251a035c746807508490516664867d1f4a3e3469e818107461b040a286bf15bd33ae07f8c5f1f2d339e7d780ff1f262dd4342844f0ba64aa45d9852c99931e3469c4cc382fe21f25bacc691f2d2d669279248910f125424985a38a32132490d452d8f9e48147c48fab1ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ecc43d818103b22cac011825b079b30a498d82590dc61f6a1dfc5e91f423eac0c085cd1ece21ec43880231d1a30a45e985c1145e1464163920709290bd62e482f511de3d7c7bb8181045e21f437942f58d5233cc3e78cd323da0ca4654420b91de3cd20a3c4a70b0d006e43285e50bc2177c2f1814700363d6c7ab8f4d19363e4a00dc8650bc2051c00d8f930bca177c2f183bf05ea3ebc2f285e10bbe178c1df820b12fe0f3441d8fb71f3222cc3d38d3a9077177c2f285e10bc60efc105897f079a1e146218f9f164210742e481ff1076251c44e882d244a25524bfc20b0bc21e142ef85e312fe3edc65b8f9892ff171c3c4841d256628dc0138dea879b3e047ba844b1ef5082e2f185e11f1e3e447c28cb704163dc217ac5e30bbe17841e6897f1f6a3e74003827b005a3a4c91f82f523da12243e7497f92fe17842ef85e3079a3e4c2ef8b231f321334171800704aa09ec12c802d0ad63a3c69d841f07961b645334b23964619f43428f9b05c6177c2f085cd000e095413d8c5904b21aac2b58c871a692c8e17185c70f9e1e248f68b33099a095c13d923f164300b4744497f8bc2177c2f183cd1f2625fc7da8f9d1efe1074003827b005a009c7498df505ea122451b497f8bc2177c2f183cd05c63e4c4bf8f99099a095401682731d1e16fc7d9497f8bc2177c2f183cd05c63e4c4bf86851f2d25fe2e387cf0f1247b459984cd04ae3dd461a827b247e3a221e6cf8f1f0a3e2c34287cf23da001c13d923f005a3a1a1dfcf311e8a3cec79b8f41079a1334599883324da1b3a0a3c01b10ca178c2ef85e10bca17247c983bf028e3d6c7ab8f4d1eba1074341897f163f23bc7a5497f946e1a560138de2828f21941df801b0b9223bc2ef8f930bc217244bf86951f7a3ed40a38fb90cfe1d5255cc41d17a11a567c985df0d2a3dec7db86830d52009c6f846959f2625fc34a8f78828f051c08482ab06021c52375c6630dd51a5620e888709321d543418695004e37da4bfc5df0bc617847c78f911f163dc434186a919e60cd44a38423123b07fc41d43bf803621942f185df0bc217942e48f93077e3d344778f571eb62ae43aa43bf90ca006c2e483bf11de178c2f08f8f1f26177c7da8f7f083a009c4438df509321a521dfc8650b9223bc7c988650bc2177c2f1801b077e3e242e6897f123a2ae633e8ab88b4704242d18866957310742e682e3000e10a40138c59110e12643558f7d0d2a37ca4bfcf9310ca177c00d83bf0bc63e242e68755123b0b8c0038429005a09ec12c87b71d1e15ac69d891d12971324409491d883e201c55c81f50e4f31c40a843bf8bbe179479885e31e6e3d041df87e30d9f001c016827b247e39fa1dfc41d04531e249128c9c84171e9c4598d32803708a47c988650bbe178c2f085e500363d6c7ab8c9b1e99006e7c988650bc2177c2f182291e7e006c1058fb51f1e3e7420e8a8b1f721a043c68a01120e34fa105cf9310ca177c2f18229077e1b3c7d58f93083a07ec48e820a8d9f3da47b18ccd0d0a2cfa1dfcb2310c908a64328b7d0035082e0fd841d1562171c10587890d9e2cca00dcf9310ca177c2f185e10bca006c1df878512fe171c3c48727129608a47d78cb325663eda393cf8f1f2232dc7c243cd9e8e3d1479d8f3708963d021dfc5e50bc2177c2f183bf1e963dfc7bd8f711ebe0f347c043bf8bc23ebc1df85df0bca1c9c7ab8f49163e3d72393c5df0bc61c9a1dfc5e30bc217947a68f8f1ec23e4434181c50d520cb419a401b9f2621942ef85e30bc2006c79f83bf12ff3dfc7bd8f7118c63dd21dfc70b1f26177c2f085e512fe30dc1df894b99763d5a1dfc5df186e17841df8f6d1f6a3a4c7ce832d1066211c0c58b33090a17021dfc5df186e17941df8f691f322c8474743bf883a33243428f631d120efc4a54cc98b8e062c3c492b31ec60cb47444c378bc617842f28f4d1f1e3d847c28e8716431a145ec497f8bbe178402e897f186e3da47da8f990d0a26245908333072a008c91b8df10db2252261bcf9300ba25fc2f085e5186e32ee7ad8c9b9ea2318e3428c43964e4aca61bcf930bc23ebc02e897f083a30d43428f6303f62476365891c986b10742e38a370f124acc60cc0231bd525fe2ef85e30bc217947a68f8f1ec23e147c5868512fe1cc24a5c2d30d971b34365894a982f1aa419a410f8cfa47ca00dcf9310ca006c2f185df04221c2c2ef85e10bca043c5914a57865a19f40c5427d8cfa1d5212dce930cfa3a42087c7b7039a11ec7b38fab083a3a347aa8a571f5e0b4c273825b138609f40874bd9865a062a5e8c6950932221a5dac1d90e612cae6f9867d1be9006e43285e50bbe008c00d8b2b1e963dec7af8de716df063c0ec814496573e4c43285e30bbe017400d8f890bca008c7b38fab10e226ac7aa83fd16dd006e4328b2b0046178c2ef8f931e6a3cdc7a08de107fa1534264801b092d2dd67da867d1f652dc67b6867d1ed52d5e1ce869296573e4c43285df16463eac7bc841d17b21a4a591c5e31f112c862ef85e51eae1e3469d48399f623eac7cb844b1f1106de41c81b6857f1c1461c82bf04a52b2634086851f712aae0138dec9517175c26281b306f20e545454a47896a124c2d192848ca70a5432949a596e208ca4c3c33f068e0ba446b477d8de20614301461188461a9210acc8b042a) (ReplayFast.packedGroup 6 0x2d547bd447d8d021a147d38fb9030201446178f7f04f619dc23e8644957b3d042f38f449547265c34286e18dc217b42f38f8a8dc33ed42f48f8e8b2308f4105801b10ca3e4c5518f970dc2107434286810b223d642f78fb88b231a1455e80511d66164255ecf530bde3e9a370c23d1f26219400d820b15463e5c79f862f06f6058c2f98abd0b9a0b8c00386e10e761464244921a957b1a0420e8abd07f2060458f81fb0ee216c43f18485245d2c7e7af8a8b1ed52af67d28f65055630bc4c1c1fb13052a8e11e886514461a143408aa28ef71dec7c785f11eb52a8e7d785ed18663e3254fcf870bda3e9a537cf370bda3d12511c20b1f2d28767a585eb1ef526ae7b885e91ef5265e7cc85e91f0922ae7b885f11e9520be7a985f11f0d1c9e7a885f11f091bce7a885eb1f311b163798f570be23e2a2dbc87d0b6d04fe09f814c8b233d2c2f78f7e866b09ec62b42d983024c6c7b0887d066908f636285910416006c4328f9305b20b8c003827b005a08f432488951ea23d347ab8e810bce107c7ad84cd105e1bc41558f588c933d4c2f58fa2847b0b64432800705c6095412c81b9047a1b142c8801b0b9a18bc0c592570c9205c43934649953e17ca16cc23d1f26219410585910d8a33cc3e7833319a6481491b82d906fe487c32488978bde179c7ab4649912e17ac7cc8f8b1f6a24bc32448979eb63d447a68de3125e49d21bfcf490bd63da216cc23d10ca164416c85ef1e92229c11882c704b22e4c0a9928285b318bc432801b0d8a17cc957837f112a0a544fe82c705b22a8a1bfcf9310ca082c362823d003618bc2f9889711561f3c90292b319e6334c1bf8894915722544fe82c704b22e4c0a985b6912f1f3c9028f611ec64acc7b6437f93fa0b1c12c8a5502a60cd211ecf9310ca164479886c51e6e082c2f78f4500363cf41bf92af1e763d0c11e8a1d072a0e8c13d8d2b03e20664570437f9f2621942c88f3100363cf43628f370bd63d041bf80511e691b162c888650be23d5234ac7cf066647b491b834c8b6f306474445919e7e0ca442a425b85c60aaa105c6e51f262194105869504b6006c2db86c50be217ac44b8fbd1f1e3ed433f841d1f7216443768f7e912f219410586950b6e1b142f585f11f26096c00d868311563e447db8591083a1bb47c046c59eb61a0c7ae45b79f26219434a86c50b6e3e3c7ad85eb0eaa3ed22dbc6c50d2a096c79f820b003621942e48f93066648dc2db88ef1f023d2c7b885eb1ef61074173883b83ea1b3e4fe8897257116de41d85b70de63e2c3548de9182e21840138f608d8b1a54105801b10ca3e4c2f88f5d0d8a09747a546c58be217a47ab8c79132e3a044308f488d2b1b1434a8fae8d8b096c1948f3e8d2b1a0c1058fb086ff1074993425b803621942e4825b06fd0ce60bd92b884b73e4c105801b1f523cf4432825b0bce17ac7d386830d2a0ce47b246959f523e9c3418f5317f609ec8f986c484b7006c79e820b1f5221947c986e51f463e9c34181c519e649b43c5894704b63d4c2f88f870d9e10747b28a3717622af212dcfa304b60ce63548aaa84b73d940fd8bed1951082e00d88650b923e4c12d820b10aa22cc19c86950bd62c7a34acf9310ca096c459801b0416215419c86948f4f0e8c5cc46958b921e9c003842905c617342e48c59163e17c44368c5f0d563dec4438f7086731a542f586f3005a009c74083391bc51a564d585ef0bda3d347ab839b083a296434a49ab935617cc2e682e3000e10a4957802702e2096429081d10e76074c28c81510fae48945668dee935717c453749978d521a52459c8551f26219400d88b304b525fe2718866916710a412c800704f631d4105485580363e8240dc2e311291b3e20e8a3715551b1674580230d5237b2105cf3d0b921b3c79b86c504151b3e0138de1005a39fc21480070b9a17b42f885e91e8a3cc47a086cf08461f8c3ed922510ea0f8c5f5881b07ee3cd45ed8f428f4f17bc58f477b8bde17b47a646f38bd617a47a644e7804637d21dfc41505eb2824985425b8dca096a133c37b0ef5096e17a8f3f003621942e48f9304ce0dfc1df87a704b6139c5d78fae89cf1e9c5be8f4b0bd63dec44a89fd058e09645c981530de5096e0c084e704b60ca23d3c5c911de3d7a1dfc5c906fe0efc42a87a70bd6317c2d18f7a89cf107c27381f90a322f542d84855880207647bc89d713551e9e62f8f4a8217171c3c4833310e61e640c283a3001a2e6443e8bf702150efe62f8f5e86ff23bc7bb426785ea3cfc00d88651f26099c1df837f0f4e20ec42a85eb0dc62dd242acf5b0cfa3d6241dc39b0b8e1aa4307878909322fdc24984c9165a19242f58c791d011e9e0c086ed068a107c12dc25b080207640118b2a86ff0e6c7b68f6b16e20ca47a485eb1ed24cf4307841d0f1212641bf43bf9eca0efc3548ded0f4e3d4c2f587551f451e9e0c5832d1445099e79f82f5003621947c98fa104ce3d542f58fab0dc71074376426787360dec0c08345195a3ebc133836504f612645e18676879b07641fe899685eb3cfc00d886505ea17bc2f685e71e9a3d847c388551f150bd67c488650be20bd47aa43bf9f4e19f47d242f59f26219400d8f3f05ea17a41df86890cfa2dc47da8fa710f606040ec8df500460f3474943bf9f26219400d8f3f05ea17a41df8b711f4a)) (q (ReplayFast.packedGroup 6 0x2f7459a811f0a4216dc39d48399a1635bc6d58da71b5207645c6473386d617dc25b82608bef35bc3e08da680df00d4053806f0bee1ccc5ef87278fb23c1c3938f0b105f47fc54147d983f220bc72e81d9031d1cce2fb806f014e01dc0b1873306f6058c06f87d91e0e06b45148a928fb30dec3ec882f8b2a2e223ecc1631cba07643bdcc6701ae272c587827b04b226d442747639e0e25d46ea45f780de029c1e785f68313179c0c445f780ee058c2fb87338bf209842648499114a4c622fbc0df21b6434c0c0839b0756319c06b90d9095b2c3c12c88fc80df01bc1e7c2990596229a0dec1f9031d05160a28b90831f08c44538259058e054492781bc82af0dec0c78c9904f605ec98e8c51079e13ba037c0a700ee189c0378f090a8217e41308b350a0a12640ab8bb306d6185415f86d70eca449c40b85f680df189c28b806e82af2cd429087330ae62e8a037c763014e01dc06f877b140a12b42ca91a918ce035c1eb8b0f211209640d4815115c201bc3e9839502ae230a3bdc0df0bbe319c3e08e6103b2035c587825902a21f54669877a8f8307e42138561065a0964419889f031619141c2863f0d9239923bdd1a90b2a2cf2124c5410c4e092424b4763814e01dc3138763140a2d443bd90d50a8218544c086d70bf209843b291270a0a126440b82bf0bef00741ca85f706da10545fa477ba1aa150430a89810a411d8e053862701be177c1d590d50a82187e36b8b351749145e2a085f904932f7459a8ba2803b092400e43cf879e16ec678801d0a2e0926124861e80ef029c03b46dd8d0243da1d5cc6704e60912072c1fb248501de03b80e5075617a42f1802f005200d432886dd0e4e060498d87db246e1f8c3ce80df029e09642b08ad1161e389c06680d717c635ba328c1631cba434c78381d9138a2e440bf843d04f6194226ec4dd15fd1c9e76481ad10f51b7673090d707f23c2a328c2cb04ad137612c8560875703948aa422183f62bea072c54123fa01dc2a08495096e13742a08497092a141424c80350b92058c07290bd217e179c5d9864f218242e4851869108de35aa072c4dd0a82125c24a85050932189c0148035005e1b741d585e704420fd41fb864f01ca3bb46e88ed70fb225d2327c2210a82125c24a85050b9224443b288be87570eac8b040e583f2189c2a0802f0052137436e80df0f6e00d40b185f30442319c45f811f0ca20392110c541092a189c110857317ea193c399446f97ba166423783f48dbb125424b8b350bc2177c2908ef11c9a1ccc2b980091746364226ec541092e12543138029166a00bc06f87b70c5e104c26e85e10d3b148439d92d70b6f33d41268c6a81cb07b407244dd82c600bc3178b4f0be5104e2a091fc80ef104c03b802f0dba00a4256c5950b6e09646148f088827189c20984ac86af09842fc85410c4e049c26e8356895b01dc2568a050d3a1b7601a90d48d3b00bc784869d0d5b0964614469d8c8a00a472e83f901f919160ec85b796b20542256c58f140a00d401482610a82058c4d184ad2172292c9984553969e4302256c5610d5a4a142ee40e5949625f452080e5137901de03b9155013e46a203bc62700ee104e5a88541161217e413084ad013e104c093835786ae15cc39c88e70e6512b60178eef006a42ec014803514961504313839f83f21b5c39c82c7037a1fbc3f691ed246e2d24427407780ee027c2c791a880ef0e7c8aa802f005200d403b83ab9de239341fc90bc80ef281413085f90a0a00d4014802f0a820dbc24c816300ee12b40c081631d8a3b5c0ec8053072a0eac2cc8d18895b0fe485d436f86de12b41fa43f983b22e221cfc39f22a628148dc8260873f027c2c791a085b306041d1860d15fa034a133cf910bd23eda020c23d041621947c9826700820b643b18f5d0bde1e146218fbc85b301041338f93047a006c79f82d9073e1d8c0c083f90b6e12145eb85528b6f490c0ff8553805a3a521fcc3f91f02139c028869c89cf1074918439f87f206043b18f6f1f0207ec92184570d390b663b18fa880833e4c317823d0416006c43280410ef61aec16c8f910aa617cc52e894485b33e4c133886500821dec342801b105e0b642e392250c5e08f410585f11eba294c4a2877b0d0a0ccc91b82c70be217241f287c107ee22ac40182551a5a096475b42d99e6e17c4798404184ce3e4c105823d00362194020839f0d7617b454f8f910aa61a1c3e791ed13a63a1c01682d8873f1e141cf8fbd153e14944e98e9309ce00b47b644e7830221f4273439f8c5e058c2f985c9073e1e1428f82c71f6214944a24591928a0b1c28fc1810d3e095a28dc1ff10990e7e7d485250f0a0e7c7b2878d1a6e2aac08983f707fa200c7bb439f9f5207ec538884d058e3a2c12a825902a6290a020c20b047a006c432895d14de3d1c79e87570082095c155827b19ca3d0a133cf930c5e08f4105801b10ca3cec133837b073e3d442f788391f390e7e1bd8f951f3e18bc0b185f303021aec20e8c27184a08c412c814f0fa61f5c902922516660e041f3839f0742146c28f80ea84cf082c7c28f3b00363e544328727030208f47cf85ed1f3a0714936931b1d121e14016931b0b6e3d8a11ec20b003621947c9823d0b222a8c7cb8685157a099c23ec8971f6a17ac7ad42678d0211f42f38fb3055630bc17186dd04ce) (q (ReplayFast.packedGroup 6 0x63c12684b904923a6c2a084970992165c7f984950a0a037c3db8fef06f6058c5a78ff7021211bc67a8ff51a8e09ec5d344b981be09242a08009092e125425c84c909322cec75181f90f6e125c24a850509920dec0b1846f19ea353c13d839d0f5112e624b84950992126459d8ea30b2e409a126c24901be09341b58541092e12543db86d724164b5c2a084950b6e125a126c2490a82189c59a80df0f6e125424b8b4f0d39063e1248bc1001209340c78fe8849b104c124418f831e10ac00482490a82058c74e8fff049a07e424b8495093214144a1846f1a91063e1248009031e17d41ab824d23c22eca126c2490a82189c0048b35092a125c06f87b70856400c2b08b4f09be1dbc67a824d0e7510ae00480351fbd0d5e313842b12120d5a124c009031e09240198f3a801300bc01480330011051666b80ea801312e40dc800914fe051474644b9801200d47b3418f8052063a1facf61013e3da20c7c033031e0fd479f43ab8d022f62190c95906424baa0c7c02f0066063c28b84b907ea189c6e38513006a0eac44c8b151bea37c42cec4cd0b2f109c46a816c831f00cc28b84b907ea371c2898de7006a063c1d5cded10e22e220c7c1f9075621c40c743ab9bea13341d58d0102fe2b0492f890a875737d41d580d71be60f5c2d38bcf211114b61e580d70662100c6784517806a00cc1fa8e8d0a5a00cc1fa8f668a2700d46f244b98a2e0fd401984b91f12027c2cb44b9806a00cc2898f611bca34bc04f817f01023da4633931b03fe1f8c57f879d04b212e400545978b2e371c6888cdd1d1d165e0fc852d1a0214d63568afe8a5b07640a2451787ea00cc28b80d718ce2c3c12c82731f12027c2ce852d15922f62296cdc70c8a3a3a28bc0350bfd144e01a8e8287eb11ec12443eb884e47dc383864c87a7109c0ff896712ae09ec505439f9d3a027c753436f9fae027c7f0434d83f606f45584249814e002480d41bd943e480a0b6c7e30fea30720abc7d70fc60d32004c029001101de34c860280df1fd43f181fb1652479a004c02f001100363eb87e30e55002601a815700de002400680771b9e029c5e08dd480ef029c03b8bc11e1101de03b80a703b20dec0b18edd1db64cc42a085f904c22aec264850505b211bc68b400d9d86029c5e08ec8801301dc1bd816d0012029c21285f6801305b400681570c4e0fe40ec80a70012175c5b781bd073e47fc8d041bd86de467a004c16d02ae00341fc80770012029c0de81d906f6037c5028249169e19420decbc1037909260b185f304921dea0b6c00d02ae01bc71d807706f6058c1fc81d90012360c053911b0a8217e413084ab08de13242cb9128801b05b400680a71782389a006c16d02ae01dc053800d07a62d3c1e791ff07d50f4e86a836f8bae15044c086150bf20984290850506dd003603b815702da029c06f8a05001a13fc5a783cf07d500361bd81630be60fd41248c9121a6436c0de808107460b641e9889700190fd60b185f30492434c63380d7139614b4587424998be193a0b6c15700de01dc1bd81632152060405390a70a82125c24a84c90a0a0b645eb8d6908de42b20abc06f0c4e029c12483f502ae3b7c58a88990a2605b46ea45138c4e1504068861e82db347466e8f0a82af01dc03780a704920fd42898331190e15c4201815702da37520abc3310806321c2b8862711322c540b681571e15144e31385171db50fd67618c691d91092605380770c4e09241fa85350ba62c5444c85130bef23bc72f45138012144c2fb453583f201bc06f85351a0a38dc2a087b70bf209846338bdd023e33d463585a984b22bfa29ac62703b200246c085410a69165e21389e324910fd612480a700de01dc31383f50ba62c541f585138bf2098425384df12210fae6b7817f07d50fd60b18627214e35a471085410bf209840bf8513021212ac5ee8b4f166a137c85682bf0b0e0fd48448579176619bc5f988c28493029c03b86270b2e09241988c87162a22642b8840302da1f048d4424980de092431385171c6d092631381d916de09241b5911d073f15041cf42498492447a0b6c54101a217e40b685a88b2f029c03785970ba623bc86a45978c4e145c853416d8b2e22fa037c03502da01bc03b80a70cea1a2c3998f071d9237544ba87270fa63c54787468b9a3a345468f8cff04c206041cd81d900a71264029467580ee01bc0b680a70cea05fc34587330fb220bc1f5468b82fe1ccc3458009121603c472e468b873a05fc86d8e2721a61a2c0788a0d05b2225e3ce86c714f119d605381bd0a82189c2fc82610992126459d8d711a1a076429ac109073d06f66d18d0b07f235ba0b6c06f00ee029c0b681bd0a6a2d3c68e41bd82da01dc03780a701be06f429ac7331e1106f63138d1d1a2a33fc2a087b70bf209845ee81d90df2161c59a810919ea132424c82bf211209ec98c8675127a31ca0b6c07700de029c06f816d0a6a2d3c6858d6f03b206f20b6c07701be05b429ac17f073a32ac419882707020d941b1841509320fdc63e853518ce2dfc46680cd0172003c12c879b10731f4c3f247338bf2098426484990afd0fae713851321ad05b603b806f014e037c3998839176636942a087b70bf209845ee89810c2a14143b282bf07ea02441f5908919ea19bc1a7816d118520e66338627107215043db85f904c2) (ReplayFast.packedGroup 6 0x14ec64980cd015a163c2f485190f6e094c13d81690fc61e744129225001e0e541c6841507ce038477f427d803a002400a80ab10a604f606f80af0dca3bcc3278ef4822b19f477240e398d23b5a055c015003a00240b180ab1a36346442981b110ee347c4868b97173611ec37c8115068647f427185871a4e23bc28c849310ce114c68b84991a4a1c0433e86f1127e312451283fb246102ae00e80df03ba02aa057c10910ce1acc1558273122902ae2b580df003a1edc00a800902c63bb40c085990dca31444098583072a3bd413d84c91de648342e28a0e80cb19f477a4015802a007400480ab00ca02bc0bf851701c6107c30f813d21bd038e1d180e2827b107c0bf851718d242ac0bf845f11f50196004801d002a02ac057817f01be058c3db813d0362145c03284b50926132416c918280cb05fc1bd83d500ca07e448587e30f1244441ce88fb1372018496d406582fe4294863839d01e214544dc806518ed04f60bf851718d205fc864890b0fc64444074c39d175902be0578d9b083e187c48680df0f6e319c13e862905c61afc0138d0d023e1be42c380e9064e360c233813c84fb107c6b882a71ad2014413e40af9b36107c30f890d01be1edc63380af06d62ecc4c0827d08520b8c0038517004e09940de817b023e005c37c8587064e19c461c880c84fb35dc3728b850cfa35e2057c0df0f6e0dec10880af1aea1b9418b40af81be168c443827d08520b8c057832684fb35dc372827d1af10c5e314842905c6001c5f4802702cf0c2c19340ab802a007400481630c0a06c4055817f062e15e40b3817f01be1edc2c791fd09c6498c2f4853b0926324c13d80cd015a05a421487e30f3a003c1ca838d082a187c87446518de228520b3c1670155193e33e878c8a2f10a428b8006862f4524275817f01be1edc1a184e324c623bc249827b093205a43f1882501c2461454e911281c30d0c27188ef0926031424c80ad0ac210a48528317218d02ae30280ab09d6363435f823b1ad502ae327860501be058c328866f1b6224ec3db86e50df2138c9318dbf0926219c06292f11b7a02ac378897901c226ea337c0df084615e430f8c9108521edc2718aa08ca336446c681810af1193e06f8d890f6e163c27185e9092603146ce80ad0ac210a46b646058c0a214c0b3464d84a6095c12c82c7029e493c0e1416782fe059c3ed87df246e334c0a7825904aa10a41638b032175059e0bf816702d207e413d8007217515e60ff84230af24c6a302c8531b1d15e63f18565244a01ac07785c089d717a42c7446ba44a17021f0c6210ec2179c235865881d3037c1fe83e10a3203bc074818f092e12543dc92d709ae137c4b7857912e1005600e890d01be1edc00a84eb04710f861fe8c8307c21696264883d0926483c60143278c9e25c407389cc854f060420f839b054e33645fb423982c6204c11c859909be0f2211cc37b02c6204c62889a70992166413d88f881c7038c0ab41eb835e25ca00ac015003a18a406f87b705c6001c148890d1026035c84484df089208e411f81d0802b00540f5801c855348fc111d29b0b8107ae06f81dda3fa138c06b80cf0a760c9a067c4e31025005600a801d0ad6058c942890d0a760f242cc4015803a15ac06f87b7000200240b180d70b3231444098291134e00dc1ca8b1b04f642240bd81eb002a00e45db822302d231cc44582590fc60bc415480cf016e20943d98499256e0d940ee823b220115b64b482548ad70074275c0df0f6e0b1648680d707ae2e8c40941b396aa1cb461781b30c0a1bf2149d22500dd09260c08bf0837b1d8431087bd026b1cd42b68752803b029c784801d037a00240539179083e037c30f8135151e0b1209ac5e10ad618843b08b15026a0b8c12492a8826b429c14c823115de0a4c12c84c909d61f7409a8c511add15ae54790d703fe229c14c823104b22bfc1658d6e803b06f400480a722f2107c00e861f058a0b8c003825504f6096463a919e858b058c86981570f122fdc1ca83a30b3235ba0abc18102ad00760de8009014e45e420f80df0c9a18a41718007004e095413d818f04b2194458a836b179615ac5db872302f600740fa81d10b4a369200ec967100e05ac1ca84c90fc6031491282c507c200743e6465184aa3164183829105561d22327c0ed01c2264a326c41f21aa187e0fc816d0aca489403580ef07cd17de2f0885e849309542e88bca81ff109c0ff80fe837b029c78480a7049217dc013915521aa08ec61681bc847707e411d45f7804e43542db85351b4908ee0c085f6837b07e48d1823b234a19f40de91f28bef30a463b825924f514d60fc85348b6f035c1eb8bcd2111141694c91848493029c78480a7049245542828e5f233e0fe435f90d48a0b174c5ff85e317664aa472f8da52352337486a443d83fe2bea15fc16302fe10f2126c6850d023caa124c249014e397c0538f090012029c6338505057e177412692990c520b8c00392a904aa17b492c42bf8a0a178c1cc829d057e46ac28991ad0cfa10ac86a8da505c6001c0bf82550a2f09ec12c8bb68a270f041f7827f062a0072282c2ab05c6093225cc0b1186202da237d22317d510ae0ec8b04849b037c01b4249814e45520c7c0df0a3203cc07780e90e761ce4391830b12d90026014802f031e00240198f3e831f09245e080090856)))) (q (q (ReplayFast.packedGroup 6 0xbd48fe85310a32138c0fd80f302c60c540ec8a8d082a0e3430e858707660ef41aa8c9885eb138c249849923fa14c41a1828d015e008c37c88ef1cda39ac71c84430cfa0bd21fdc02316de39221edc00101e6117c162802d022a008c5b78e5c822b434c85c84e3068647f424985190932045485480231772484a162c45f000200241fd8515005a15341628001001245241ed81d909d6008c72d43db952609ec12984e31982124a162c45f000200248a2917b058a000441884c919160e54222862108be00240118e5512ea07643e98a9307b609ec617917c8a9b431485a84eb219514561fd845f0012000428a823d12b223a42a682590c8a00b4862454d88be000400488e90a6f008c72a4515805a037c0c085150fe2431437290ce8a2b06043f885148a2f1f6c91b8a2f1182053a28ad0c5216a138c249849923fa14c41a188ef096e1be485290cd1996110c348838d077a35b21fdc45f001203cc000914722ee00b41a190c707f6008c5b78e568a0f035c5e48ae10b66141c286888d16fd144e01881bc88030764200450599e60ccc6699237243d12b61ca84ac8823149c20844dd8a4e08f2236c28d2145118e0c0887c88bf0004229c009014e1046015823c87f714148a3435b92ee171a190c41d02850a4e340814284fb07ec20e85b081e7000401580f282871f3c9189205090e0e1208bc4830916484a079c001005a03cc2e988ef01e609f40048001022e174c5d981430126435409d8da7004639840ec84528277107403782930f120fdc09d429385264a4a0a1d0c522f6008c5b78e54822f03cc13e80010126174c5d9844f022e42dc169915681e700040168321028603cc004800106b6024c20883fa88a705fc2614411845235a437280af2162193c85743fb87f644c21add0a501260fec6bf82d322250c86000802d0642050c079800101260d6c18a822907f60f360118e6e86b70d6c1fd90e886b708e41ce8d7284531074114806e8643050c079800900020c841ad83cd07f724345d989810bbe188437c90890b0e081c33884350cb50f361e682a71b390f361698b6f004634221adcd6d054f03a4006c17f0019050e000802d028506a69498c410a9a01ee41f8395099247b403d4143864203cc13e911d04fa43540a191a91b4a06a40bf91ab0c9e46b4118818904b220e20d4c39d02fe30bc1398b1904f629220a1c2d31b4903ce1538219000200b41538321035209f488e85e3000209f4004823d01e618842228c8b25321824231865b0ece050a079cda521aa03cc16980231cc10a9e190800903520004153802d06b635f485182d3220a0dac883864f0dca44221adc35b176617d46c792150c9e1b948b4435b815e45941e6802306b50f366b590bf0c9e1b94860435b862a0b4c68342a784fa45520a1c207211103ce0bf814301e60a9a190c09300010c561e68c2b054d0b4e0fd84dc8353002413e81a8858b20c45c189eb22fd06a68bc82192291024e06b83d7211206a40498018854f2b3441e8847246e1e2c90f427d801206f6053823c823313241ca807a822f23bc6c5411591de434a05dc1811922434c8728aad0c3502ae06b811681170fbc1e0827f062a2b8203dcae114be4c72000c07b0012000411e895925d6096413d808b18ea3c4a045c009000208f4975827b12b209644748c75233e0024000823d12b20964975827b18ea460c385808b023202ac8af81152379022e0048001047a00c44ac825925d609ec63a90de80f701ec0048001047a23a405d881d01163c240048001047a4bac13d895904b23c844c48321176e043e1ca86d91a41022e08780bb0012000411e88e91e120024000823d103a00243108b150bea3bbc76f8f212532242434280670116126c667893e821f02ec0878009000208f478e895904b219140128dd6821f0024000823d00623b3205dc009000208f4975827b11d20b94018870b021e046405d90d50556319c0de90eb21da04f626685be825724bc3428b2681770b9401890d5114e02ea08cc41f05a5043e0048001047a4bac13d895911d20b9401885f50256188408c90d522aa4a64484806717961d8408791ac82330004004823d25d60b94095827b0bea0464155813d022b4a6408a8066827b04548b341198012000409e823c803b0e6423680910a6e046400e8738827b18842ef895925d60b9401890bb12122f2c3b0835b064235cc01285128257002411e82e5114e002411e803125d609ec474870b0256435405591a882574bac13d82e50e160aac05d80ab239a045634091f281774bac13d803121d243b491f8685248902ae21182d280f7002477e8009000208f4975827b12b2096401883212192213c3ed923702a2076472c85b71b3500762b980bb016500568a99299234100060048163003a0054055813d000204540d8827d00f6037c057817f0dca1be4380812b096a124c26482d91e2504ae000837b1dba0f547718ee50746194203dc17f00020dec06f835d073a0f5411c807b0f6e26e203dc70b01da03bc5018a110e5e285c095807a84fb3bec2548ed9188a0b6208ac13d0156005400e800918d2037c057827d1dc61e34372811484fb104478f4239883a1a4a09ec01d01be1edc48680ab002a04f411c8d20827b037c3db82c51a4103864c7926115ed02ae00a801d001202ac09e827d02fe138c24980df23fa) (q (ReplayFast.packedGroup 6 0x47f42498519093215a428b853d07ce14c420a838d0c3a02441d983bd1a2d145e3db825d0c11141e33e8506800b00142de84d28177040481640058b7a0ddc23d84eb000a16fc30580310ac6145c2e2818b065a02ec4d890f28c170f7412e45bf89d600141bb85bd0c16158c2df8517a072410428b8fe48b7f17140c5832d06524392002c3770b7a13ac2df861b0b6e001230dc3dd0c0b00c412e45bf86ee13ac2df860b000b181433e818b065a3f840028fe68b7f0ddc2de84eb0c1616de2db827b04ae47f447692628b6f16dc33e87cf23e60abc8f68181247e43822dbc5b70b7e08ec34191c88c170f7401887b70c13138c8fe849325a6033c1d04605a07e3f8c2fec32d0389171633f91cb047643ea2dfd1f3055e060487145bd87ba214a2b1d1dd21ee475c0fc84230e3a0edc2b1871f0f162c0a2dbd0f921e216c63418a7c8afb15e487c867d21f515e6341867f21ed15ae22f91d30cfa475222fc68308bd001621180048ac7108c423889f192e17021bbc15706ed0a3e141828f076a005c1838be88a8b224444e86030d7a18fa28bc67f10c1141e3418f2c88bf19fc8e8437786ee13ac271858f23fa173422f87b7018a124c28c80ad08520954163904d1d72477c848445f8a8a48a417292eb0f021cea1bbcb4f06ed1116249828710ce12ac38487130af50dde22b8563088a145c1bb8506888b115c1ee84e30b1e47f424985e90a321264222825d08bd11168fe85630a7a00c4222456388ae14dc2abc4d30a2d15360fe85628a6f138c249849923fa146429844d3896e219c26986b3185e09cc52844458b1e17a4271849323fa15a428c8b4f246233cc20a8947071a187404883b3088914c61df9230888b3ac422290428a2f145c84e8683213d145e33f867d214114567e986831fa1141e832868320c513d61fe8333241e28043a08362895b07d4173435b87fa0d6a22fc3332462483c20a838d072a0d9422f8eb087d348b44a386f10d061d5c1c384f509920fa4906445f93a6417a22bc5e30b1d040608081fd09922e044264445a0ca418c5d8905e88870ff4519435f8d0a0d7a219c685196510b604f842c857f052415f40b58c1602d20d9c1b308ad0aee0928ace832f065c15d44258dae17f2200c40306f10fee10487e087b716ec4cd43b5a55e44ca1d0c58d0f1d0d5e23d8356842b17c410a429d8bc60a721aac8810dc90bd62ec8f3e858b1aec45e42b18bda0ed2006c149001909f614a89dc80b3178c02c895316ce0d3c38242238a561a0c4e941018846040450f8ae2831f14ac168894482af17c4642411594ea076407e410181aa16f45d840f58cfa40fa079c1fd109903ae7f98ae31fed03962118bbe81c31a0481e40b9805a37ea059d23f031e088a00ad01b001b0394000801506f60034059840101c20024474800d0952060437280f30002058c05780231c7e39045f8864f072a166468240b3802a039400684a900020dec05980b901c3008c21288ee817300b40118e20816700340c0800911d21b94000802d01e600e40ab87890f3a038463380af121a047c05984b5092602e465084c904b20b646bb8c471af102ce0c08163216242bc05981011ad102ce0c082d907462e8426483f3001d003600488e90dca03cc00080eb001a02cc0118e3901ea23ba059c03903b2319c057890d023e045425a8493016602fc01d4115a25a44ac029c67d0a09003600488e901d61b941bd80f300020d740068315015e008c7358e6d0c9e19f4686834502f6141a006c00901e6000400680231cad0036079800911d21b948c4835d01d60dec00081630072076463380af121a1be408f870100a606c46cc83d502fe00341ce8c730f122854363838280a70d742838599194205ec1ca805281d7000401680f321bd039600a81150002117c07280eb05ea06040c480231cbd03ae000845f01e64684221845f01e6000401690d301d606260ec84c281d7117c079800106f605ec15f80eb223600ac58591a5005a434c282867d00a2468a075c03906ba141a072c45f083a06240c082f503f61dc413e80e505621f8c3ef87790cca1e249128cd3128e0e0494983e7038618fc1d085570afa0b1c36488a719aa03aa0c4c45f01e60004221845f01e600040168b6f21a5045600a845f0002002408a917b0a6e117c079800922ee0604000802d218a25d40ec87d31526062413d917f04a609641398c4722f9045622f80f3001245dc0c08001005a0d548624015858a045400a83db0b1e17a400084e30926051c1fd83cd062a44c21fdc4e30926051c24c858f0bd247f401690ad07f6008c71643fb8a322cda1edc8e901e6000400481630dca0f6c1fd8181080202bc0118e4f1ca2193c5f888a51a0d0fee079915e87b70fec000410181ae12b42cc4015822a0bd41ed845f01e6000400a8401004639840809298802b0a3400a91a50866110e0118e5c8867141433e891e87b7117c8aa4115822a06041aa83da828f47f429884e30866051a1edc3db022a0b14079800107f600b40c080af121a008c2228e2f051a138c37c8e31088628245f8444583022434057802d051a138c1a191fd0df2124c4778519088612641c68b37072a42c45f890ae87f700b485d43db822a060417a835583f6193413d851702c90bd6000802d08be435208ac2c508be03cc000802d022a0f6c1fd80f30002) (ReplayFast.packedGroup 6 0xe84969414780560002099d2d30266182205cc001005a000427188310432104c249849912fe02e440c814705a600341549011202a40341c5901285a7138c2098147017225fc0008819087241f483d867d00460aa470985051f89051e2718413087202e4823800d05523f6205cc2a9028e25fc27184930932125c28c82190002206441880b905a600340118b371c0e380c70481fb1c16147433e835685a7138c00084930932125c28c8439103214dc59b82d30cfa008c70e42d389c610e400080231c3502e60a3897f00022064169800d1fca3f8c33e86a9004602e2169c14712fe138c21c881920a6414433e8536828f138c00088311032086421c84930932051c4bf82a905a600347f78ff31fea3f547fb838b8de207ec33e869b06af230490142d39f82418c83090430cfa14140118e0e83bb1a0c8a0419f8f1a341207ac68301e905763f18a0c824f29cc2cd8392819f067c0ae407d87fa1ed2000c2a90001018629784ce800b1a0c29e40019462018403e800110323aaa000c1dd0716000404f8061000a01f406785ed09c2049c1ab85390889033e216809f1e4e3b4c16980cf1a4d0e2e5a7806100fa055c75f407d80020184216809f06f61aec1c5839f00fa002475683bf08ee00d43ab81631d3207340fd8457939239fc07787f687170004030807d071611dc0ee845688ef4c8400044578d06027c22b8e8f1d9e062c3c580290b4207646ec44578d0633cc6698457176a1c5c236c0291b8d115e341878d1a2a138c8fe86690a321644765438b80c20014000807d0716077476a438b813e3ca41698d290052138c6ef866903b221ec78d407d800201840028035006601f404f838b02ae3aea1c5c38b08ae251428c84970992291413d825304ae318475c4457858e0b4412b8e8104f6482421c438b9d5e17c421c87e718dd01f60ab8ec080c30004019800100fa0e2c0308457085a2d3c23681dd1fc911b62758f44871b2d3c7f2436f969e4102030c457071601f4000842d06f601840ee926306de09ec6db40618002027c216838b08ae002435d83bf02c607fc3ab84e323fa077406281cd164a27241f884a1152e0e3403084771259115e03e80010716002421684e303ba03142498fe7015a30a2216d3210f6d0e2e03e815707162d3c7e8438b800201f40ab838b077700cc798438b80fa000420981571fa6027c7e687570d0647f40ee85191f7e07f43e2407d88ae01f21abc3570bc6138409384930a5e10b41c592c3077501f60ee80012642158c03e846d0f6e134c11d8b4f1f4e13ae93182d11841134e03e84eb169e134c2bc446d80fa158c0ab8005000211b42b48b4f0002027c7ad909905a207f42ab92028ad32d3c829446d8a86049c84a407d8ac601f40ab8005000215a4236823b169e472a2b4c56302ae00145a790a08ac707742b185690d062f6400093210ac615a4341800102ae027c0c5878b0b623d5c2d081d9005238622d8c1fd06323d522b4c6bb0002027c00285630ad2134c2db456980fa055c0028001013e426c27191fd0926126401483f11c3e0e340ec8395167a4cec1b24563800200140ab807d08da1a0c275c07d0002138c8fe849309324c2c1ca83f1071911b604f90e721ea415427189f7092600cc24c87b71286033c6bd43bf94e61d343b4407d82ae01f40ee837b08da2d3c1df446d88da42c21dfd063047644b203ec157000a000403e81dd806a000203ec09f15760774341807d0316480c19682d126423d2a03ed04300fa42a20eed0b320ca08ec897400588260006275800509c62d3c8fe84390a3200048088e9f1fd640547e281dd202e1a0c4a28a1f14f9077600284e308723f14429900d0926126474f81ff1286352c47481dc8003138c21c8005169e214c000919520f246140068181232e1a0c1a24001a3fa1464271843910a62d3c00283bf1e06000475a8f051df61a0c2c843bf89c6124c24c8439000a2d3c429856311d200c450c85690b620efc83e91890476433a2d8d07f231608ec86843bf8d060efc1734569a0ae443c11d90a48ac7138c21c8b4f000a1edc2b1907d001a18222b1c7b724c609ec2718493093210e400285630ad21e1c1c6839506ca208441291ed046648fc83f4569800a214c27184390f6e498c13d856309261264006907503ba003427180051abe219c348907a8ac7415c00685b1223114f633e919a8a634aa4171856c87770eec25040019d6a000474f451f965e2f9467492ce8a2f10540aa45079fba18646a243b382f60aba1bbc5071e5e19fc795434382be2d840b0400585520012026c3b91006232c239804d25dd0aa61a18c4a84eb44fc33f914283c7078c58740b384ea276a002c377000a003405988e90f6e138c10c8a3124c6124c7518e9b04f6126454e81dd1a2502ce2758377000a003447487b70166145c1d940b3800a23a43db83dd06ee22cc006847b06f6108c30f80b30f62498c28c827b055102ce314800705c609ec01380b28a2f0034271858f24c6124c945827b09322a740678d52877b108c4f343b394623fca002cb4f000a13ac2de83b31d563a9c7568ea30d06138c8fe84930a3212644a282c704aa096428e8ea9170e14c474d43b38b7a0014275837707663c9c2698f191e5e0f7479585170cfe00c428f8ed3058e47ea1d9c5bd000a134c1bb83dd0a0e33cc3c689f909c6))) (q (ReplayFast.packedGroup 6 0x207445381051fce14945484675948e3f6a338c41d099a112c40389ef1fcd19be6318fe48cd30e947f2844b014e3f9c5268f328ccb0b1c8fb465f9d564cf475440dd81ba291c328c5b106f604ea2c0c41d07ce20fc8f689cf143e47921d7cc2910c60ebc54a413b98d2018206ec58101fe04ec06e901a8c9b055400a902289230dec13ec295074a035c13e931d121e1a9a1e3c4c90111037606e85bf0056121c6318fd109223aaa06ec5bf06f6009401583a5052a037462884ef263904ee2c083c71a9a19347e38acb2032174c09d464f8cfe2e4a326cd4d083a0e948108a8b203e19f464285e50f4e4062322c2d110a116de1d285b6878f160407f83c70b7e00ac6319033090f229c40e82c70c8a273c29284870c97165c75646459d2e19147e943c7878e1602322c52523bd0f1e07f86450b7e48041d2841d149a00943258d571d560f1c705464b883a112c7568d59078e3832322c02b0b7f029c020458181fe402c07f856320261a042c0855701fe3f140158bd91d3d16061d29015099a155c1d290150056293474f9017084e07f44bd4563898a014413987c9124912460d489070ac50f1e0fe808100d21e94933882d107e25521e1cd4b0896355a06ac4cd01a9024660983c7078616ac04884a109be124207fc5bf074a40bc07f85bf06f60f7403085d318d200cc0d9802f0052160207fc5bf06f60f7403085d30bc22814634803303663efc7f08fdb0c3e00bc3e780ff1d31187e3408687207d160632285810c3d19162f08fcb01fe1fbc3b68a548b7f16fc2e988ef0066192c01785e5140a2d94326853d20661914192464da03a3cec8108ea10c12408a325c0330b7e174c4778b6506de14f4028864b00122632325d033180e00bc32280290c3d1916266842703fa25ec81a436fa03a3f1c79d90210012408c304836e8c3f3a5c2c487308b7f0f741bd85bf00c1186e37f89de8c17109c0ff897a8c13109c84145fb865a227c2e2c427123916fe2d883a50066014401785b70a7a16dc81986850b8e1e2475285bd884e4af22dbd01d1fb64084750901f245a4cf421381fd0f4a1e241c28ac300d516ce2138934867307d419c45b1a40223ba2c7c0a70b1d166e0c18c3e894f129c665459180622412255cb250956099405b40f1806a3efa030d00101e20184807458f80623cfa0d7c6830cfa405c057901280c33f2c030858f006a06bc29bc18b065a3f7a1c6d04105a23d120d7c0090d0e14dc34380090d0240fc61680351fcd01868128fcb0066018480d81af071a0bd4136438d835e00d45ec8fd505eb0e6c1c641af801206bc17a8537805e3ab217ac683005e1edc4938eaa84db00bc74d41af801200d40d7816d0f1220942a88c2900120bd47fc867f0d060b447fa8ff7171e09b42f38a8304f61a8c325825685eb3d1c33f86831e863d1417a8a82871b14dc49c41af80ba3f9c341838c80c306bc01a806103160cb42c7c02f1d490dbe0178ea080c300cc7ed836f1a8a00bc3db802901ae4a14030881286df188c0c183a303663f8c5f885c70666062c7f2878910e649b42f3891b070106be0048623035e317c01780f506de03d433f834d969e40f20d7d0230cfe1a0c80f865f204103c67e580f1069a3fec80881af0aaf029c7c941af8aae40340d78d4b0ac615a60158e9e8ac716641ca83d2835f0e8c83984eb0fc63a7c3c48cd115be06bc80a453d814e3d021a6c03311fe03c20d7c4c90532234a078cfcb01e2406c29e90110aae23a480b834d0d0606ba2abc0311fb114f601980f181e2403a297c355202a2fc465c9012835f0d5480a40f19f9603c40d78ffc8a1719fc80241af9e6e400c0d783ed89c2401a0d7c00920121a0c6798cd30e2e00d47eb40f19f9603c479d901d0012408c80c802f1d4200d47ed82d1084e01bc3c489ed070217ec51740f19f960024078802f035e3a9c7a0903b006a317c7f0903703f20b4445141af805e002429780f1005206bc25a92850b5614e41f683c906e506be01780f1001200d40d789f71d5a35642138a4e835f00d425a928509260fb426484e500c20dcc05f839504ae2d8c1638eab07d63f92078c009005e1edc0d78ff31d4e409c81d839b01e22d3c4098af5207103c68138ff31aa6060c01a80f112163f820d7c0090a5e002428581af1ff23ab41cd83d2835f142c01a81af1e6a3a6c7ea8b4f084e0b4407541af835e269a285c00903620f542858ead09d63562285c009169e0efc2858d571a261a0c21393271a8d14de930930a8a5f40b4751842703fe0b9c5a7902a835f00240bd803523f206bc1a0834905d2095c13d81690fc61e243e18ea48a170e8c0c18a170a1640ec81c86831e2a1f3a285c4e309d7109c0ff8a4e89c73ab43ab8eaa89c3139457244d39fa63f4428a930b0932124c24a84c90a321e0c52244cf8062006a23bc0251c81111605383a088730ff4574413387fa17c4099404f83b20ff4027442d877201c45f0441380020dec4328041132d0e8643280410d890e7e2f48e8e871700ac045435787fa044a169c41507cd0aa60ec8cfa843307640e041e99f96176484940b9831621f43c5817b0171028628585b30141051e7ef800d21dd04ce4ea897702f61fd405cd221193d0006000802f000200ac099858f0bc6138c249849701720862099c4e3092e124c05c800103d2051c099421984ba) (q (ReplayFast.packedGroup 6 0x2242f28e9b09923a8c1cd8b2d0f1232e432f40bb86f601bc1ee80930422107405080bb039a0d5444383bf01aa03340fe8101152e0ebc7e840d59fa603545dd8580819b3aac0d78e968177024c037841d0142037406680ff190a0a542f28257058e03ac3718ea3017640aa075cff901d63a6a07fc4e5055a2c4414f832b01fd03361bd83dd042210741aa8887190a0a544fe83bf0bca095c05683d5058e33e426491f71d36344c271839d1619024e02e806f014207cc1a68195057608a406683fd252620f4907840f01263f2215dc3dd06aa107415d4195852a00ac0ca434d814207cc0378229069a08e46a1434d990a1794011834c84730e7411c434d883a2ae43768e02857700ac10582291fa60a6c7e841f380de028406e81f285371d5c341852b0c8907ce1ee83551fee221c24c82291f82168c64289fd1fea179412c851d1fdd06be20e81fb0b022eec4bd406f814201bc0d781f31d3e0a6c80b88e90f6e06a47e2894b0b2d0a6e1aa9015053617ec16388951f8907ce0d7806f01420dec1aa9015005607cc7e280610b06024c07a901706b247ea0f9c295032b065415d92af211106be03780a1005e00cc27087b703e60efc0d782bb039a0ec41dd858306b20d320f9c4e106de0a5462841af8f6e3ab40d4894b01a906a614a808904ae132433240c189ca0ab409b884b053d01be0f980c11a960e7405081af1f8a0d5480a806f0f122b042648cb90926404c24c81a8835f07cc0608d4b073a02841aa8c85052a40542f28257201a0b1c0d7852f06730ce490143eb89924842060c1f301421384017838d06de03021ddc1fb0f6e1d5c2fd845687633cc474b86091fa10dbe00486270a8217e459a8e9709921484149cc1123ed030605084e1005e0e34060829306de0d640fd81c30fde1e2c8f691e504f630bc0e2834d869a193c75542939fa63ab48208c2d01ea0a4a060c543092e030426482c723ee3a921c6c29513fa00cc3db80c3015a098415d436f9a860e7426942ff85fe0ba21acc2c705a20e3412b8f310d0609ec55842bb852a27f412b81f104ca0aec174429b884e2b8a149cd591d5a0e7421386f683e703747f580a101ba07cc2708ff70d0619f47fc826d815e3fd20f9c0dd014213847fb81f31f8200247fc85fb04d907ce14a8257058e2e4c13640a1814203740f9901d05261a043429037186640e2149c0a71e823fcc21c80251c0d07ce05082928333008c700418f80120eea06ac64b1fa5033674b80231bf1028606680a11fb6035479d818f1f8e07ec0cc900b083a19320cccfc701ae00bc1b788c51d4213242cb418f81423f6c06a8f3b019a0a541d2902103e6402c0c7902304ae07c495782c703324ae40fa92030cfa30bc80f41f3852a0284617802f0b6d06a633e930a81ab02847ed80dd1fda033406a81a91f8e00ac75080251c022f4c5f541a9852a0e945268a6d2042408c80c86830736171c43087891d420d6459640d5814200cc80540a181aa028426080dd1faa19bc118881d04e63f9c7f1861f0e95028606a83dd0b7e037406680d501420a6c015848703e606a41fe80251c1616746e441f39d2e3f440f9802507fa37e214dc4111d36121c33440a187ba16fc14a83a506f6035c015931d18a2243c27786a70f7e16ec46380a0833b035c536819d0b3e0a6c27d801881ab033406e83b11fd63f642b48fc501aa0a6445382c707d63a7c47f829918a9035647f85691f8a405426685971d3e0dec030812d0126314480b827b01aa41648f24569852a0e9453690150c6640321d8c0cd07620a64453802f05950ec606e80cd0762029c2b480331e8a3cc426680091e8e00bc3058e7e8ad30a5453680331e7a0e6c2b443c38d0e1a1482043b1814e00cc79a40ff843a0662066c0dd019a3f847f9901d076214f46a980ff1f9a0f0c81c881d046240ec13986870a4a222481b43c3946a40dc616802b1d4d0ec60668293a03a14f40199010819b03740668fd51a8a0e747ed83b1083a029c47d8f33105220b490789f914760f9c620852507fa1a2c7f340cd87620f7433a829300820f0c0668295014e30bc2db43c387ba01041e183dd0082107447d80a70f1201bc7e340cd8786029c06643c3814e3532149c675076200ac1e186911a9a344c6a1841d185a0a4c6aa469180560f0c1ce8c4107fa1a440128e008d23107447d882d13f20f9c414920f073a31041fe8a3b0a4a1a2c7e9903f185a3ab2345c959004a49fa1e1c3dd074a29343458d4d07863562345c41d073a23ec414882d241e27e44a383e70d16408c7508bb120411a2e7598a3b0a4a40b4223903e8ceb0ec41ee80dd1fda16fc06e83b10cea3f040158e9b1fda107461682931fe919a67e086690b2d19d606e83b100563a6c0fe841d074a293433a8ff888233f047f68411103a229c7fc82c70a4a273a208cfed083a0f7434586690822486a1d8c3b1120903361ce8295074a30bc810901f267a1e243ce838309920a540448cf902620334007817b13fa2ff415e81f1002d15a61d289891e890ec606e80331fd6402c6a5839d0ad2109c1d8468b9f823fe40fd86758cd225ec7fb4671964e23ea334cfed099a3fda082c41f1709037606e902e81ff00ac52683a51d4e40ec4f0903881bb03fc06e8fd90cea03fc2df80ff01ba3f6420e837b0056084474c86691f7e07340ff86711fca) (ReplayFast.packedGroup 6 0x58c321913b222e450c85884230a4a07f40538a8d0742076423b46438be2058c342864f0ca218448568643014e07648f183a08ca317c41b890b28c9f0dc485246358c6a0a74326c0a7003518de1d28637043d192e0538645804a0e8231bc05906fe06dc1008635a24a447c88691230d06274c0188af88403058c14e8444836f17c459c829d052a4804100828b17ca463c0db40598c6a01642f88035215618dc61146438be2308a31bc1d9005238ea31ac035043d17be0538f7e843f17c410f8b39052a1ddc468440787f6095a1dad1ad076a1a0c8d743b5831633ec92b91a11566369a1bfc29b076a055c1bf9155190a17bc44a8a4d058e08f4203852723be4592203c4070d0a453a1bfc37f103642da1dac3b5013e00cc8aa8609814e3e22302ca5d2405170e05390fe876b170c1da860502ae440a302c1b9006606ca1dac5c302ae32142f78029147a0ed48ab915922b619f467d43b5876a17ee36f89a08b8700cc01a81570b8516ee05390d48ae71d842b984948903209c24045b996260d922dbc82710660e6c321838280e7198c03945a389be18da2cfc1d91cb116762ca90d48a73076429c4597883e050a2c0c0251bbd15ce3d5857315ad15a643389a90211150e54c88bb156514e621381fd169a2cf2297c3a30ef90fae13083eb0bf114a62e588ee8a3f02845de839b1a3d13ee0b1823d10ca3e4c10580410bd611f42088e8f13c23eda277c41f1255134e59e8ca7176112ce0138dda880f2e4c8a5440187fa440a1f4c1b91a7621c467d43df86922c3a04ac90d0b0e025413f43bf80463962028c157005a014207fc8912419014614d805121aa014407f889513fa0b1c12c81d7004616521dac6850d0245c21d8c9fd058e09641d84051853601421afc6850db90a3e863860d1ad9014602883bf051e058c5268400851f0e941df835f00a243b43428627074a4abc199923707be0ed414781f10b710f7e10286ce877f0d7c1df80508673062c92b889513fa0b1c12c8338877f0efc1d2870b02c6029c53443bf912a27f416382590d0a0ec60c5925706730ce40a7437f949a06f21afd0010643037414dc5eb1909038634280e084fb4cf4444882502860f7c5bb42158642054e244848b2435049e0ec8e68817336b453691a681471a148a14051805609f40518023042a00bc1af802d02c610441d2805121ba435c8628e2721b627cc29580b921b20aac163840681731ed444187cf07fa22e444290a707d2113c86940518be20e9409382cd06fe0b440a9829b026602e433f80508537398414d8e6480a30ec414d911f00a246c21d8d12300a246da1bfc4b32376399c8928051058a02e21afc163005609f40178411059a028c10a85f12046407480583a5005a049c810829b1fb5028e016835f02c600ac13e802f0822194c1d280a306fe42dc86b90c513e606ba1bfc0a300460b441d2837f22ae391c3fe84ef22b50dfe16883a502a60ec41bf82188763398422b8e6486ff1fd43c59225039207148d94153874a395450d8b9e81470e948ae90dd236a46048dd8023083a399c0a989250556449416383fd0145054e16286df02a50d7e13e865301fd09f6015802f077e00ac0178163088a09f4017802b02c60dfc0538f9300822194292835f08f90dfe017802b09a509f60ab802d074a00ac01784fb014e058c7c9804110ca0dfc1d087850bd6287413e83b089f700ac01780a7008221942f58f4089df08643f9894089c7058c22244d3814e13060208fb68967437473381332301121e1d18185087d101e86b894521b503fe07f8ffc853714ac1688757053629c420a863503ea101c5bd8679193d115e20e829a8823010437988648803029c1bfc04106fe21921dfc5eb0777029c43243b18082006c69d810b1f450ebe536917687331b7c0a84371852a05e40bb81f502f622d21b7c0a70f090d660538f8e869b14a41688a70867b1a1434391748657469434191a6864f36b43418daa86230b14607867f23750c0e342868723b50aee73286831ccd0ab633e9004853f0b9c490930a853b0b8444a428d853a0a32114c78b0631087e2f882950a3e2ce202ccb4306220dc4629839900b1073e486811f064d037606e902e832b00b4314833d06920c0c183821f052e2fa20b3cc6904b903b66348604818b0b8c00384e105220314290848f041d037607f806f01da00b401a80dd004e0dec10880070062082c3db842905c618a4270816717d103b61bd819507ba0a7c108841d045203fc03784e1077e00c43db820b039e072441f9205101203b447d82ad116e13244098d131a8617146ab42ad8112132445b40ed8392210c467852b083a3fdc3ab894101da27920e7d041197203d43aa4195855a0a7c0ca901701ba3a7c7e281ff01fe13840e742ad84520a7c07f81951fd6405c06e82ad09c24052156c683264e2ea4806429f805a01ba114c0ff148e194407f41f387364c2c61584e6839f0b9c80a41af8a56139a068c5d7096603445c385ab080214e452d40ffa05e406c03780ff032b00d403740ff806216fa06ec41d084e3a7a037c06f205d033619683b71066073a05dc67d1fc502861ce8bbc80df01bc7ef409387fa253a037c37b00de0f740498211083a028406e80bb11d2082c3db8229019a073474b81fd01d7270c06ac0ef01da477a066c8e90f6e0f741aa8c850352))))) (q (q (q (ReplayFast.packedGroup 6 0xe94090819d01ca0dfc8674121874a0a6c0ce8309078e0ec402c80e5033a0c2409083c702c617c409980a7074211142928295167205dc0fa802502f639e42358356888b009473e43c781ca058c1e38c5d08890f1e072819d0612048414d816302ae45b444a8a4d058e0e8429391de82430a6c0904309833a03940ab8358833b0c24095829b061213341e3868501ca016465f898912720e748c2819d0acd0e16072838486af1f5c3fa814f15d6070a184c29b0d0a016407281630612111c05383a102ae05e48a5916f06ae0094726444781ca293427143c7840203941bf4121861208041d2812087630e948b6861122e90d661d2914e861303940b18685190a17c41ac90b5217a0c2430883a1149a430a1acc68500620d62165c18b04ae495c14542018402039614d80e505963c22144c28903150b2e072805907620b2c1e3432f998e31bc2f28257234e0b1c19787c285970a54642889507d217948d080291cc20b2c0ec854285970b2c6d343c7876203941e38058873327cc1cc932714da434a1e3c03521ae32144fe85e504b2434c3e18829246e05441dac0290b390ec6072837182ae45521acc18b24ae0a5412b89fd05170a2c367432f93b22952166cda714da468210ec3a51e5d039614d80e4836f1a1c5d491ca81cb0e940728059036e0874019873f00661a14053850508d9087601a80330e8906de01981b707d2029c7da8295190a133461785e51f66337c7d141d7814e3da20dbc03500660a5464285e5014e3db47b2839b185e169c7b540e5874a03940db85f1006a075a072c0e502ae0cf410e916d052a0b3417cc257058e2e4a166d0c1053a0d6210ec0e502ae0cf419c821c85530ec412b42898512480a10ed2f904390a2692b883a843b055c02c8295190a17941298259006a42fc51f90b883af2ce414a92cf0f8e095a072c0e503ae055c8b441d780661a1405381571f1605e652e8b9281cb00d43138033014e0392090c157218103967b0920105f1016614d80590242039476d828906f608441d28179224a448c88f910d083e075c14e83c683af447c89191250eae44347ba8af9059a0cba0bcd11f052a0fa400390a681cb0a24090805901ca0ed476c817905363b820bcc44b014e3b9c5268e8481cb0e9402c82890242087415481d70062028c1b885eb052a05e40bb81f502f6111c4f080e52149111e2cb911883af01640908289043a028c0eb83718b2e445a0ebc1d72226278489e421d8536206c526821c8513048402c828906e23b6a1e3ccc7214d0dc61b8829b223d0dc601a83e9214d0a26090828906e10ed61d28ee486e300cc65e4289853604841448058857b141471e4289806a00cc10ec0a71ebe0fa47bd41d7964e16f2051c6870145048602c8491024105be6d6867f1b51048614d812100b20af40eb83b502de347477c8ec9074a3c44787868302163c1c2f2837082df0e940b741858cfe47a20b7c3b5088e05bc8bd8da7236a46cc341810b2342179414a8289258a08742a383c716e505be21381fd02de36ac8dd917f02aa13ec0128e65010214e20b7c37b04222ea40fe842705ce18146d69181234e0a54365818518de29ec0b789fe888f435c213839887d307f42138895058e2b121dacf0902c6293444a8411058e45e420f90d5235207f48ef80ef10f1075e09081d71e110e6686e90db052a0e6425692c4873343746b790db195e434a0ebc05902420af40eb8ba9005216741d283b513e60e620ebcf090c4e25ac44a89fd00520b1c12c859d03ae434c6b790d7084e1faa1ccc18b24ae00a44fe859d11510cbe45b8b4b09920cbc04442bd8242016401a82bd1e163be440d83a51e223c3c1199225039211da15ec3a5053a206c14a920113fa095c14586cf0fa61f5c91b9205244a0ccc4aa8a1a85170a541fd82bd05150486090849100b10c0e34386851e5d048614d8120842b3c4c6908f21090e3c7a090c3a50241054e343868121f1048602c81210606054c79382151e05054e8c8841f014e050c27d8a4d02a50e160538a4d09f50c0e1818685099a171c3c4877307090dd60fe893300d201ac31f88d90b160c6c450812886071a142668b73197e4632090c4d300b20c0c79083990bca174c5028375014e0fa409080331f69048665f85c703fa109c2648565024201aa1f4c0331ed90e660b180a711ca0dd42e38789239e109c1c091c1074636e21bac68723a90c0e181868509a61f44014858907310c0e2698059060626241ca84470ba6179414a8289126211c41ba4303990a00cc01480a702c61a141bd88710316262492b878b1802053459e83e9030a19220a9c1530605159e65f8d9c89a700d41bf805888ef0a7427d437f80620aa605384fa80b301640ab8eee845317ac10fc29502ee05e40bd81f501c906de019856681e7113c0db821e80b30a6c02c40e58d0e10ec9019237116101661d280f300b20dfc11482a922ba455c8a290b701ca456a154c33d0316171c91284770552058c85e85050c963932154c78b02c6184485a81fd05520c643228e4488ef430c8b7915105521d7c72980251f2108a602c9155040203ce02c837f22d200d401980f322ba455c85b8f85038a07f411440f3867a17ec0148a4a80b30e9402c863706fe113c31a8477224a447c8869123214e134c07981d915f2009471b447786fe016431b844f0c6a) (q (ReplayFast.packedGroup 6 0x3a7c06a802509ea3722072c03301ab013c19240b9809e022406e80f31d39022602780dd02ae3ff480380a71e6e013c06e90030d0a0a740bc8fd680d719fc779404f809e2d3c14d804f011223a4145806b017200cc07280d51e060c5408140d5852a095c16380d5062a0a24341858081ab035414440e581ca00040548338820700946ee40e59db23b9477381711dc102e6027806b011223a4019800101ca040c14e84c91d9e02e459f8ec681cb0a7476240a99dea1a0c77b4089809e01ac04487b7052a2b7412b81f101521b3c91b833319720dda044c29b009e01ac14587b7024204a409980e5033a3c747908ba9240227f444a8089043e3c4c5098a77091e07cc357867d1e3d06767818ba9240227f444a8089043e284c163848f0e520a24357867d1e01039676c8ee51dc22ea490089fd112a022410f8a13091e146439484e70d5e0392099c0011ddd04a602787b703390486035881b1d99039633e8ee281ab3c0c3418f0481733b4c3418ed480d70a6c035409ba33219fc8ce406b81aa013c04d80df11d202e45a7810300661324035829504ae0b1c072889b105220b491b8cd31076070a072cba9230a46548cb8b63073616c4889406b83fa109c49991f712460b1c41682550f4a334c4a3825900d201ac59e863f08ca08d42c5831b025207641ba87cb0c1a1eb205cc04f169e013c06a809b11d200cc14e8103099202e407290f3134a43d2081c29504ae125c081808881730354491882d128e20a491b8789240a109c027809b11d200cc14e8ba90f9e0a2c05c86cf03ea18fc07289b30dda1c6487340e581ca433a05cd0b1046642ca04dc04f169e026a054c31f07f60ba204dc04f0f6e035409080b909f6026c0d481328137035405c81210372013c3db92af07d22ea414a89fd01122b7406184d703e213242d88017043e14640ea80a9006e026c0db82010d9e08dc02d83f715aa46320dbc9b32225055633e8104817304840dc80b88243013c3db80d50002048410884fb02aa0714099c08909920b14099808909920a540f88257175206dc100c7d324ae4814240889b230904ce88981332279071602780d50f6e0484000821109f6055414a808904ae07c42648923105248dc0dbc1c5253e1b3a0b8c6830ea905560aa881b17520a544fe808921c20964264860d18a235d20aac001084e05541ae8317175227f404482590992248c414882d246e1e940a786cf02f607d403580ef2436269c1474155884e0c5c2d890a502e2221a099c52b1365039686590d10d0632fa06ac29b009e00040998223009e083c099820101aa08740db80e507ba108c0fe815504162d3c18a8001004a3942107c13301aa03940278001053a083c2118222841f013c10e83dd0f6e082c495883d246e071614a8add080e1b3a099c0d501ca013c0008133038a45bc85e82950d060aa20e2c00108460a544fe825703e2096416381c50d9e07d418f82e705d2009416641c58faa495c66981c514aa430a099c0d5009e0004099916f052a27f414e8683059504ce14e80e501aa06dc02780010f6e0a5456e825707f61b3c3eb9257004e48940e28beb1ca5035602780e511d21edc107813304022d3c00083dd11d2082c957916d0a420352099c2970265083e0009165112a0b1c10791df0a32087e0b88494841f1aec0998001217504ce957852100020b8c099820f0fae146491285c122c906de02781b7043d088e5a7916c843b00045a79174836f013c000821d036e039402782230b6208a2166d0c3007a394a162cba904b9088e14e80e5036e0f74027800104160a2c111910a851716c402742298002428c080910a836f013c0db821f969e00042d89108836f013c00081b7043b16c488241b781ca013c1ee88e90d76206c10e92af0a42082c06ac0d5036d087600085b1214506de21181fd0a9a21e428c82c7092a095439b86ab0dad03960278001036e03941ac914b22a21a0c14a89fd02f2062c12b90b524ae00c414542018002154a0dbc04f11d21edc0009149033b09840b8c29519e904ce00384290a620b8c3148171036d048602780e5806a0e3205cc38d009f0484784829b009d016633f810a809f0e940728121033a02e4099805902c645fc8d991bb0402104414e90db009e00947324201839214ac41f84e7240a2ea43e1832a833b0a6c0ce41b79316074205cc29b026604840728059033a06dc20f80b9052a08048da86830ce24c9c16642018d760cbc1cc40b9826601640728121033a06dc20f8295053a13ec1009231017214ac8da4201985e0b1205cc41f0ce2274c993852b017106de35d917b14360a542138671264e0ebc6cb419d8266048440d90d507d246a20a1c28d22fd04ce1b88121826606740908059028606dc10e83a50a4a1a1c14a8889185e3caa0dbc29b08661a146218f28833b0e1409941438266048407281431e0a1a1c1bf8ec70a0a029c6e9802509f5050e09080e5052a0e9444a80071e060b1c7638685051104ce09080e5088e050c0998ef70a4a0a541d28ef504023b1436882291de104ce02c80e50242111c0a1819d026617c40b180a70742087c2c0419d81ca04842238059074a0c0c0a18163014e0e8414e8025087237320a1c1571dd104861d2812101ca0c2402c80a709f6107c759819d149a06dc0a14309874a0c24090819d01ca32141f48a888613) (ReplayFast.packedGroup 6 0x86e340868723a5083e5ec82018f1a34820f9c025038b06dc05381bd80823eaa0dbc5e9077506ce0538f66835714941f241a9814e3d920bcc01d02f2406a0d2c0a71d2902ce13782dd0165063e34f824e82770abc09d930482f3029c0158f3e827b027c86b413b84f6094204dc38900390016002809a825308f426040b38166152207ac2ef011103ce603831081e3157c04440ed81ba400a059c1a50165013e0a4804e80a3014404440e3800206aa05ac00101c5007600e8ea481230f741aa40758d0e1d2a00ec01d0122406a01bc4230e3900760448fcb00ea02d400e8c2d006e3f5a05ac0ed016a007412d8009055630bc13982e504f608f4817856101e23f62076c01d01da02d41558c2f05c209ec29e80a71e8e1a1c53e40f1a47e4a6c3af40ed803a02d4617813d04f61a1c6168a7d1fc103960d98025124902d62c7809f003a03d400e80b5013e03ca070c5d717c102d647f801d05ae0aac61782c704f602d4012828d07862e3c7ea84391bf502d613985d71092249426286b708161d4200ec0f1003900de0188b68803b01d400e900507563f5a00ec12901ca04a4004801d1fb20eac809401d8252039405a801d0112038401b81a902762f642378dfa81c304a400e8009051a00940708178803b02d404481b7003a00de34080ed1fea3824423848b159900760db8129253202d4004801d006e0e2c2ee401d825200240de8129031e0b94310834b0eca00720dbc1290012029c012823c82f308f4293923117b2108c7f040b582520024053823d0062009422780b5036e038404482e512b24bac46b827b038a172422c8178838b10b40bc41b78252002422785ed0c8e13b422e82b1089a0d442bd40b582520024053823d0062009422785e9016a0384216818fa5d609ec0bccbd90a0d02d605a84fe82af0b941a5412980ea40040ab8179206a187c3528423082a044c29281290352171c42b85e90726132424689bf07fa3fc2094c02702ae05e481a861f012214940948bd9031d06a67f984391c0d063e6478fd5166e37ea0bcc61f0b1e05e47f381f9189a313c0c58b052406490c93682eb0456213c18682a31022202c422417982ae163c0bc861f031e1a94089818b082a108c1fb926d1fc22c1c6a989e917de409a0c7c157031e05e2094c0a70251063e352811307ee187c0c5926d08761e6420a8b071aa210542f4835d07260e3c5a284e9072a12ec0318379030624020bcc0752001055e0ab861f0a6d055e01a900e8253009479f40cd9fae292c39840758122406c09480cd00ea0f7407a858f187a04f66168fe682670a6498e4075819a01d400480f5814e2afc11e4075819a0dec04480750266018409e80f51fb104f606e85df0a7d04ce1bd806101ba040e2ef862516a101d606680dd06f6022403a80610ba22a0c079407581ba179c066837b011201842e88a83006201d2079cc2d1fb10336048901b019a02240798fcf020604cc053881d1e6104ce09e8fd082073f14053818e81e70334044810301e203cc20f81330d023f8c07683b71066121444d413381ba18843b0841f001204ca09dcbd91fa904ce1a5923105ca1372081c0cd0012404c34080e517b23f62079c0e10b2d03c606680e58012144a066c09101120394066861f0316040c7ef40ed9f9e0cb47f140cd9f8e407c811867f01990396048859080eb029c03a40cd97b23f6a05dc27b049d02460668c5f000202240488fc3019a401405d8fd714ae270480340bb819a02ec0188007004e12d44868493017e2dfa05dc089019a02ec1ee8001027502ee04880012012401405d8fd70002024404480e51f8502ee07680cc812302ec1ee80cd0002022404880608177037405d8625019a022407880cd01ab12d494289a9092502ee04480cd169e037400080d501e62c5c03080b91fca04144eb80ba81e703cc0998fd881e7035405c80f28267055c08240f180022c5403040d59f7e3f144eb8132819b000480080cd011203540bc800901e105e65a78178833b204c06b8817089105e606a81791fee3fac082867d04d905e606680891fbe00c460d81051f8a1edc0bc40d5969e03520b8d26d09010356094808901ba0334000817100c217d42ef8fdf0c4a00c42e787b7120203742ef862516a2035401a81798142352c628827b177a21ac1574171820a15a406a41579fce1a0c7f2412981123f2a066c001011206e406680dd20063f0c10d83ed01ba00048018001025240240048ffb11d202bc5e9816d1e6e40142b28725129904a600085fd200e03941b09004824313fc31085e70a8209842b9863b0f5503360448b4f0199039633f8bd8819b000480080cd0c4203942ef8b51026604840ab80090251055e80a867d202504ce05c810502533f4433e8fce81cb0004030841f01723f043768fc8819b03342ef80e501ea188c5a880d50243062c081c32d1f9503d67e280f3a02a17f480b40e581723f2a066c00100c2107c05c8fc10a2a4c9c7e440b9883e0332044c089074a02e2044c5b10111035607a90410cfe40f2044c04f01aa0224750800106423a72044c3a501aa013c072829501e63ff404485e918dd03ce02780e5052a0e940008c851fd2401c2f59003185e401433e82f91fae00d40138ffb0d5237fa072c04f064103561d2847b01730a6c044c04f01ba022474e8ea11d561a1405c8e9b01ca))) (q (ReplayFast.packedGroup 6 0x174c01a825c827f394c33f8e4e80930e24024404da2ba19fc8ac4049809a00d4024404d8ac60132040c1a50101013609f8179009200b4026819b22f6020477c81ff13622bec0c08d9703ee45da0d2c6870d02466a0cdc04d0349020e24c84c9194211e4409404d83360124016813f02f201340798083043a0f3c11881ff0b5205ba026c13f03360124016817902c606ac0fb8027079e013401887cf0b8e272c2f9886523da489413d91af1256114411341ab835606043c68da7136234720d5c78d1b4634742e9844f23d2362a0cdc19b009200b409f8179041e03cc3438681051a0f3c0d591d91e5a13ac6e1420f833605e42fa8049005a058c1078027079e013411a421584f623c2107c179009204fc3c68031014e010469d419b809200b409f817902c6066c10a837b041e0f3c01885f30775083e10786870d024722107c37b044e1a94107421583360124016813f02f2087c10a8027009a089c3529162843f03cc343828d22c508561078525042a0a348af42158f1a36c468f851b1b65083e8e28f1b087a36d20cdc19b009106ae8b78ef722e63654340843c827f04fc8bc813f034b01240188556827f158c10f8215034a088c107804902f200b40d5802d0c4a062c679925724da27e4114818111e231dc13d81f5027d08a678384ef00623e5210fc179041e069410a822300920d7410f80f30cfe261494b421f857e058c0c58cf3055e495c4fc827b0062087c5158368843f3e54277802d1e0d08568d781a58446083c0248179034a085410f802d0d0e0dec0b1823500621a9420f862a842b087c01686a5083e08520d2c0490446087c0168031034a029c0958fbc8447158c114822322aa08ac024422982f2088c114915922ba362c33f878c845301240bc820f235e08a433f91aa84530afc2e3818b244a495c0a782590062104c49584150bd21894146839317ce2d14274876b0da901b603689fb18a1088e0248229041e05e4111821f04561a1c8af81630469088e1118048846b28a4478422b8bd2009c21642238c5e088a114c04904521a1c3408031014e3eea114c0490452029c0188d330bd22192114c78d02f1088e01880a704ce219210fc5e700620eea107c353009107de01683cb06620614121419b814e133a096c0411ed1049e4fd89ca814b3c341248f0e810746c433f91b480930e24024405983021a1c34a404980b243540248071814e17fa02cc059009205e42b1802f043e00bc10d8029024e375c2318f1280b301240bc856300b246bc8d5854b0cfe48dc0388da5005e02940fb4071876a2d0202cc52d0ac6086c017820e809301c402c8c89009205e40b1856301ca062c93690df191a43bc86a90bb21d6114413d80831ae6272c62883cf114e04c409686008107066c04140598ac601c40bc8059233e46ac8d781810cfe21f41178e5f03b7008c784405982f201c42b1821b00b2460c231822f1cb207160118efc80b3158c0bc804900e2016410d818b24da058c0e2846308a209ec0ed80230056029c6f741db879e272a0ebceef0046392a0e2d1c322be1a9420f8f130056029c7d0410b814e3ea202cc56300e201240bc810b233e36948aa91ab22f201648d7410b8ac6086c1999237038a042c8c184371b35042e10d8333246e075c352841f021636bc69089750046343a085c10b1e26008c0ed41d7a386042c6dd41c5a2be075c11780231ddd054e343868122e501c6024856300e2054a0c2c47304fd054e86a90c9038a039485d85c7244a1f3c90285d312aa3b32072c15321ba19fc86c407180e20cc41fb80e50056006c0539179235e01e48d540e580e206140248179035603940fbc59d160a3c22072c33107ee062c072878b1dfa167c57341f394963bbc5bc81d680e306140bc8071038a46bc8d58da51cbe19fc66141db866648dc5a080a7005621c20ebca4b1682363a0e2c02b0c9901c6024817900e205e410d820e830b0124011818483570f3c07941858ba606ac8bc91af235645540c28f088357029c012801a81cb171c91281ab22d62802040d1810cfe45f2038c071043a14d40b740718ba645e478491e922a9018e64881c48093012404f802f089e05e40728063010201c464881c502a6088c10e859d21ae07fc99841c58666490c91b81c5029a33b44d890e8838b38b40ff8dcc810300a4024406381ca0124017844f02f200a40318071805e0132031c1d7036d01262278179009201c486a8063005606ca031c0e5191201340a9818b24da0ccc91b87991922490c0b4831321be323487790c91d9a35cc71586a5022602040fb8b411d6e108420c806307fe002c0ed82a112c101c60248179089e0394038859d038a0ee40f98c8b03ae0ccc3989237234225d473041f383e6088c0c08ca50439088e8d1867f234d07ce1998b05246e1d8a0e2c2bf098501c602480e5089e05e40e2821b077201340158c8b0b7e0ccc91b8aa912ea029c6f8404d8772035c038804c838b01240bc844f01ca07140ebc28d01e507160db802b038906de093887710fa375a093cb05045e049a024c179089e039401181f3036e437486990d91d92060433f89b121ae1e340248d6e836f07cc01281b70b7e075a0dbc025036d07ce01180e5089e05e40f9821fa35e3c248cf91ab0cfe08ba10ecf0d0cfe3c42024c3b90bd22d1461d88e30882012425d8f730861) (q (ReplayFast.packedGroup 6 0x1920aec26f01c6312c6148c670bb2079468c867d1b260a1c2b0801708c2364410381f2817b00046b590bf196a19f457890c080ef0084021826f18ce23a4587805501ae00046c74055989617540218077004209bc129827b0002047c8af40219896176401e80bd04de319c4e382df02e2057410b8cb5122e47d40d184a5016215d402a84c70a1a008210bcd6f1852008c68e415d81c6312c137825304f6271c16f8c670bb21a040f28023196a245c14381d302b907966bb8c29004634920b8c0e31896175403b80bd04de094c13d89590292047c0b890d3185206ae0118f0682e31a0405389ae82bb0d7c5c8824c817b01dc62580e304de094c13d80bd023e312c1378c6701c6256458785d901ae369434080a71a79047e5068f390fc502f62ea85d9233e1a048df40778086312c2ec80e3007a02f400091070cfa0d548844043821a312c2ec80e3007a058c0fb821f00ee010c08f839b04de271c633898104a60b1c13d8171035602e40ae802303ca32d4114891683cb349433e8d26835709bc1bd85d50bb2172c2e48355026e008c65a834f23f2245c8fa84ab094a085c058849900aa008433d83d108d2196c415841f0ee904de3d18d78823f010c03b81f7189617542ec80e3023e02e40ae81370cfa008c78b413780463c6208fc5d5155e19f409b404380ee087c0fb890d189603b40d58c6711d2047c3a3849903aa28e426488230086125a0d5cc4b0baa176407181ab0cfa46fa0d5cc4b0baa47040aec35503ed04de1aa90e480ef312c2ec80e303ca01dc33e90cd04de30a40ae4077826e079410f81f7189609bc633898104a609ec0b881ab1852158403b80231e0501de633826f050e32d42308d9d00ee056a0d5c26f219e06ac6b6413783ee312c2ea85d90b9204dc07141e5843e07dc62585d901c6088c115867d03ca09bc63388e9048a367a115c21f01c6312c0fb822304de319c474825304f605c41aa82451b4108a60e981c1175a1fd2111c5d50bb2172409bc149133219f409b89c6843f00f4625824101c619f40fb803d06aa44d20fbc1f7189617640a4826f12b23eb40538994841f029c7b541f781c61a0433e8c1f235902f662585d901c600f447580bd0d02307c89f40bd807a038c62585d9138e0b7c1378c6711d6175489190a7050e30a42b08017115a447c10380bd03e71964123815a83cb0e6c0b886c10d9a2b020aec0231e01038e071815d036f00a40db85f883ab28b457b41b784de1b6c138419b83f22a920b8c171141905760ae87cf23da09bc129827b138e0b7c0b4817b02b60794844415d81c6312c2e3882503161e2c3e791ed121a23a4633811f0e8e1264137842904a609ec4e382c702d205ec0ad81d3038243240ae80ed06cd0576137825304f610a462585d5007a42a430c815d1ad104de8c486f909ca04dc2bd850f034d05b625b8cb080c71d9c031416787fa3034566415d84de2564633824481c7038c13789c7058e0b8c129818b0f1609ec0b390d481c7038c086c2e3138d038e0cd810d04de271c163816d04de094c13d8c4b0baa2564083803d21be05740718d7282bb057479c81a8833709bc4ac819b0c1106ae1438cb48337312c2ea826f12b2043408380a71f423eb41cd8c6d099a307c7d7418584de05b6129827b03160abc3c5817b19c6056a03bc17b00ed059e0e081d30766056a09ac26f04a609ec01e8163031649b408c809f157605aa08cd0a5065a3b62086c26f138e2564163826f04a609ec0c5803d055e05ec0ad81d30f16070426d40ed87fa03f2066c11917ed01de1cd85e70ec201dc13d928f0dce1324377860715ed01de0b480d30fb613244398076817b19641f0896480c704d439d403d807a003403188ef0bb600740168163007a003403188ef0bb631a400084b518be124c94280cd00c2007428c85c9099214a4076810d012a354405e82ad200d02f60b3867d017a40a20b3c0bd20550256942853b121a12d42498bc107920f6c04a40bd95be0e8c414882d106621cc4fc926d05a602f2086c4d5021903b6006800101ba03b48028fd70cfa401c3a18781130615b2086c1d5086a16bc25f8372819b00f4006806311de176c00e92850a7614642e484b509261324634890d0a5200040b18061005a062c3e79231246a49b49028885082a0fdc1b9839507920e0c7ff8d49019a02f407640cd803a008c066409b83f629aa031c03d0712018c229801480c700f4006809a807b0e2401e40498a16402201ec049007a23bc086802b00c5043601e804911de174c25a8493092a1634000810d02ce18740b683d90b6a26420b6c049096a1254249803d021a059c2c683c90ade32820b3c58d096a0dcc204895f09e6231c2a7410d807a012425a8493099223bc2e984950a32066c62f8001021a07dc440801d02ce00141bb89b303e615e486141678f1a06dc6b9410d807a012425a8493092a16340b3853307920dcc0c2810c827f434433f90cc80c7174c12e403d805200bc0248d6702c623bc2e9800107ba01842d584b5092613242e484950b1a066c62f852916fe2c94250840507e206ac1b989c1017e0e5423a81f104a6095c12c82c716be195c0318377041e05b401e8789070604fa107cd730af2299457f4063836e018a0fbcb8b096a000426f84d7250a0bdc2a78b5b06e506ae1e2840306e5066e02488ef0062) (ReplayFast.packedGroup 6 0x37480d9031014e09f403a8f3f206604d481a416182be056c00885c7244a2094807801d02ce008c702415f8022306a0aec3c313e9056e059803d1dbe2f64059803d1dbe056c008801d001a30b460240a38146448c341912482b7004400e800d185a2d3c03541579cea19fc738413783021a82098c5051bad038e5a783768167038c01e80b3026d032e0f882570196234c09882e8827f178430d40b3a20600bc059412380563e4a059d11d0166008c00680a3014e00ac008801b024504f6282819e816704fc011800d037208c414c88a705f604f406b8c33016504fe88e80110bce029c0158864826f00f409b413d87ae24dc174413b802223fa09ac6210ec2055a071ccb901c5048e6f384631eed038e662803d004604dc006806b0a0a38ea059c00d01c604d466e812280d709d405981dc80b7016c8b9868322e10196032806a81c7038c15e41239afe048c6c34135802238f46828135044237f209bc0111fe104d671f867f1c85025e1038673012e092a010c0211f4d047e8bf917d22ee2e9c6cb4063802e1884031411d851a391a08dcf9302360ff4680411b9f26044c6a041198d023cb2084d12f0d0644b2059c689016503fe295922a81f7175407b86f510d903de3128baa81c744f433f9138818f38cc33f8e2e817b17540018263034102ce33e827480ab0b7c02a406b9b861a0c6e040658cfa19fc6e2405b8cfa19fc8ba40558522095a010c02b1e3100464e3826f04a60c7402d801111be20d403287968023016c02a89c704de094c18e827b189617542e585c9058e008403b803d02c602f40118025023a0ba41a482ed03ce046c5fc815b0e8e05ec008849900521d641fb840d23d616b4233854f0cb6125c264806b157605943ef91ed19a61f3c0e180da80d7094c13d8001018e0abc0598c2900d5031e53381d5044d02f64ce805a80d701ac77b40b3a18619fc85f405b80aa271c1378253063a09ec62585cb0b92008403b8001007a016c46f802705aa2c3c15b80bf002e125c0f08035053200b428c833b02b61e1c0e5817b0cc205a43f182af244a0ddc00283e70b820f9420f80b307fa393202dc9c704de094c18e8c4b0baa00840b180bd00b619b205ec055000200f406380bd2205036e859867f215d02f606380551896271c010826f04a60c740b185d50a0202f4174803300ee00f414c802b01b60ddc002827501721a0c85940db818e00f401080551896271c1378253063a058c2ea8501017a0ba4019827b0b9617240c582af24da04640bd816b170a056c55d841503dd031e01080551896271c1378253063a058c2ea8501017a0ba403b803304a609ec00082990056031c06d8c291ddd036e6b5811f2171031e0638c2906ee147a063c0c7026e0ddc09f841f16ad02f61a482fd12a101de2ec816d01b601dc05e830a80ef01dc084871501b712dc46e40c78b8e20943e79205014215446b840bd821203ec0b640b3883e108c882405580aa09bc013810711be008412a825305b60b5413d8b0f056e005c0f0829902b603cc1d94065868e036c0f1891680ab008402a8107183e03ca02ac05507ba0194059802f026902ce032826f00aa00f405990a7185200bc76d40b380aa0434032826f00aa00f401780b3214630a476b40b380aa00bc032826f0042052401e8163017a02cc063825304f630a43e78d17156e256a059c0bd005e09bc614803d0ff605ec13780a7055e02cc74240bd807a307c08390af216235a42cd90a90ff605ec01e826f014e0abc7af80b384f602cc127406580aa038c017809f06f601941378021017a05ec4db815b04aa0bf4019842e817b02f404d9242817b3b244d880bc81c70154086806504de015401780f701c6094c13d8c29144e0aba071c26f00ca015401780f701fe307c6148eeb1a3a038c78740ff820e30a478640f780ca307c083826f216e43646b790db073a038c86981831e7203fa071c39d04de1fec0bd8b192679019602a80e301ee126c1378021007a058c0868033005206cc985839500ca031c2e482710db60e4207bc02f013e041c1378021183e00cc07b819b18523cb47928f2b069a3a4207bc107041d038e071826f04aa0b1c0c240c7820e09bc0af8343067e0d1c16082b511ae0ba425c80b1016e03dc063406584de175403240e380aa00bc02a80e3021b00a44ce40e3820e09bc60f80e30c5e043485f8d6b0936207c05390b907ea1fec059817b031d043660f81070f9e481408680a700663db451a8d2e821b35dc47a90f681c7038c76290bd140e29f2071c10701c6043468a8ed1146a3b4a086c427264e26c40bd87fb0ce235c2071cd7521e228d487940bd827a42da02dc349068e09dc0f3895080ab041c010803d02c6015462585d504de094c12a831d004a0ba41a4834703ce046c176815b0e8e14440da84c7002215c402d407784ee079c0b040658ff605840bd81d302750156010803d18960154032807701fa17542e484390b8e2094361919f07360d6c8aa4077a2f2029c7c9802b1dfa09bc6144065807a0084625805500ca4474010803d226e14942e585c9007a1a9420a826f04aa0b1c90191fb125207d455a913080cb05244b14055a156435486480ed022643ba021c525166d008601081b703ed00860868043189617640718021000201dc1378c671302015405e8c2902ba008c65a8ef315e2)))) (q (q (ReplayFast.packedGroup 6 0xe6c8bf811f15fa23f2023c39b0022011c8bf900b0de2060430188fd1122035c12c88250b71011e0088009005e03cc00e809b006a011c86d409b802200bc00e81810736483444888930f1249b457b833508a102362f4915480e7004400a80f300e63ff48ad818117e20e54093850280e700441cd860f093e12742e38789104a1b0c0398199003901ce1cd8381082e2bdc2c2818117e233540a24037806e177c8cf40378bd2177c01b801b2172017e0188a9a806f00442ef85e7006e40ac00691cb00ea462405380331f4d00de2ef85e70bd217ac51a8135001a00dc0468d990936133498c80a700662b6a01bc49b099a4c641ca8011024d006e02f801b009201cc01b809b17b2028c01480a30136027c05380ab176a00cc74740ab8066371a051c09b17b200440518025014e01041cf88648147026c05580a31bae118c21c808b1df502ae04d878c8147346c21c8cfe8137003404d8c2d0435026e006828d060500de03980490002028c01b809f01362bb201bc0a300e6017c00d8049006e062c3c5800d0002004405581f9004a104c18c91ae8157000478440378002062c3c5800d002202ac04d81bf03b206b47338e55006e3982055c001002217a40558595160902ae0008dd506b63be2051c05f00920004006828d00ad01ce011804900be006c055802f014601cc0538439024501ce03980a30316495c006813715da07ec73485e30eb60f0472d8c7b1cf5028e00680a28157017c00d80ab03161e2c92b921f0092000472f40ab805e012402f800d00020dec08e81d9017202ac64a91810d06050a055c00d000217b42f185e9065621ec0874073805e003403980a3014e1e34015811a81471a1c34280a3022e00bc146919c8147000414680e680e700046d2800102fe062472f401b80be012403980a3007a009407080ab0052029c008801b1d0a08bc7bb40ab8046028e039805f009202ac07080a3007a003408881d9176a118c5828ee11dba3b9c04f8c811db1044607080a3007a373c117808b1c71038601e80e08157012402f8073007a02ac0ec88c901c300340008110815700f4053802b1bcd028e01e80a3001a02ac0ec80e102fe21f44e286871dcd03866c38d170d0e2c12055c00d1c8634146e786871601028e01e80a302fe062401e800d1c861a1c09e40a3801a361c682868703b24c14168802b1a6101ce024805f01c200340008153015600940ab803d224a447c7ba911b05a207ec1f783c12406105460280a300e627b20abc0ab004a03840068001007a449488f8f750e2e1fbc8f68770815703840068001007a447c71b81fb176a076460280a3015621ec0bd911b078217da0a9c04900be03840068001007a447c6c0822102230a3405140e18222038404f800d000200440b180250826008c0a9803d224a443488d8b950a2e0fba088c0010222054c88e800102ae05fc0ad924303f23c220adc00d000200448cf84d9032e015a0abc001089e368a0a9c111000200f411d8eda8223008c070c11102ae17a4006800101c2054c0ec815b22363b6c1e089c5160a05ec60285f70145056e0008bff233d054e0008e3717fe3972070c00d00020dec0c0815307f2118c76d80e10231054e006815a8223055c000837b02a604440bf803d1c6e271476d415b9baa07e408e92428223003400080111b0204446d18165032e0c9a0a9c15b02be054c231415f9baa054c117415b9a160fe468e41578002322c0ab83b92239055e000800d007a38dc6c081d902fe31cc43e827b185e30120a9c17f001a062408ec11d01cd017e02f81358022057a098c4151945017e0248001009b004480d4049808a0134024805f0a0a392a055c1d91509017e01c8bd903ad0136008804520010126022804900be003402680ab22ba30cc19e40ab801a013434186871866456a026c1530099017e0088ffd0d0a1a048038c3320090126022804919720034662805a8093011465c801100924014004867d06aa401a022c0450156017c017802917b204c2088cd1d0856342a02fc0ab008a044402f802f0269017e0888011001200bc08c802900bd04d661680110012059a08cc21d0d0e0462088c029005e32e4008800901c6017e00880091852096402f81d902ad043e8da86832365039e15d86870d0a39f205cc7f50fae487a055c011008a00bc00e4045826a011405580e7017202ae00680ab034a1a1c3428c33233902ae00680ab197230cc50d40e797b2071205cc5051cb102ae0068081014b0d54002404582b6011409a408d9b6610cc6da4045817209cc6168cb9011a1e3402280a5014e039c6908dd701563a32073c023005637ba052c1db02dd023605c8cb9185a00340b3800d011a1a1c08b80231ce9023605c8cb9001a30cc02bd1af0d0646b2023c22f07360292022c333246e33cc66985c7244a1e840ec887d146e0ff40228047159a08645a0815102fa105c04680e70ab60bcc02b8110817305ac0b680b9001a2f647848f1f00ea3c8a05cc0b901422ef4087834482db05ac0b6800d004605bc21c8e7100ea39d20b7c5051cbd05b618a80a1177a0d141ca817b00462b84687411787fa045a0b5c00d0436003426c800d06aa15aa0b3cf090d0e3c8a0b2c16f0d0e1a046e14161803a0e6c0118e02826b04d465c801102f1057e0538f3f0056007209ac15f0022056c0b0900f0022) (q (ReplayFast.packedGroup 6 0x3af4060818b0f1604cc0c883ad1e2e0e6c98584990926135c5e280bf0c6205cc0e981f5038e06fc7684133823a3cb479582330f12038c23d8c0b181234941ce867115824c2c979858508aa132c2ae885a8183236c06040e3823a038a095c0891d7a3b8c095801b1da104ae01a8f010d5212ca093cf0d00621a5a091c11d1e45047e163825504ae096413d85230e22339208ec1111d72046e008800d003901ce0399044822f008c044408d8b0e135c0464111824a0222087c02f0111042e0928050809f00bc02740f18372029c54340d38022034a073c7b701b2035c013881307ae011c26f84b10339036616a826b04a9011e06b8495008e3282064c33f050a0364064868f0185038601e8d7e802b082c00a88648167029c0188d3880ff0f4c1ca827f15c201fc0bd89188013004400440638df60644106802701e2018c2e48bc702ee08240e381cb002e2b641838b1118b1018e01380f103221bec3d7866b038e2bcc00b404b85c6095c12a82b3005a096c633820300c6074411f804a8147132409940938026095a046c4a7092501860bd825907be25ca024c0a7209100de0168088804301447df4015802a00f401b85eb0042010e05380331ea900de2f580210bd2179c01b906b20ee42540958eb8806f00842f580a700563d52010c5eb210200f400ac021002a4472010c043002a012400885e9004200740598fd48043179c02180150042012401b801b2161012600a85e7009200c42f7405f80223fa4006910a809300840218031027600de34283288043005402185df003642a401080311eed0086053911a802b010c2f485e70bbe008400a800d006e469c19591530036434c01a91770b8e48940188f9500fa13bc0d58e5c806f179c0108043002a003402b85e9006e010c010801522aa06042e4839b10fd005601080430022179c00e801502ba01240cc401580220052024c0430022177c0109019003a17a47fe802f0126402a010c049008600442f3802100363f94008858e8043017c0248043006e17a42f385df0b92018401085c9001a0aac61782730d620c74180866680430034010839b030221fc02289f280c3010c02f80490bce00d401680310aae00340538e93187a3ef2010d1cb2312029c61e802080bf012402185e90bce006c860805f006a453a02fc011200e003419e801b218210e405140498bd2010c00880610bbe00dc024808d0bd2177c02f8685042a30ba024c0e1009201cc02c90b881c300440248fd681a700340464061899a1a1402180110bd2177c2f5893900c2003406980e1003600c48738433218d03862ab84330215034e2ef8043099a1a1449c801b006a00cc0d4406193121a140b0843900c102ae008808d805a0072039c0111fae0034861404380e600dc2f485e70bbe17ac31780a70086023405580d31e963d6c7c98f4904b610cc7ae40d38062410c8298633209502ae36280312089023605385c9011a41bc36290670d0a2afc1398c2f055633cc83886b1058e4a042928720811b029c046905b211a192483a8abf0866423a046c0a7011a418c7a590570d0a2afc2c990651f8230f42828dca811b0e6c05389891d6611f483e841f00563afa021c073014e17ac02180331e95010e03980a70c5e010c01986c4808701cc05385df0c5e010c0198648808701cc2db92570f3e010c05380370bd2177c2f585c9005e00a40198107003a378c7408a99129209cc696817b097a2f22021c073014e17ac5534037806e010c039c5eb2101011e2b78304808700dc02180470bd64172023c5e70bbe17ac023908b0c664272023c5e70bbe17ac24d8073211a133498c8395073a358c2c98598808717ac01b85e920d500de2f485e70bbe17ac31780370086011c00d90a30062029c4d54047806e179c2f585df0bd2010c023801b215e029c0188f7c808f00dc2f385eb0bbe17a402180470bbe029c7bb801b006242a2023c5eb0bbe179c2f4803700860044023801d00562db2023c0370bce17ac2ef85e9008600340239143003642c401a802d222e30f47724047830200342f585df0bce17a401b80430022166c21f8395008e16646c34047872a00dc2f385eb0bbe17a402180110036011c2cc8d68808f0e5400885df0bd600d401685991afe30f468b4043802243fc88d91232242010c1ca83a30b323602021c0111fda092488d40378bbe00442f485e7006e010c8ac91b72346407c1cd800d0302303c19987cf10e60cda021c0370bd2459c00885e90bce177c2f58043008e0e6c0468989207902360238011001a4774266867705b209ec4e58dc2808f0044814800d2391010e02191c70866461c05380331f49010e00880430866011c0c08060808f30544149237099a0e6c00880d300c209ec35c4043803643dc01a9199187a00b47954037806e011c24d808d030219040c085e90bce177c2f58043003617a42f3862f0156430401880a70dc102ae24d80110bd2179c2ef85eb0ab219741ca80ab024e35aa055c031006a155a04dc0272169010e006849b013645d400d80432182028e0138e508137126c0c0800d0022156432e839500b2049c6ca408d802217a400e807300562da2039c49b0d02183a023c5df002200dc2f485e70bd601cc046804703620f540308181013600d4051801b21b5028e1cd86f1142a1c0438182c90a120ae4064409b8302) (ReplayFast.packedGroup 6 0x3a42a88039010a2ea48c18daf00c6043a042c01b210e359404285a10f16062c33f86832126056484a4085800a074c05a80851f9504f684a8ba923810456002904f074a43ca084d0b30d0642c2081d0f50d0643ca07bd0d10d06433a078cd7b0d0635e2073cae11ae9036671986831c61026e0bd8114803f0014000801f2089025e1028213002d0246017907680ff43b434190ee80ef008c032406b8bb201dc25b8279111e0dac94684ff0d6a0b0c1d340679f82006c7ea406580360c5470b405b9cb2076486440058122019404d805b000e02ac006800507ba01ac033803d197245041aa80f1227d01ae02d80ab000a001c09a810524ae49b4035807f15fa114203fc00701564904035c00507ba0d5403280070156003401e806a80cf019404d8007007a32e489c406580b6001406c8091000e016c05584a90136001420f809716ae019c1fe8cb901ce026c02d80070156003400283dd06aa0194013807f1ced039e07b80271cd5026e002805b01b2039c002800707ba02ac344800d06aa026a073c0e70cfa19fc00283dd06aa02ac02d8007001a0014013802d1cfa01141fe809681cf016c00280d9820a0246016804480b7001c048803d000e02ac006800100b611ec0038011000a0f740188a230156003400080d900be009c3548e5281b3001400087b501ce100406c40e7800a1aa401380e18002392a02dccb900b503660138e3481230244002406b80d6040c08440ab8156001a052ca950e1a2a5a002c0350009026e01e806a800b001c008900f01360014003800d014a006488c867f0651029604d80d9000e038404d8007006200f4887802d01cd026e04d8007014a2ef41ca834502f603645708d9a814b001c65c800d0149036665c8007001a0362002ccb9000e026c00291870952006488a40d9814a1e3200cc03d000d00160188cb9000e026c01e9115054e367c01680d9000e00345a780d7004e001400c41378046011204dc031000200d400380111ff600348a88cb9229a19fc0c59257007a43f43c68d89026e451c06c81b90136035c00cc019161d04d620f8833108e226c5dd83e681e307fc4268bbb0c1500de0d383230e7a125a003c037024a001a01bc037000f03c40034133806204be0538122825b010400a8f56800f001c840412b87fa02fa003c00701f700048354007800e417401a9077005a0272003c007025d012e4d683e2800f00d483b841f16ae001c2b49093020a19fc84b804b1ac9025e67085a515a9001e0948001006a41dc04b80fb083a00c4105812b212e10a401682e304221edc0138007039d04ae33f81ae81f700b401a90771d7200c40aa87b7124e4262062c67f020902b60829076812f03ec04b877f20bd025e04b867f212e00b4018803520ee221c21487b7015a031204bc035012d03ee344803520ee04cc095841d0eaa1bb433f812d01f6425a099c03520ee0ff42bb803520ee2ae401a907721320554097c02d1d7104b60138e148257009c70c41299972424a025c629009502a60548a80824f00540de4007832a001a091c0150251047662f84248237004483b41198a8a171a07ac0f503d50396008800d01b9035600a812c818741a405380251e9902be09780c2812f1d5483b408d8efe2c5c04a802d036223bc4c0890d0efe4224011808d03da025a04ec0d51d7102662e68c84808f1e346b4401f808e012400f835d06f602bc48690930cfa0394050904b1ab61be402a809c803f007c023d053198a012200fc0df014e412482a868306ba0dec65c909301ca02848258d5b01ae0f5c00c825505fe02c200cc0d707ae09941358817002e007c00c839501324c2c24c804681cb411433e85f520862e741cd904917e202840bd89a71ab5038e82480bf2125034624d8b36818332e4849867d119102fe24d8681127d02d647b904c815302a4833842320d902a6213841f20f1024e0728c3313e5018e5ae8295012627f2022cb4f008a018c05f8eb900363b3407180d1018204740548377008a1d5405a40e38182047405483770d52009c6eb40d1818204740548377008a018c05f8eb90022034435480e313a203da071c0271bb1034602280d118d23b82068c3531dbd03060228063017e3ae400d8efd006a3b3205fc3ad011102a62c180638152018c75c40a9808a064c0444063823a018c1bb801104020072031c011003a011403185d101521e3467989f9006a011407b8d23023a34a40008d191a360724018820a815300040318011003a047405480bf02fe0a9c0608ee50d063b9a060cb8701a213240608259029e1f4c9028ad318b5030632a8b5304a902fe69486831a4d01160228eb9011226dc02282951d71011665c8011003a0114091867f066648dc09b8f1280c7018c75c800100363b14008801d18be3b0c15385831a29018e5a38088808b018c0228089007a3af2031c01102223af2022c0631da203040228ef30002018c76881111d7a046c08c85c7244a3cb47718f0d0a4a2b342594063822204aa022c063008a0e9475e4045817e01140938ed0808b0dec022406380c63b44071812b80363af2071c089017e3c3479584cd049a3b8c2e38789158234941d687ba80c702fc7868f2b099a093477180e3023618a475e80890b8e1e2456080631a49038e7968f2b017e3c347718433018300d478040bf81c60dec771812b0022))) (q (ReplayFast.packedGroup 6 0x6c002804f219642b408186a9020a025a004c047185e014c004806f803601e2004c4e100fe013c00d800900ba00142be90f70f9e2024037407f809e006c004805d000a19fc2e387cf0f12202403f90ed00df1714037407f808e095c01b804f08b61324491806f805e011202ec00521d1014e848804704ae00ec029909700ba19fc3419093027e425202ec055008e095c1638b93005e3ae2029c04704ae0b1c027802f0bf2011426491f700a9011e270804700520214002806f00fe09ec3f4804700a601740178aba80bb01bc00d800500ba013c13d807f055e05ec3e78809110622e406e878d001a011c029803b00662ef40258395003e039c7198e31148a1d5c1be86d30dd618e203fc05d000a01bc00d804f01ba003403f406f80a60154027805300de017406e8047007617d4270813d00521a0c2828e1680df011c1ee8053009e425c04886270a8217e4022909109921e041494047810a014c023905d00a6011c83b808f009e424411c8d64808f023c042804f00ba037401d800500360034316806f0112011a037c00d0036013c01d8005012a01bc153879101e102560278005014235ca037c00d0036013c00282a700dd023e002809500364324027805d01ba0254006801b010a00142c1808f01b61d54856408f809e025400d800504f6023c8744097826e38b2047c01b000a023c55c8045004638aa04ac05300aa014c042905d00a641dc027805d01ba0014000807700ca01140e680a90422424401281fd025a1edc075408f94c604d2044c00501b61e44084408598d200ea037cc651af501a6848804f14c218f46b2405d958e00ea02ac0052099013e0278053975200ea027c005000242ec00d80fa807700ec1c480548077013c00d80010076015462f916720d640041d2811722d2014c725405580aa01a409b805d022101a602a8111007600048818055009e00ec0708069005e00ec000914880d30c54000812520010156027801b007603ea027c03b0002001485d403b80760444034403b8076013c015802f04b9013e034803b004601541d2811d255e148402780dd00de17242e591930ada210414182c7012e026c0ba406f91de00ea027d2af023a0e945ae85db04d202640018017031a2fa45fe403b80d20154027806f022e00ea037c12500d100ee01d8e3a80d3013c037905d00d2176c0378085000606ec12c8499210e1474270909480d301a4037808920ee013c523905c8113013c02a8069010a01bc01780dd000a3ae4044867f212e023c01485f9016a132459e89d91245023e83b809d20b902260028cf319a62cf4043c0b5005202b2042c04f00de424c62f905c80df006c02a406980d201bc01e909080df16c4034c04f22610156002805500de1dfc002804f21550156002804f2156013c0028069010a0e9402a867d21d90156027800500aa01a40a48085011232e40b1833310e6021c08a852f1aea00bc015809504b9021e199887302920e940448087005e4abc290800521da432429784e716d635cc28c83f7092a125c30a85a2810f0ccc43a800521da43bc378811f070e2eec4a24085997200148754069800a42ac002803d2099015600290de809f0154002804f0292004406080851c2e42448268069026d02160428045004603f46254085874a052400280850f8601a43c490ed267a041c8754085874a473c0838085239901a61cd87c3084e021c0fe882d0f124c9c4ab87a519a6251c09c806914aa16cc598822d05d60c3c3bc84650e36077c3fc87ff256e238448192c10eba023c0c381188183013c00880551cd2421c0838023074a46fc02291c102aa00a48c1404f80aa030402780291cd1013e06e804f095200a470b40c181ba015400280c11c56437c25481172099030602a80c101120efc06580231cd1032e37183cc8183006c83b90910dc6421a02ac01300aa0304044802f0056049a060c12500a9021633e82f480ab0154009804b010a23a484b4085a122001482684e1212a331c015804480ab0014008801b01ba12a486f404b800a3d9c00d8f548027007c025801b0d76004c04290970182032c8438bb31972424c36b867d0d5241dc02a85410c4e2e92065c0850096007c00d80cb0cfa04a2060c0850096007c00d8013212e03041cd80cb07d619f483b831503d10306042804b003e006c84385d51f96076406040cb8026007c00d909707360fac3549076810b007c01dc295190a17ac09280dd03b200ea025c01f00960e9404287ed246e032c819814113f9032e092804a810b012c1d2801f010a07640929032810b29740e0404b803e006c02583552129012e009801f0036425c5ef9094803f021400f80b906ba00145d490df07360fac86488f30096107414d90e88173004c00290ee810b004c03cc011000a051a009c0df000a11ec385801307ba0ff429580850036322490980ff00f2126427c8397092a124c264858d2432153c20d855509462164646886e810b004c1fe8443107a483c207922507ba0d54119813c8073097c25187931009004e01c870b0196001486490ed0d06004c0088fdf01422ef41a2886b1ae5004e00280df130e413414a89fd0142095c6b98013021d00e600d803901d202e404285c681d300e411940cb800a2d3c14c84e50195021633f8085074a13841aa81e9150502168199095168e117a01cc789104a) (q (ReplayFast.packedGroup 6 0x20040bd8ae112e60e541a0834906ca020c58e400d800202cc6d2400b8006002c018800702760032005c0010016001c069800d00620dbc3c68006801b000400380ab001a002c02b878c801700a400080070022003c005901a801f004c005839d000e05fc00b88fb0ce2185c41488330aba1e6491b926d001e1f940a6816909fa0a9434682f10071005e0038013001600841ce801d06c615743e787d30fca1a340bf82cf001e1e743cc87e31052244c0b4838306260a8436684f10b0a005a010c39d000e05fc902879b23da0e0c007816909920fca00ec17f073a20844138825240a1e6c8f692570b8e0e0c00781690fca053434684f10b0a0a9436682f109a2203c12f401380160e7400380130afe05fc985870f06da20842c2879b23da003c489816909ee0a9418986cd002f1344140879510d1004e000800b009a001a005c39d00164c2c005839d09124c62005c483073a11fc58e40038012002c00080130006008400e802b0275002e008904c8007004c0008149014e014400f800d008a01c406a803d0086322401d8017000631fc71290cd017e126c9858395001635b4570817b0689002e000818b24ae1e7c0a48051003e05fc3098afb16821f941d48313044a0bc401f82a1102a2174005403b80020524028801f001a011403880a701aa09cc155803b01ae03e405840458002024a021c025036500ee01d8d728007000c852403b80020524028878d003d00de12c814b016e02c40b492d70175008e0a880610299007e0118037003e385a011c023000e4132011c037007641dc28286870046425a01dc043006f0004840402382920f74053812d0046009401b4029851a0012011c6810d0e424c55f9096803f00945104005800200a4002805120d5001600d8001000a007c85b802900a201cc3438023007600f421c90a28047008c00d800100520144061403b8002007c711802900a2006c708402980220494835400580360014000801f00223f5c6b590b702c601cc343878c8047000400f90b7014e00947b04005800a008c00d8001003e00ea011c005003e006c85a4005800a00a483b40058002008c002403ba16e029c0198f60803f001c01e8027003e00ec72580310002001c0088035008a00343fe80470d0e04ba023ccf313f22b342ab4045800e00445b4403b8002455200fc01f006a43f200fc00121fe001c02f86870a4a00ec7b88025003e38d201dc0010b8500de003895904b202d44d040298002008e0318050803f100491a4005800241a401989f08007000c0098005002f009400f90ab0022005c008849b025637ec0068e330a4a33cc985807513f20e54711813107cd007e0088025003e008c7ee8e2921c60034068852521cd008e01280110046005e7f18e2f001a0ff400b40238b8e2094012801102c6126c05f8a3b103e0ff41ca8d0301ae27ec057806c803f00440b18067065242a2001c0010006042c8214003800a000400180512099000e012826f003e03b4001401f820e049400080e2802f044c05f90f88027000486a40098002042a002c001000a002401080130002049482440138002008405381251e910026000814900a2012406a4005800200442dd80d48003002400280010026006c85d4013804601140098cb90012001400d90ea8027002400b8005002600dc8648033009600f4855801f005238aa01bc01b0011004e00480c500dd002600b8cb92126331400b800920ee008c75c800120d6055484a4009802631a4027803b002e008c004800120d6417462f9093006e19fc84b8121013a41da01bc01700463ae4000906b000a41340238036809f00ec01b801700463ae40028001209a41ac82e909518be424c33e80478316021c01b92570f1622ba01dc017000241ac00b8023210e0bd465c90930cfa2d3c84a4037804600741c48cc5002e0044004806b2126008c75c800120d6425433e810520ee004e01980290025008e01b8011000a008c00d8fde804700dc01180050002003401d8e2b2176011c85580b900563d9a023c03d006d00ee00d80378046005c0048037212e23a40468012806f00ec01b80171f96008c002904d008e019482e404780760f740028017004600dc7e580b5209a11ec62f90930cfe00ac4cf8a228077005c048403784de00ac01180370027005c000906b1c2e41740098f54806f176c00140178536002601d804704ae094c00485e5106d002601d8c69009e00dc072805b21261384004907700aa005c06e909520ba055403b8044802f0024027803701ca41dc023825705be0b1c0f882530076175413180bd002e424482e8a6100a6033c20e874e80ab013c01b80e500a9016e0238c2e80a70024027803701ca41dc034905c806f00ec6348005001218b40238257006e013c01d8053027e116c37484c900b6006c02e807916662cfc41687a513f2036c027801b00f20174002847b1572031c0118025008a288c2e080ef077901e600290c880b7013c0049077212e424c33f8b3f2121014e029909100a6016c84b804f001241dc84a84570202012c0158eb880b70154029c001008e07c42578257006e002402780050036014c02d8045039a08440ff842700fe029403c407f809e001408290c880b7014c00d80050022008c855804f000a016c07b8ab901b1016e02780dd008e094c12c80051342016c55c8e2a80a7) (ReplayFast.packedGroup 4 0x1c004801f00020e24005400180160494000800b00224172000c00b000600040089097138e0b9451040038016000c000c001001d000e005800d02361a1c2e387890006001405380330022307c0868f5b11ea34b2001c0030d0e004404f802f1d72041c849849b014e164c60f80331eb63d5c0fe829e801b0004006800f80224202006c0111442009408980ed1895002e0008178800f006c001c0010026002c88e8003002600341ee80a70062001a006c0010016004c007910d001a00c400140138032000a007c0350005003605380078016000c0038011002a01047bd400b8006002c0558035001a003c00b80a7000e00c40094017800200141468027000e034c008802d0062288c064808b01ae03d41a48b0f04b209cc0798801030245dc8d3807d1cb9003e01a800d005a003a009c0110246016442a400f8002001c069800f0026005c8c08f110002107c00380271cce0ff452c8ce100f62b5200bc00701a6003c00980110062288c00b801d0002286c277841f0a5620fc90c920523da033200ec001001e004c00380110062288c00b80d31866020420f852b0146486200bc001000e034c0b34013800e00443438132801f062c9368333246e171c4128031000e009c06b8023006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40742 : (runProg 6 (evenMask 217) (s40742,get4 s40742 0) p40742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h54 h69 h74 h75 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40742 := ⟨⟨⟨⟨⟨⟨Z141,Z3564,(R (R Z7534 u54 54) u118 118),Z141⟩,⟨Z1175,Z5362,Z1175,Z1175⟩,⟨(R Z1950 u54 54),Z6143,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6952,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z354,Z3769,(R (R Z7613 u54 54) u118 118),Z354⟩,⟨(R (R Z1383 u11 11) u25 25),Z5537,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u9 Z2090 9),Z6464,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2901 49),Z7069,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u69 Z659 69),Z4763,Z7735,(R u69 Z659 69)⟩,⟨(R u96 Z1549 96),Z5752,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),Z6716,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3099,Z7149,Z3099,Z3099⟩⟩,⟨⟨Z993,Z5101,Z7802,Z993⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5868,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z6841,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7452,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3633,Z7550,(R Z193 u66 66)⟩,⟨Z1200,Z5394,Z1200,Z1200⟩,⟨Z1992,Z6316,Z1992,Z1992⟩,⟨(R u113 Z2718 113),Z6972,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z403,Z3826,Z7632,Z403⟩,⟨(R u32 Z1414 32),Z5581,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2158 u10 10),Z6560,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2985,Z7088,Z2985,Z2985⟩⟩,⟨⟨Z724,Z4815,Z7751,Z724⟩,⟨(R u96 Z1601 96),Z5792,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2310,(R (R Z6743 u54 54) u118 118),Z2310,Z2310⟩,⟨(R Z3130 u53 53),(R (R Z7165 u54 54) u118 118),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z1028,Z5160,Z7819,Z1028⟩,⟨Z1826,Z5984,Z1826,Z1826⟩,⟨(R u48 Z2457 48),Z6861,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3378,(R (R Z7474 u54 54) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z267,Z3665,Z7566,Z267⟩,⟨(R u96 Z1241 96),Z5426,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,Z6364,Z2020,Z2020⟩,⟨Z2815,Z6999,Z2815,Z2815⟩⟩,⟨⟨(R u75 Z557 75),Z3861,Z7658,(R u75 Z557 75)⟩,⟨(R u96 Z1456 96),Z5685,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2180 74),(R (R Z6612 u54 54) u118 118),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3003,Z7106,Z3003,Z3003⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4875,Z7767,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5826,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,Z6792,Z2338,Z2338⟩,⟨Z3165,Z7407,Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5225,(R (R Z7835 u54 54) u118 118),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨(R u112 Z2484 112),Z6881,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,Z7491,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z309,Z3715,Z7594,Z309⟩,⟨(R Z1333 u10 10),Z5485,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2047 48),Z6424,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2839,Z7018,Z2839,Z2839⟩⟩,⟨⟨(R u9 Z619 9),Z3880,Z7674,(R u9 Z619 9)⟩,⟨(R u89 Z1509 89),Z5730,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2229,Z6664,Z2229,Z2229⟩,⟨Z3043,Z7133,Z3043,Z3043⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5001,Z7783,(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5847,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6811,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3248,Z7425,Z3248,Z3248⟩⟩,⟨⟨Z1122,Z5287,Z1122,Z1122⟩,⟨(R (R Z1893 u5 5) u33 33),Z6112,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2603 113),Z6932,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3503,Z7508,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3579,Z7538,Z161⟩,⟨Z1185,Z5370,Z1185,Z1185⟩,⟨Z1963,Z6157,Z1963,Z1963⟩,⟨Z2666,Z6956,Z2666,Z2666⟩⟩,⟨⟨Z360,Z3793,Z7619,Z360⟩,⟨(R u75 Z1394 75),Z5543,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2099 9),(R (R Z6473 u54 54) u118 118),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2946,Z7075,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4773,Z7739,Z671⟩,⟨(R u96 Z1559 96),Z5765,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),Z6723,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3104,(R (R Z7153 u54 54) u118 118),Z3104,Z3104⟩⟩,⟨⟨Z1014,Z5107,Z7806,Z1014⟩,⟨Z1797,Z5872,Z1797,Z1797⟩,⟨(R u48 Z2410 48),Z6848,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R (R Z7456 u54 54) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3642,Z7554,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1210 32),Z5409,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,Z6324,Z2001,Z2001⟩,⟨(R u113 Z2725 113),Z6976,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3830,Z7646,(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5586,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,Z6574,Z2165,Z2165⟩,⟨Z2990,Z7092,Z2990,Z2990⟩⟩,⟨⟨(R Z747 u11 11),Z4821,Z7755,(R Z747 u11 11)⟩,⟨(R u96 Z1605 96),Z5807,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,Z6747,Z2314,Z2314⟩,⟨Z3141,Z7169,Z3141,Z3141⟩⟩,⟨⟨Z1034,Z5178,(R (R Z7823 u54 54) u118 118),Z1034⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,⟨(R u112 Z2472 112),Z6866,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,Z7478,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3672,Z7571,(R u69 Z275 69)⟩,⟨(R u96 Z1247 96),Z5455,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z6380,Z2025,Z2025⟩,⟨Z2823,Z7003,Z2823,Z2823⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3866,(R (R Z7662 u54 54) u118 118),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1475,Z5704,Z1475,Z1475⟩,⟨Z2189,Z6624,Z2189,Z2189⟩,⟨Z3011,Z7111,Z3011,Z3011⟩⟩,⟨⟨Z883,Z4902,(R (R Z7771 u54 54) u118 118),Z883⟩,⟨(R u96 Z1649 96),Z5830,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,Z6797,Z2342,Z2342⟩,⟨(R Z3184 u54 54),Z7411,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u69 Z1076 69),Z5234,Z7841,(R u69 Z1076 69)⟩,⟨Z1859,Z6074,Z1859,Z1859⟩,⟨(R u113 Z2506 113),Z6887,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7495,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3724,Z7598,(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),Z5490,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2061 112),Z6436,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u54 54),(R (R Z7022 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u9 Z625 9),Z4733,(R (R Z7678 u54 54) u118 118),(R u9 Z625 9)⟩,⟨Z1516,Z5740,Z1516,Z1516⟩,⟨(R u75 Z2233 75),(R (R Z6678 u54 54) u118 118),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3048 u121 121),Z7137,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5056,(R (R Z7789 u54 54) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1749,Z5854,Z1749,Z1749⟩,⟨(R u112 Z2375 112),Z6819,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3258,Z7430,Z3258,Z3258⟩⟩,⟨⟨Z1142,Z5304,Z1142,Z1142⟩,⟨Z1899,Z6120,Z1899,Z1899⟩,⟨(R u113 Z2613 113),Z6937,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3514,Z7522,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3614,Z7542,Z184⟩,⟨Z1190,Z5377,Z1190,Z1190⟩,⟨(R Z1974 u118 118),Z6164,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2673,Z6962,Z2673,Z2673⟩⟩,⟨⟨Z380,Z3799,(R (R Z7623 u54 54) u118 118),Z380⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5561,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6480,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2959,Z7079,Z2959,Z2959⟩⟩,⟨⟨(R Z694 u10 10),Z4784,(R (R Z7743 u54 54) u118 118),(R Z694 u10 10)⟩,⟨(R u32 Z1576 32),Z5782,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2281 112),Z6733,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3109,Z7157,Z3109,Z3109⟩⟩,⟨⟨Z1018,Z5137,(R (R Z7810 u54 54) u118 118),Z1018⟩,⟨(R (R Z1815 u67 67) u97 97),Z5951,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2430 112),Z6852,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3335,Z7460,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z3649,(R (R Z7558 u54 54) u118 118),(R u69 (R u65 Z237 65) 69)⟩,⟨(R u32 Z1218 32),Z5413,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,⟨Z2795,Z6980,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3847,Z7650,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5624,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2169 74),Z6592,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2994 u121 121),Z7097,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u75 Z767 75),Z4853,(R (R Z7759 u54 54) u118 118),(R u75 Z767 75)⟩,⟨(R u32 Z1627 32),Z5812,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2327,Z6783,Z2327,Z2327⟩,⟨Z3151,Z7398,Z3151,Z3151⟩⟩,⟨⟨Z1038,Z5186,Z7827,Z1038⟩,⟨Z1844,Z6016,Z1844,Z1844⟩,⟨(R u112 Z2476 112),Z6870,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,(R (R Z7482 u54 54) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3699,Z7575,(R u69 Z282 69)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5476,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2029,Z6402,Z2029,Z2029⟩,⟨Z2831,Z7007,Z2831,Z2831⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3871,Z7666,(R (R Z588 u10 10) u11 11)⟩,⟨Z1486,Z5713,Z1486,Z1486⟩,⟨(R Z2212 u11 11),Z6640,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3020 u51 51),Z7115,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4916,Z7775,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5834,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,(R (R Z6801 u54 54) u118 118),Z2346,Z2346⟩,⟨(R Z3208 u118 118),Z7416,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z1090 u81 81),Z5263,(R (R Z7846 u54 54) u118 118),(R Z1090 u81 81)⟩,⟨Z1865,(R (R Z6083 u54 54) u118 118),Z1865,Z1865⟩,⟨(R u113 Z2550 113),Z6892,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,Z7499,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u69 Z330 69),Z3759,Z7604,(R u69 Z330 69)⟩,⟨(R u89 Z1342 89),Z5506,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2070 112),Z6446,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2873,(R (R Z7028 u54 54) u118 118),Z2873,Z2873⟩⟩,⟨⟨Z634,Z4743,Z7682,Z634⟩,⟨(R u32 Z1530 32),Z5744,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,Z7141,Z3054,Z3054⟩⟩,⟨⟨Z980,Z5065,Z7794,Z980⟩,⟨(R Z1759 u97 97),Z5859,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2385 112),Z6823,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,Z7444,Z3264,Z3264⟩⟩,⟨⟨(R Z1146 u118 118),Z5312,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u69 Z1912 69),Z6134,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R u113 Z2617 113),Z6942,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3521,(R (R Z7526 u54 54) u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3618,Z7546,(R (R Z188 u66 66) u67 67)⟩,⟨Z1196,Z5386,Z1196,Z1196⟩,⟨Z1981,Z6300,Z1981,Z1981⟩,⟨Z2677,Z6967,Z2677,Z2677⟩⟩,⟨⟨Z391,Z3822,Z7628,Z391⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5577,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,⟨(R Z2968 u50 50),Z7083,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u74 Z704 74),Z4805,Z7747,(R u74 Z704 74)⟩,⟨(R u32 Z1581 32),Z5786,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2295,Z6739,Z2295,Z2295⟩,⟨Z3117,Z7161,Z3117,Z3117⟩⟩,⟨⟨Z1023,Z5145,Z7815,Z1023⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R u112 Z2434 112),Z6857,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3351,Z7470,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z247,Z3658,Z7562,Z247⟩,⟨(R u96 Z1232 96),Z5417,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2015,Z6344,Z2015,Z2015⟩,⟨(R (R Z2808 u51 51) u53 53),Z6995,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3855,Z7654,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5671,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6602,Z2176,Z2176⟩,⟨Z2998,(R (R Z7102 u54 54) u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4860,Z7763,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5816,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2332,(R (R Z6788 u54 54) u118 118),Z2332,Z2332⟩,⟨(R Z3156 u121 121),Z7403,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z1042,Z5198,Z7831,Z1042⟩,⟨Z1848,Z6042,Z1848,Z1848⟩,⟨(R u112 Z2480 112),(R (R Z6876 u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3437,Z7486,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z289,Z3708,Z7590,Z289⟩,⟨Z1307,Z5480,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z6416,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2835,(R (R Z7011 u54 54) u118 118),Z2835,Z2835⟩⟩,⟨⟨(R u75 Z599 75),Z3875,Z7670,(R u75 Z599 75)⟩,⟨(R u89 Z1499 89),Z5724,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2223,Z6648,Z2223,Z2223⟩,⟨Z3031,Z7129,Z3031,Z3031⟩⟩,⟨⟨Z927,Z4929,Z7779,Z927⟩,⟨(R u96 Z1657 96),Z5843,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z6805,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3223,Z7420,Z3223,Z3223⟩⟩,⟨⟨Z1101,Z5267,Z7850,Z1101⟩,⟨Z1869,Z6094,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z6897,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z7504,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),Z3763,Z7608,(R u69 Z342 69)⟩,⟨(R u74 Z1353 74),Z5516,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2076 112),Z6458,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,Z7032,Z2891,Z2891⟩⟩,⟨⟨(R u69 Z652 69),Z4754,Z7686,(R u69 Z652 69)⟩,⟨(R u32 Z1535 32),Z5748,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),Z6704,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,Z7145,Z3075,Z3075⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5085,(R (R Z7798 u54 54) u118 118),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5864,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2389 112),Z6827,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7448 u54 54) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1160,Z5339,Z1160,Z1160⟩,⟨Z1925,Z6139,Z1925,Z1925⟩,⟨Z2646,Z6946,Z2646,Z2646⟩,⟨Z3527,Z7530,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3566,Z7535,Z158⟩,⟨Z1178,Z5363,Z1178,Z1178⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),Z6953,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z356,Z3771,Z7614,Z356⟩,⟨(R u89 Z1388 89),Z5538,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u9 Z2093 9),Z6466,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2904 49),Z7070,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z660,Z4767,(R (R Z7736 u54 54) u118 118),Z660⟩,⟨(R u96 Z1556 96),Z5758,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),Z6719,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3100,Z7150,Z3100,Z3100⟩⟩,⟨⟨Z999,Z5103,(R (R Z7803 u54 54) u118 118),Z999⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5869,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z6842,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,Z7453,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3635,Z7551,(R u69 (R u65 Z221 65) 69)⟩,⟨Z1201,Z5403,Z1201,Z1201⟩,⟨Z1993,Z6320,Z1993,Z1993⟩,⟨(R u113 Z2719 113),Z6973,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z404,Z3827,Z7643,Z404⟩,⟨(R u32 Z1418 32),Z5582,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2159 u10 10),Z6564,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2987,Z7089,Z2987,Z2987⟩⟩,⟨⟨Z738,Z4816,Z7752,Z738⟩,⟨(R u96 Z1602 96),Z5794,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2311,Z6744,Z2311,Z2311⟩,⟨(R Z3131 u53 53),(R (R Z7166 u54 54) u118 118),(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨Z1029,Z5164,Z7820,Z1029⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨(R u48 Z2462 48),Z6863,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3384,Z7475,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3666,Z7568,(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5427,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,Z6366,Z2021,Z2021⟩,⟨Z2818,Z7000,Z2818,Z2818⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3862,Z7659,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5686,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2181 74),Z6616,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3005,Z7108,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4878,Z7768,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5827,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,Z6793,Z2339,Z2339⟩,⟨(R Z3180 u54 54),Z7408,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5227,(R (R Z7836 u54 54) u118 118),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1856,Z6064,Z1856,Z1856⟩,⟨(R u112 Z2485 112),Z6882,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3455,Z7492,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z310,Z3716,Z7595,Z310⟩,⟨(R u89 Z1335 89),Z5486,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2048 48),Z6428,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z7019,Z2840,Z2840⟩⟩,⟨⟨Z621,Z3881,Z7675,Z621⟩,⟨(R u89 Z1510 89),Z5731,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u75 Z2230 75),Z6668,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3044,Z7134,Z3044,Z3044⟩⟩,⟨⟨Z936,Z5007,Z7786,Z936⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5849,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6812,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3249,Z7427,Z3249,Z3249⟩⟩,⟨⟨Z1127,Z5288,Z1127,Z1127⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6114,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2604 113),Z6933,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3505,Z7509,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3589,Z7539,(R (R Z162 u2 2) u3 3)⟩,⟨Z1186,Z5371,Z1186,Z1186⟩,⟨Z1968,Z6159,Z1968,Z1968⟩,⟨Z2668,Z6957,Z2668,Z2668⟩⟩,⟨⟨Z377,Z3794,Z7620,Z377⟩,⟨Z1395,Z5547,Z1395,Z1395⟩,⟨(R u9 Z2102 9),(R (R Z6474 u54 54) u118 118),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2947,Z7076,Z2947,Z2947⟩⟩,⟨⟨Z679,Z4774,Z7740,Z679⟩,⟨(R u96 Z1561 96),Z5766,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6724,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3105,Z7154,Z3105,Z3105⟩⟩,⟨⟨Z1015,Z5110,Z7807,Z1015⟩,⟨(R Z1812 u97 97),Z5930,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2411 48),Z6849,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3328,Z7457,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3644,Z7555,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1212 32),Z5410,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2002,Z6328,Z2002,Z2002⟩,⟨(R u113 Z2726 113),(R (R Z6977 u54 54) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3831,(R (R Z7647 u54 54) u118 118),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5597,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2166 74),Z6580,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2991,Z7093,Z2991,Z2991⟩⟩,⟨⟨(R Z749 u11 11),Z4822,Z7756,(R Z749 u11 11)⟩,⟨(R u96 Z1606 96),Z5809,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,Z6779,Z2315,Z2315⟩,⟨Z3145,Z7170,Z3145,Z3145⟩⟩,⟨⟨Z1035,Z5183,(R (R Z7824 u54 54) u118 118),Z1035⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u112 Z2473 112),Z6867,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,(R (R Z7479 u54 54) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3677,Z7572,(R u69 Z276 69)⟩,⟨Z1250,Z5459,Z1250,Z1250⟩,⟨Z2026,(R (R Z6384 u54 54) u118 118),Z2026,Z2026⟩,⟨Z2827,(R (R Z7004 u54 54) u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3868,Z7663,(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1476,Z5706,Z1476,Z1476⟩,⟨Z2197,Z6628,Z2197,Z2197⟩,⟨Z3012,Z7112,Z3012,Z3012⟩⟩,⟨⟨Z894,Z4903,Z7772,Z894⟩,⟨(R u96 Z1650 96),Z5831,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,Z6798,Z2343,Z2343⟩,⟨(R Z3205 u118 118),Z7413,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u69 Z1082 69),Z5257,Z7842,(R u69 Z1082 69)⟩,⟨Z1860,Z6076,Z1860,Z1860⟩,⟨(R u113 Z2507 113),Z6888,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R (R Z7496 u54 54) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3741,(R (R Z7600 u54 54) u118 118),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5501,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2064 112),Z6440,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z7024,Z2865,Z2865⟩⟩,⟨⟨Z628,Z4734,(R (R Z7679 u54 54) u118 118),Z628⟩,⟨(R u32 Z1521 32),Z5741,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2234 75),(R (R Z6680 u54 54) u118 118),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3049 u121 121),Z7138,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5058,(R (R Z7790 u54 54) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1750,Z5855,Z1750,Z1750⟩,⟨(R u112 Z2376 112),Z6820,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,Z7431,Z3260,Z3260⟩⟩,⟨⟨(R Z1143 u118 118),Z5305,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u69 Z1901 69),Z6124,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u113 Z2614 113),Z6939,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3515,Z7523,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3615,Z7543,Z185⟩,⟨Z1191,Z5378,Z1191,Z1191⟩,⟨(R Z1976 u118 118),Z6168,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2674,Z6963,Z2674,Z2674⟩⟩,⟨⟨Z385,Z3800,(R (R Z7624 u54 54) u118 118),Z385⟩,⟨(R u89 Z1399 89),Z5563,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6484,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2962,Z7080,Z2962,Z2962⟩⟩,⟨⟨Z695,Z4799,Z7744,Z695⟩,⟨(R u32 Z1577 32),Z5783,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2285 112),Z6734,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3111,(R (R Z7158 u54 54) u118 118),Z3111,Z3111⟩⟩,⟨⟨Z1019,Z5140,(R (R Z7811 u54 54) u118 118),Z1019⟩,⟨(R (R Z1817 u67 67) u97 97),Z5954,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2431 112),Z6854,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3337,(R (R Z7463 u54 54) u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3651,(R (R Z7559 u54 54) u118 118),(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1219 32),Z5414,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,Z6340,Z2010,Z2010⟩,⟨Z2796,Z6981,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3850,Z7651,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5649,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,Z6596,Z2170,Z2170⟩,⟨(R Z2995 u121 121),Z7098,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 Z768 75),Z4854,(R (R Z7760 u54 54) u118 118),(R u75 Z768 75)⟩,⟨(R u32 Z1628 32),Z5813,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2328,Z6784,Z2328,Z2328⟩,⟨(R Z3152 u121 121),Z7399,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1039,Z5189,Z7828,Z1039⟩,⟨Z1845,Z6020,Z1845,Z1845⟩,⟨(R u112 Z2477 112),Z6872,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,Z7483,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3701,Z7576,(R u69 Z283 69)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5477,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2030,Z6404,Z2030,Z2030⟩,⟨Z2832,Z7008,Z2832,Z2832⟩⟩,⟨⟨(R Z590 u11 11),Z3872,Z7667,(R Z590 u11 11)⟩,⟨(R Z1489 u25 25),Z5714,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2217,Z6644,Z2217,Z2217⟩,⟨(R Z3021 u51 51),Z7116,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z920,Z4921,Z7776,Z920⟩,⟨(R u96 Z1654 96),Z5835,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2347,Z6802,Z2347,Z2347⟩,⟨(R Z3210 u118 118),Z7417,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1095,Z5264,(R (R Z7847 u54 54) u118 118),Z1095⟩,⟨Z1866,(R (R Z6084 u54 54) u118 118),Z1866,Z1866⟩,⟨(R u113 Z2551 113),Z6893,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,Z7500,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z336,Z3760,Z7605,Z336⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5507,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2071 112),Z6448,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2876,(R (R Z7029 u54 54) u118 118),Z2876,Z2876⟩⟩,⟨⟨(R u9 Z637 9),Z4746,Z7683,(R u9 Z637 9)⟩,⟨(R u32 Z1531 32),Z5745,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2247 48),Z6692,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3055,Z7142,Z3055,Z3055⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5068,Z7795,(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5860,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2386 112),(R (R Z6824 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7445,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1147 u118 118),Z5326,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u69 Z1913 69),Z6136,(R u69 Z1913 69),(R u69 Z1913 69)⟩,⟨Z2626,Z6943,Z2626,Z2626⟩,⟨Z3522,Z7527,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3619,(R (R Z7547 u54 54) u118 118),(R (R Z189 u66 66) u67 67)⟩,⟨Z1197,Z5388,Z1197,Z1197⟩,⟨Z1988,Z6304,Z1988,Z1988⟩,⟨Z2678,Z6968,Z2678,Z2678⟩⟩,⟨⟨Z395,Z3823,Z7629,Z395⟩,⟨(R u75 Z1403 75),Z5578,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2144,Z6536,Z2144,Z2144⟩,⟨(R Z2970 u50 50),Z7085,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u74 Z714 74),Z4806,Z7748,(R u74 Z714 74)⟩,⟨(R u32 Z1582 32),Z5787,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2303,Z6740,Z2303,Z2303⟩,⟨Z3118,Z7162,Z3118,Z3118⟩⟩,⟨⟨Z1024,Z5146,Z7816,Z1024⟩,⟨Z1821,Z5959,Z1821,Z1821⟩,⟨(R u112 Z2435 112),(R (R Z6858 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3352,Z7471,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z261,Z3660,Z7563,Z261⟩,⟨(R u96 Z1235 96),Z5420,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6996 u54 54) u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z544 75),Z3858,(R (R Z7655 u54 54) u118 118),(R u75 Z544 75)⟩,⟨(R u96 Z1450 96),Z5678,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2177 74),Z6604,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2999,Z7103,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4862,Z7764,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5820,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,Z6789,Z2333,Z2333⟩,⟨(R Z3157 u121 121),Z7404,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z1044,Z5205,Z7832,Z1044⟩,⟨Z1850,Z6044,Z1850,Z1850⟩,⟨(R u112 Z2481 112),(R (R Z6877 u54 54) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3439,Z7487,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3710,Z7591,(R Z299 u66 66)⟩,⟨Z1322,Z5481,Z1322,Z1322⟩,⟨(R u48 Z2041 48),Z6418,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2836,Z7012,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z605 74),Z3876,Z7671,(R u74 Z605 74)⟩,⟨(R u89 Z1503 89),Z5726,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u75 Z2224 75),Z6652,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3032,Z7130,Z3032,Z3032⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4932,Z7780,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1658 96),Z5844,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z6806,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3224,Z7421,Z3224,Z3224⟩⟩,⟨⟨Z1112,Z5269,Z7851,Z1112⟩,⟨Z1870,Z6096,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z6898,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z7505,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z346,Z3764,Z7609,Z346⟩,⟨Z1360,Z5524,Z1360,Z1360⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨(R Z2892 u118 118),Z7033,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u69 Z653 69),Z4757,Z7687,(R u69 Z653 69)⟩,⟨(R u96 Z1546 96),Z5749,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),Z6708,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z7146,Z3077,Z3077⟩⟩,⟨⟨Z989,Z5087,Z7799,Z989⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z6828,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7449,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1161,Z5347,Z1161,Z1161⟩,⟨Z1929,Z6140,Z1929,Z1929⟩,⟨Z2647,Z6947,Z2647,Z2647⟩,⟨Z3528,Z7531,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3569,Z7536,Z159⟩,⟨Z1180,Z5368,Z1180,Z1180⟩,⟨Z1955,(R (R Z6152 u54 54) u118 118),Z1955,Z1955⟩,⟨Z2662,(R (R Z6954 u54 54) u118 118),Z2662,Z2662⟩⟩,⟨⟨Z357,Z3773,Z7617,Z357⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5540,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2095,Z6468,Z2095,Z2095⟩,⟨(R u49 Z2907 49),Z7072,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u69 Z664 69),Z4768,Z7737,(R u69 Z664 69)⟩,⟨(R u96 Z1557 96),Z5760,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),Z6721,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3101,Z7151,Z3101,Z3101⟩⟩,⟨⟨Z1005,Z5104,Z7804,Z1005⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5870,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),(R (R Z6843 u54 54) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3320,Z7454,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3639,(R (R Z7552 u54 54) u118 118),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1203 32),Z5405,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1995,Z6321,Z1995,Z1995⟩,⟨(R u113 Z2720 113),Z6974,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z405,Z3828,Z7644,Z405⟩,⟨(R u32 Z1419 32),Z5584,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2162 u10 10),Z6568,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2988,(R (R Z7090 u54 54) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z739,Z4817,Z7753,Z739⟩,⟨(R u96 Z1603 96),Z5797,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z6745,Z2312,Z2312⟩,⟨Z3133,Z7167,Z3133,Z3133⟩⟩,⟨⟨Z1030,Z5167,Z7821,Z1030⟩,⟨Z1831,Z5994,Z1831,Z1831⟩,⟨(R u48 Z2465 48),(R (R Z6864 u54 54) u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3385,Z7476,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3668,Z7569,(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1244 96),Z5430,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,Z6368,Z2022,Z2022⟩,⟨Z2821,Z7001,Z2821,Z2821⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3863,Z7660,(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5692,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2182 74),Z6620,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3006,Z7109,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4882,Z7769,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5828,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2340,Z6794,Z2340,Z2340⟩,⟨Z3181,Z7409,Z3181,Z3181⟩⟩,⟨⟨Z1070,Z5230,Z7839,Z1070⟩,⟨Z1857,Z6066,Z1857,Z1857⟩,⟨(R u112 Z2487 112),Z6883,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3456,Z7493,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z320,Z3719,Z7596,Z320⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5487,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2050 48),(R (R Z6430 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2846,Z7020,Z2846,Z2846⟩⟩,⟨⟨Z622,Z3885,Z7676,Z622⟩,⟨(R u89 Z1511 89),Z5733,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u75 Z2231 75),Z6672,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3046 u121 121),Z7135,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5028,(R (R Z7787 u54 54) u118 118),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5851,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R (R Z6813 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3251,Z7428,Z3251,Z3251⟩⟩,⟨⟨Z1133,Z5291,Z1133,Z1133⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6116,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2605 113),Z6934,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3506,Z7510,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3595,Z7540,(R (R Z164 u2 2) u3 3)⟩,⟨Z1187,Z5372,Z1187,Z1187⟩,⟨(R Z1971 u118 118),Z6160,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2670,Z6958,Z2670,Z2670⟩⟩,⟨⟨Z378,Z3795,Z7621,Z378⟩,⟨(R u75 Z1396 75),Z5550,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2104 u33 33),(R (R Z6475 u54 54) u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2956,(R (R Z7077 u54 54) u118 118),Z2956,Z2956⟩⟩,⟨⟨Z680,Z4775,Z7741,Z680⟩,⟨(R u32 Z1573 32),Z5767,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z6725,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3106,Z7155,Z3106,Z3106⟩⟩,⟨⟨Z1016,Z5111,(R (R Z7808 u54 54) u118 118),Z1016⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z5934 u54 54) u118 118),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2428 112),Z6850,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,Z7458,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z3645,Z7556,(R u69 (R u65 Z232 65) 69)⟩,⟨(R u32 Z1215 32),Z5411,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2004,(R (R Z6330 u54 54) u118 118),Z2004,Z2004⟩,⟨(R Z2731 u118 118),Z6978,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3832,Z7648,(R u74 Z501 74)⟩,⟨(R u32 Z1430 32),Z5603,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,(R (R Z6584 u54 54) u118 118),Z2167,Z2167⟩,⟨Z2992,Z7094,Z2992,Z2992⟩⟩,⟨⟨(R u75 Z761 75),Z4825,Z7757,(R u75 Z761 75)⟩,⟨(R u96 Z1607 96),Z5810,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2318,Z6780,Z2318,Z2318⟩,⟨Z3146,Z7171,Z3146,Z3146⟩⟩,⟨⟨Z1036,Z5184,(R (R Z7825 u54 54) u118 118),Z1036⟩,⟨Z1839,(R (R Z6010 u54 54) u118 118),Z1839,Z1839⟩,⟨(R u112 Z2474 112),Z6868,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,(R (R Z7480 u54 54) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3680,(R (R Z7573 u54 54) u118 118),(R u69 Z277 69)⟩,⟨(R u89 Z1281 89),Z5462,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2027,Z6397,Z2027,Z2027⟩,⟨Z2829,Z7005,Z2829,Z2829⟩⟩,⟨⟨Z565,Z3869,Z7664,Z565⟩,⟨Z1481,Z5707,Z1481,Z1481⟩,⟨Z2203,Z6632,Z2203,Z2203⟩,⟨Z3015,(R (R Z7113 u54 54) u118 118),Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4905,Z7773,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5832,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,Z6799,Z2344,Z2344⟩,⟨(R Z3206 u118 118),Z7414,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u69 Z1084 69),Z5260,(R (R Z7843 u54 54) u118 118),(R u69 Z1084 69)⟩,⟨Z1863,Z6080,Z1863,Z1863⟩,⟨(R u113 Z2511 113),Z6889,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z7497,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u69 Z328 69),Z3756,Z7601,(R u69 Z328 69)⟩,⟨(R u89 Z1340 89),Z5502,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2065 112),Z6442,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z7025,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u9 Z630 9),Z4737,(R (R Z7680 u54 54) u118 118),(R u9 Z630 9)⟩,⟨(R u32 Z1522 32),Z5742,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2235 75),(R (R Z6684 u54 54) u118 118),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3051 u121 121),Z7139,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z967,Z5062,Z7792,Z967⟩,⟨Z1752,Z5856,Z1752,Z1752⟩,⟨(R u112 Z2377 112),Z6821,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3261,Z7432,Z3261,Z3261⟩⟩,⟨⟨(R Z1144 u118 118),Z5306,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u69 Z1906 69),Z6130,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u113 Z2615 113),Z6940,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3517,Z7524,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3616,Z7544,Z186⟩,⟨Z1193,Z5379,Z1193,Z1193⟩,⟨Z1977,Z6294,Z1977,Z1977⟩,⟨Z2675,Z6965,Z2675,Z2675⟩⟩,⟨⟨Z386,Z3820,(R (R Z7625 u54 54) u118 118),Z386⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5564,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6486,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2965,Z7081,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u10 10),Z4803,Z7745,(R Z697 u10 10)⟩,⟨(R u32 Z1578 32),Z5784,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2286 112),Z6736,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3112,Z7159,Z3112,Z3112⟩⟩,⟨⟨Z1021,Z5143,Z7813,Z1021⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨(R u112 Z2432 112),Z6855,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3339,Z7468,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z3654,(R (R Z7560 u54 54) u118 118),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u32 Z1221 32),Z5415,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2013,Z6341,Z2013,Z2013⟩,⟨Z2797,Z6992,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3852,Z7652,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5652,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2171 74),Z6598,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2996 u121 121),Z7099,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z774,Z4857,(R (R Z7761 u54 54) u118 118),Z774⟩,⟨(R u32 Z1629 32),Z5814,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2329,Z6786,Z2329,Z2329⟩,⟨(R Z3153 u121 121),Z7401,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1040,Z5191,Z7829,Z1040⟩,⟨Z1846,Z6024,Z1846,Z1846⟩,⟨(R u112 Z2478 112),Z6873,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3434,Z7484,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z287,Z3703,Z7577,Z287⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5478,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2032 48),Z6410,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,Z7009,Z2833,Z2833⟩⟩,⟨⟨(R Z591 u10 10),Z3873,(R (R Z7668 u54 54) u118 118),(R Z591 u10 10)⟩,⟨(R u89 Z1497 89),Z5720,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2218,Z6645,Z2218,Z2218⟩,⟨(R Z3023 u51 51),Z7117,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z922,Z4923,(R (R Z7777 u54 54) u118 118),Z922⟩,⟨(R u96 Z1655 96),Z5836,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2348,Z6803,Z2348,Z2348⟩,⟨Z3211,(R (R Z7418 u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨Z1096,Z5265,(R (R Z7848 u54 54) u118 118),Z1096⟩,⟨Z1867,Z6088,Z1867,Z1867⟩,⟨(R u113 Z2552 113),Z6894,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,Z7502,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z3761,Z7606,(R u69 Z340 69)⟩,⟨(R u74 Z1347 74),Z5508,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2073 112),Z6454,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2885,(R (R Z7030 u54 54) u118 118),Z2885,Z2885⟩⟩,⟨⟨(R u69 Z646 69),Z4751,Z7684,(R u69 Z646 69)⟩,⟨(R u32 Z1533 32),Z5746,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),Z6696,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3066,Z7143,Z3066,Z3066⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5071,Z7796,(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5861,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2387 112),Z6825,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7446,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1148,Z5336,Z1148,Z1148⟩,⟨(R Z1918 u97 97),Z6137,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2628,Z6944,Z2628,Z2628⟩,⟨Z3524,Z7528,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3620,Z7548,(R (R Z190 u66 66) u67 67)⟩,⟨Z1198,Z5389,Z1198,Z1198⟩,⟨Z1989,Z6312,Z1989,Z1989⟩,⟨Z2679,Z6969,Z2679,Z2679⟩⟩,⟨⟨Z398,Z3824,Z7630,Z398⟩,⟨Z1404,Z5579,Z1404,Z1404⟩,⟨Z2150,Z6548,Z2150,Z2150⟩,⟨(R Z2971 u50 50),Z7086,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u74 Z715 74),Z4808,(R (R Z7749 u54 54) u118 118),(R u74 Z715 74)⟩,⟨(R u96 Z1599 96),Z5788,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2305,Z6741,Z2305,Z2305⟩,⟨Z3121,(R (R Z7163 u54 54) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z1025,Z5147,Z7817,Z1025⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨(R u112 Z2436 112),Z6859,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3357,Z7472,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z262,Z3661,Z7564,Z262⟩,⟨(R u96 Z1236 96),Z5422,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2017,Z6354,Z2017,Z2017⟩,⟨(R (R Z2810 u51 51) u53 53),Z6997,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z545 75),Z3859,Z7656,(R u75 Z545 75)⟩,⟨(R u96 Z1451 96),Z5679,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2178 74),Z6608,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3000,Z7104,Z3000,Z3000⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4868,Z7765,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5823,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2334,Z6790,Z2334,Z2334⟩,⟨Z3158,Z7405,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5208,(R (R Z7833 u54 54) u118 118),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1851,Z6050,Z1851,Z1851⟩,⟨(R u112 Z2482 112),Z6878,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,Z7488,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z300,Z3712,(R (R Z7592 u54 54) u118 118),Z300⟩,⟨Z1325,Z5483,Z1325,Z1325⟩,⟨(R u48 Z2044 48),Z6420,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2837,Z7016,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z606 74),Z3877,Z7672,(R u74 Z606 74)⟩,⟨(R u89 Z1504 89),Z5727,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2226,(R (R Z6656 u54 54) u118 118),Z2226,Z2226⟩,⟨Z3034,Z7131,Z3034,Z3034⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4957,Z7781,(R (R Z932 u66 66) u81 81)⟩,⟨Z1712,Z5845,Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z6808,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3234,Z7422,Z3234,Z3234⟩⟩,⟨⟨(R Z1119 u54 54),Z5271,Z7852,(R Z1119 u54 54)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R Z2574 u118 118),Z6899,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3765,Z7610,(R Z351 u67 67)⟩,⟨Z1378,Z5534,Z1378,Z1378⟩,⟨Z2086,Z6462,Z2086,Z2086⟩,⟨(R u49 Z2895 49),Z7036,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z654,Z4758,Z7733,Z654⟩,⟨(R u96 Z1547 96),Z5750,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z6712,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,(R (R Z7147 u54 54) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z990,Z5088,Z7800,Z990⟩,⟨Z1770,Z5866,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z6839,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7450,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1164,Z5351,Z1164,Z1164⟩,⟨Z1931,Z6141,Z1931,Z1931⟩,⟨Z2648,Z6949,Z2648,Z2648⟩,⟨Z3531,Z7532,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3572,Z7537,Z160⟩,⟨Z1184,Z5369,Z1184,Z1184⟩,⟨Z1957,Z6156,Z1957,Z1957⟩,⟨Z2664,Z6955,Z2664,Z2664⟩⟩,⟨⟨Z359,Z3774,(R (R Z7618 u54 54) u118 118),Z359⟩,⟨(R u89 Z1390 89),Z5541,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u9 Z2096 9),Z6472,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2910 49),Z7073,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R Z667 u73 73),Z4769,Z7738,(R Z667 u73 73)⟩,⟨(R u96 Z1558 96),Z5764,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),Z6722,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3103,Z7152,Z3103,Z3103⟩⟩,⟨⟨Z1009,Z5106,Z7805,Z1009⟩,⟨Z1796,Z5871,Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z6847,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3322,Z7455,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z3641,Z7553,(R u69 (R u65 Z226 65) 69)⟩,⟨(R u32 Z1209 32),Z5407,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z6323,Z1996,Z1996⟩,⟨(R u113 Z2724 113),Z6975,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3829,Z7645,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1420 32),Z5585,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2164,Z6572,Z2164,Z2164⟩,⟨Z2989,Z7091,Z2989,Z2989⟩⟩,⟨⟨Z740,Z4818,(R (R Z7754 u54 54) u118 118),Z740⟩,⟨(R u96 Z1604 96),Z5801,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,Z6746,Z2313,Z2313⟩,⟨Z3140,Z7168,Z3140,Z3140⟩⟩,⟨⟨Z1031,Z5168,Z7822,Z1031⟩,⟨Z1832,Z5996,Z1832,Z1832⟩,⟨(R u48 Z2471 48),Z6865,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3388,Z7477,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3670,Z7570,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5453,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2024,Z6374,Z2024,Z2024⟩,⟨Z2822,Z7002,Z2822,Z2822⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3864,Z7661,(R u75 (R Z561 u73 73) 75)⟩,⟨Z1466,Z5703,Z1466,Z1466⟩,⟨Z2183,Z6622,Z2183,Z2183⟩,⟨Z3009,Z7110,Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4900,Z7770,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5829,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,Z6796,Z2341,Z2341⟩,⟨(R Z3182 u54 54),Z7410,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u69 Z1071 69),Z5231,Z7840,(R u69 Z1071 69)⟩,⟨Z1858,Z6068,Z1858,Z1858⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6886,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3460,Z7494,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3722,Z7597,(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5489,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2058 112),(R (R Z6432 u54 54) u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2862 u54 54),Z7021,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u9 Z624 9),Z3886,Z7677,(R u9 Z624 9)⟩,⟨Z1512,Z5738,Z1512,Z1512⟩,⟨Z2232,(R (R Z6676 u54 54) u118 118),Z2232,Z2232⟩,⟨(R Z3047 u121 121),Z7136,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5053,(R (R Z7788 u54 54) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5852,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6814,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3252,(R (R Z7429 u54 54) u118 118),Z3252,Z3252⟩⟩,⟨⟨Z1138,Z5303,Z1138,Z1138⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6118,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6936,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3512,Z7511,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3613,(R (R Z7541 u54 54) u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z1189,Z5374,Z1189,Z1189⟩,⟨Z1972,Z6162,Z1972,Z1972⟩,⟨Z2672,Z6961,Z2672,Z2672⟩⟩,⟨⟨Z379,Z3797,Z7622,Z379⟩,⟨(R u89 Z1397 89),Z5560,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2110,(R (R Z6476 u54 54) u118 118),Z2110,Z2110⟩,⟨Z2958,Z7078,Z2958,Z2958⟩⟩,⟨⟨(R Z692 u10 10),Z4779,Z7742,(R Z692 u10 10)⟩,⟨(R u32 Z1575 32),Z5781,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2280 112),(R (R Z6726 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3108,Z7156,Z3108,Z3108⟩⟩,⟨⟨Z1017,Z5114,(R (R Z7809 u54 54) u118 118),Z1017⟩,⟨(R (R Z1814 u67 67) u97 97),Z5946,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2429 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3333,Z7459,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3647,(R (R Z7557 u54 54) u118 118),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1216 32),Z5412,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2006,(R (R Z6332 u54 54) u118 118),Z2006,Z2006⟩,⟨Z2787,Z6979,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z504 74),Z3842,Z7649,(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5621,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,Z6588,Z2168,Z2168⟩,⟨(R Z2993 u121 121),Z7095,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u75 Z763 75),Z4848,Z7758,(R u75 Z763 75)⟩,⟨(R u96 Z1608 96),Z5811,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,Z6781,Z2326,Z2326⟩,⟨Z3147,Z7172,Z3147,Z3147⟩⟩,⟨⟨Z1037,Z5185,(R (R Z7826 u54 54) u118 118),Z1037⟩,⟨Z1843,(R (R Z6012 u54 54) u118 118),Z1843,Z1843⟩,⟨(R u112 Z2475 112),(R (R Z6869 u54 54) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,(R (R Z7481 u54 54) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3684,Z7574,(R u69 Z281 69)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5464,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2028,Z6399,Z2028,Z2028⟩,⟨Z2830,Z7006,Z2830,Z2830⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z3870,Z7665,(R (R Z586 u10 10) u11 11)⟩,⟨Z1482,Z5712,Z1482,Z1482⟩,⟨(R Z2211 u11 11),(R (R Z6636 u54 54) u118 118),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3018,Z7114,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4910,Z7774,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5833,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,Z6800,Z2345,Z2345⟩,⟨Z3207,Z7415,Z3207,Z3207⟩⟩,⟨⟨(R u69 Z1088 69),Z5262,(R (R Z7844 u54 54) u118 118),(R u69 Z1088 69)⟩,⟨Z1864,(R (R Z6081 u54 54) u118 118),Z1864,Z1864⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6891,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3467,Z7498,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u69 Z329 69),Z3758,Z7603,(R u69 Z329 69)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5505,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2067 112),Z6444,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2872,(R (R Z7027 u54 54) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u9 Z631 9),Z4740,(R (R Z7681 u54 54) u118 118),(R u9 Z631 9)⟩,⟨(R u32 Z1523 32),Z5743,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,(R (R Z6686 u54 54) u118 118),Z2236,Z2236⟩,⟨Z3052,(R (R Z7140 u54 54) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z969,Z5064,Z7793,Z969⟩,⟨Z1755,Z5858,Z1755,Z1755⟩,⟨(R u112 Z2378 112),Z6822,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,Z7433,Z3262,Z3262⟩⟩,⟨⟨(R Z1145 u118 118),Z5309,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u69 Z1907 69),Z6132,(R u69 Z1907 69),(R u69 Z1907 69)⟩,⟨(R u113 Z2616 113),(R (R Z6941 u54 54) u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3519,Z7525,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3617,Z7545,Z187⟩,⟨Z1195,Z5381,Z1195,Z1195⟩,⟨Z1978,Z6298,Z1978,Z1978⟩,⟨Z2676,(R (R Z6966 u54 54) u118 118),Z2676,Z2676⟩⟩,⟨⟨Z389,Z3821,(R (R Z7626 u54 54) u118 118),Z389⟩,⟨(R u89 Z1401 89),Z5565,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6488,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R Z2967 u50 50),Z7082,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u74 Z702 74),Z4804,Z7746,(R u74 Z702 74)⟩,⟨(R u32 Z1580 32),Z5785,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z6738,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3115,Z7160,Z3115,Z3115⟩⟩,⟨⟨Z1022,Z5144,Z7814,Z1022⟩,⟨Z1819,Z5957,Z1819,Z1819⟩,⟨(R u112 Z2433 112),Z6856,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3341,(R (R Z7469 u54 54) u118 118),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z3656,Z7561,(R u69 Z244 69)⟩,⟨(R u96 Z1229 96),Z5416,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2014,Z6343,Z2014,Z2014⟩,⟨Z2807,Z6994,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3854,Z7653,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5658,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2172 74),Z6600,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z2997 u121 121),Z7100,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z777,Z4859,(R (R Z7762 u54 54) u118 118),Z777⟩,⟨(R u32 Z1631 32),Z5815,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2331,Z6787,Z2331,Z2331⟩,⟨(R Z3154 u121 121),Z7402,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1041,Z5192,Z7830,Z1041⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨(R u112 Z2479 112),(R (R Z6875 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3436,Z7485,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z288,Z3704,Z7589,Z288⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5479,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2038 48),Z6414,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2834,Z7010,Z2834,Z2834⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z3874,Z7669,(R u75 (R u74 Z593 74) 75)⟩,⟨(R u89 Z1498 89),Z5723,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2219 75),Z6647,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3025 u51 51),Z7128,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z924,Z4926,Z7778,Z924⟩,⟨(R u96 Z1656 96),Z5837,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),Z6804,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,Z7419,Z3222,Z3222⟩⟩,⟨⟨Z1100,Z5266,Z7849,Z1100⟩,⟨Z1868,Z6092,Z1868,Z1868⟩,⟨(R u113 Z2556 113),(R (R Z6896 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z7503,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z3762,(R (R Z7607 u54 54) u118 118),(R u69 Z341 69)⟩,⟨(R u74 Z1350 74),Z5513,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2074 112),Z6456,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u118 118),Z7031,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z647,Z4752,Z7685,Z647⟩,⟨(R u32 Z1534 32),Z5747,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),Z6700,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3067,Z7144,Z3067,Z3067⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5072,Z7797,(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5862,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2388 112),Z6826,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7447,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1154,Z5337,Z1154,Z1154⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨Z2645,Z6945,Z2645,Z2645⟩,⟨Z3525,Z7529,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3632,Z7549,(R (R Z191 u66 66) u67 67)⟩,⟨Z1199,Z5393,Z1199,Z1199⟩,⟨Z1990,Z6314,Z1990,Z1990⟩,⟨Z2680,Z6970,Z2680,Z2680⟩⟩,⟨⟨Z401,Z3825,Z7631,Z401⟩,⟨(R u75 Z1406 75),Z5580,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2153,(R (R Z6552 u54 54) u118 118),Z2153,Z2153⟩,⟨Z2984,Z7087,Z2984,Z2984⟩⟩,⟨⟨Z721,Z4812,Z7750,Z721⟩,⟨(R u96 Z1600 96),Z5791,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2309,Z6742,Z2309,Z2309⟩,⟨Z3124,(R (R Z7164 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z1027,Z5148,(R (R Z7818 u54 54) u118 118),Z1027⟩,⟨Z1824,Z5982,Z1824,Z1824⟩,⟨(R u112 Z2437 112),Z6860,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3359,Z7473,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z263,Z3663,Z7565,Z263⟩,⟨(R u96 Z1238 96),Z5423,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z6362,Z2019,Z2019⟩,⟨(R (R Z2813 u51 51) u53 53),Z6998,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z548 75),Z3860,Z7657,(R u75 Z548 75)⟩,⟨(R u96 Z1452 96),Z5682,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,(R (R Z6610 u54 54) u118 118),Z2179,Z2179⟩,⟨Z3002,Z7105,Z3002,Z3002⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4871,Z7766,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5824,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2335,Z6791,Z2335,Z2335⟩,⟨Z3164,(R (R Z7406 u54 54) u118 118),Z3164,Z3164⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5215,(R (R Z7834 u54 54) u118 118),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1852,Z6056,Z1852,Z1852⟩,⟨(R u112 Z2483 112),Z6879,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,Z7489,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z308,Z3713,Z7593,Z308⟩,⟨(R (R Z1330 u10 10) u25 25),Z5484,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2045 48),Z6422,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2838,(R (R Z7017 u54 54) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z618,Z3878,(R (R Z7673 u54 54) u118 118),Z618⟩,⟨(R u89 Z1505 89),Z5728,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u75 Z2228 75),Z6660,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3035,(R (R Z7132 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4971,(R (R Z7782 u54 54) u118 118),(R (R Z933 u66 66) u81 81)⟩,⟨Z1723,Z5846,Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z6810,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3235,Z7424,Z3235,Z3235⟩⟩,⟨⟨(R Z1121 u54 54),Z5277,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1873,Z6110,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z6900,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3501,(R (R Z7507 u54 54) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z353,Z3767,Z7611,Z353⟩,⟨(R (R Z1381 u11 11) u25 25),Z5536,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u9 Z2087 9),Z6463,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2898 49),Z7068,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u69 Z658 69),Z4760,Z7734,(R u69 Z658 69)⟩,⟨(R u96 Z1548 96),Z5751,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z6713,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z7148,Z3080,Z3080⟩⟩,⟨⟨Z992,Z5092,Z7801,Z992⟩,⟨(R (R Z1786 u33 33) u51 51),Z5867,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z6840,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7451,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1167,Z5355,Z1167,Z1167⟩,⟨Z1933,Z6142,Z1933,Z1933⟩,⟨(R (R Z2649 u50 50) u51 51),Z6950,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3533,Z7533,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40742 ok40742)
