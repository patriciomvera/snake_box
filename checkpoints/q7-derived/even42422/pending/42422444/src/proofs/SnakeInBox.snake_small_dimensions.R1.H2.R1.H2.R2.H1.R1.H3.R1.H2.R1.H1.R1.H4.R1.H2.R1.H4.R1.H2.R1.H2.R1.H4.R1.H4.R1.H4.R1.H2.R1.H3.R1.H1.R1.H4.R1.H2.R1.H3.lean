import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s24473 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 963865988708352046) (lf 1138823) (lf 1138823)) (node (lf 131403384971407) (lf 675621311321653268) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448525) (lf 1071967769371164722) (lf 14027448525) (lf 14027448525)) (lf 66528440393833)) (node (node (lf 7600770206283894702214) (lf 1117024659922944112) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642742935) (lf 9002749780780306956310) (lf 105015642742935) (lf 105015642742935)) (lf 8191327264458147414166) (lf 3424537)) (node (node (lf 84122774184073) (lf 6272631650169745866760) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 93465468026906) (lf 16980091053) (lf 16980091053)) (lf 14832738461) (lf 3490145)) (node (node (lf 8486285992611741450374) (lf 9076473702282449567758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 9224281854147646013476) (lf 50033081294923) (lf 50033081294923)) (lf 16846250187) (lf 1116982327987077144))) (node (node (node (lf 40133852274697) (lf 837769597188259894) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 738671706104954900) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 7748542346939895201862) (lf 119861130461395) (lf 119861130461395)) (lf 16846315739)) (node (node (lf 7674638256168252850316) (lf 666609719321985036) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825541145) (lf 9076563778673043652630) (lf 3825541145) (lf 3825541145)) (lf 14564384969) (lf 3162407)) (node (node (lf 85837127663781805736230924) (lf 765686706799460360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819226783) (lf 1126008766681628698) (lf 12819226783) (lf 12819226783)) (lf 14967038111) (lf 3424633)) (node (node (lf 101716168319113) (lf 7305649321597894688782) (lf 101716168319113) (lf 101716168319113)) (node (lf 14832738507) (lf 909818389160411174) (lf 14832738507) (lf 14832738507)) (lf 201218077605934) (lf 1134996726765027356))) (node (node (node (lf 13624270987) (lf 1080966176089964602) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 909808493555761172) (lf 1482805) (lf 1482805)) (lf 134704738771093) (lf 16846282975)) (node (node (lf 46732801155093) (lf 115459526295634) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 9076707893861119770646) (lf 34638576050203) (lf 34638576050203)) (lf 67626072694811) (lf 3522875)) (node (node (lf 999903581619609750) (lf 9076437672385918910476) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1671368) (lf 6272640672762163413028) (lf 1671368) (lf 1671368)) (lf 1777873) (lf 734172510832263184)) (node (node (lf 33538124898341) (lf 9224137726864941989902) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 9224317884044176670758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16174948529) (lf 783718705078321192))) (node (node (node (lf 918828892453707914) (lf 981897979403911246) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098979476296204436) (lf 82466727739414) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 119311441748167) (lf 3449251)) (node (node (lf 3691241495) (lf 666607514997129224) (lf 3691241495) (lf 3691241495)) (node (lf 4094124077) (lf 90166933094426) (lf 4094124077) (lf 4094124077)) (lf 8389369947) (lf 3457357)) (node (node (lf 3020234789) (lf 5534689832924518449166) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575462789254) (lf 891802890870865956) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16577781927) (lf 1134996725959720976)) (node (node (lf 26941189316623) (lf 945833994053369870) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 945849387216158762) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104933028021) (lf 837764099630121004)))) (node (node (node (node (lf 9597689991) (lf 1135002774548742190) (lf 9597689991) (lf 9597689991)) (node (lf 7010555477762724118670) (lf 9076473705580984451092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 1071972167417741362) (lf 14027432137) (lf 14027432137)) (lf 136905775554777)) (node (node (lf 9346855575561) (lf 6420151563962208682000) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974287311014) (lf 7453232285785140805654) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 9076798001593970114710) (lf 3375389)) (node (node (lf 7969714099905612644488) (lf 738665112659066888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341807) (lf 108856349179930) (lf 4228341807) (lf 4228341807)) (lf 6376087639) (lf 3244399)) (node (node (lf 26940786663461) (lf 765690004797341710) (lf 26940786663461) (lf 26940786663461)) (node (lf 181425459019851) (lf 9076743930354720194596) (lf 181425459019851) (lf 181425459019851)) (lf 16980517069) (lf 774708756574732316))) (node (node (node (lf 110511187370119) (lf 954863187500105782) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702697) (lf 738671709728833556) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 945864780378947654) (lf 1744981) (lf 1744981)) (lf 14020102025499227619420)) (node (node (lf 221205) (lf 945844442366623764) (lf 221205) (lf 221205)) (node (lf 12416639145) (lf 945838390623223830) (lf 12416639145) (lf 12416639145)) (lf 16711885013) (lf 3326247)) (node (node (lf 990895282853224596) (lf 1071931485487251464) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 401441) (lf 1098989367538040858) (lf 401441) (lf 401441)) (lf 778333) (lf 3539321)) (node (node (lf 828755251310133384) (lf 9002749776382260445198) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027432077) (lf 1098969576328544294) (lf 14027432077) (lf 14027432077)) (lf 132507191861423) (lf 819744752982736926))) (node (node (node (lf 24740957921293) (lf 963880282359513160) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 1098959680723894292) (lf 64324987412517) (lf 64324987412517)) (lf 9003002018649834406036) (lf 16577847487)) (node (node (lf 117110136316053) (lf 630578717978099720) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924949019) (lf 9224317875248083648534) (lf 67623924949019) (lf 67623924949019)) (lf 138003542139091) (lf 3473729)) (node (node (lf 270365) (lf 675616913275142156) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 747687705076613156) (lf 47834058006599) (lf 47834058006599)) (lf 1892515) (lf 783715955024183312)) (node (node (lf 95119232770189) (lf 78072305303566) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 9003083055948826001446) (lf 131405666967751) (lf 131405666967751)) (lf 16443662547) (lf 900812295390167080))) (node (node (node (lf 43432789811215) (lf 963886879429279828) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508519) (lf 82470351618070) (lf 65424767508519) (lf 65424767508519)) (lf 119311441649815) (lf 3178761)) (node (node (lf 118208171548823) (lf 6051207670890045292552) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074909) (lf 91262820859930) (lf 4094074909) (lf 4094074909)) (lf 6241820701) (lf 3359063)) (node (node (lf 98967322140834) (lf 9002677718788222386190) (lf 98967322140834) (lf 98967322140834)) (node (lf 48933166964745) (lf 1071946878650040356) (lf 48933166964745) (lf 48933166964745)) (lf 7584161833) (lf 774708756306296856)) (node (node (lf 61027123585067) (lf 1071934784022577166) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125265038) (lf 1107978974741200938) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135043461982863540) (lf 954857689941966892)))) (node (node (node (node (lf 10134610055) (lf 918833290969448500) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 765693303332225044) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 130849266532402) (lf 14027399313) (lf 14027399313)) (lf 136905708437720)) (node (node (lf 82209907429036952849055752) (lf 6420178589958019465240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1515577) (lf 9002758787979561713686) (lf 1515577) (lf 1515577)) (lf 8120901719) (lf 3490077)) (node (node (lf 32437673631771) (lf 9224110701968642834440) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 130849266090010) (lf 4228243487) (lf 4228243487)) (lf 6376054815) (lf 3441009)) (node (node (lf 57727112241161) (lf 945833992576516110) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995018) (lf 1107975676206317604) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 138554573144268) (lf 837759151358033948))) (node (node (node (lf 110512261243017) (lf 1116992774085738550) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 747678905359712276) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 1107994367903989830) (lf 14832804051) (lf 14832804051)) (lf 16980599029)) (node (node (lf 417815) (lf 137447141023770) (lf 417815) (lf 417815)) (node (lf 12416622745) (lf 1107967979624480790) (lf 12416622745) (lf 12416622745)) (lf 16711884953) (lf 3309867)) (node (node (lf 17044242358287) (lf 1107960283043528712) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 1108000964973576218) (lf 1564849) (lf 1564849)) (lf 778273) (lf 3391869)) (node (node (lf 163830319906859) (lf 7453232281387094294542) (lf 163830319906859) (lf 163830319906859)) (node (lf 14832738445) (lf 9002902911963730853926) (lf 14832738445) (lf 14832738445)) (lf 13577380161132323209296) (lf 927831144039825438))) (node (node (node (lf 112710479093899) (lf 1135017068199903304) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 7748542319452104507412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 47834326425623) (lf 137455464202430)) (node (node (lf 116560313385109) (lf 639585917232857096) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001394393259) (lf 9003083047152732979222) (lf 138001394393259) (lf 138001394393259)) (lf 999920078253867210) (lf 3211591)) (node (node (lf 1319069) (lf 747674507313201164) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 765702099962249252) (lf 118211393167559) (lf 118211393167559)) (lf 133056612319394) (lf 900809545336029200)) (node (node (lf 11879686285) (lf 7748524301755060109326) (lf 11879686285) (lf 11879686285)) (node (lf 131405532717255) (lf 93465468092458) (lf 131405532717255) (lf 131405532717255)) (lf 2007157) (lf 963862690173468712))) (node (node (node (lf 1216014783430770703) (lf 1135023665269669972) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65424633258023) (lf 1125982378402201622) (lf 65424633258023) (lf 65424633258023)) (lf 122609976631447) (lf 3375377)) (node (node (lf 963857191877664902) (lf 7453160220494521352200) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107741) (lf 1071947978161569818) (lf 8389107741) (lf 8389107741)) (lf 14832853205) (lf 3539287)) (node (node (lf 161631296618535) (lf 6272568603073497448462) (lf 161631296618535) (lf 161631296618535)) (node (lf 14564270279) (lf 7453376408669798318116) (lf 14564270279) (lf 14564270279)) (lf 66527500509225) (lf 837759151089598488)) (node (node (lf 97318524510375) (lf 9076870019049658892302) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465225) (lf 945864778902454322) (lf 5436465225) (lf 5436465225)) (lf 66528440148023) (lf 1116987276527599660)))) (node (node (node (node (lf 13355901063) (lf 981883685752750132) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 81370839990292) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 1099009158747635762) (lf 50033618231379) (lf 50033618231379)) (lf 2056315)) (node (node (lf 114908697059465) (lf 8043618178033072422952) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 7748398205363540017174) (lf 8120639543) (lf 8120639543)) (lf 8120901705) (lf 3440927)) (node (node (lf 15944730714125) (lf 747672311913824264) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 909835981346619418) (lf 1564859) (lf 1564859)) (lf 1827035) (lf 3539313)) (node (node (lf 89464347826477860678565896) (lf 1125977980355690510) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432139) (lf 7305676356389798494246) (lf 14027432139) (lf 14027432139)) (lf 138554572898476) (lf 954852741669879836))) (node (node (node (lf 900812294652502150) (lf 927843788759089210) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16174686353) (lf 765693303869227028) (lf 16174686353) (lf 16174686353)) (node (lf 14295916693) (lf 1098993765584797778) (lf 14295916693) (lf 14295916693)) (lf 1139548161054572732)) (node (node (lf 679987) (lf 91266444738593) (lf 679987) (lf 679987)) (node (lf 16711622809) (lf 9076689879462610255894) (lf 16711622809) (lf 16711622809)) (lf 67626206978123) (lf 3359031)) (node (node (lf 86441664369572614550765582) (lf 639588116256112652) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 137447141605402) (lf 1515697) (lf 1515697)) (lf 1827033) (lf 3506557)) (node (node (lf 8633859947400709554314) (lf 765690005334343694) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232104534031) (lf 9002920926362240368678) (lf 52232104534031) (lf 52232104534031)) (lf 13577380161131920359472) (lf 1080953531370700830))) (node (node (node (lf 112711552966797) (lf 1080976071694614604) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 9224470996535902896148) (lf 134702322458773) (lf 134702322458773)) (lf 65426780905495) (lf 1056893)) (node (node (lf 2080579607) (lf 666607513386516488) (lf 2080579607) (lf 2080579607)) (node (lf 137451571470506) (lf 90163309215770) (lf 137451571470506) (lf 137451571470506)) (lf 1126021967331868874) (lf 3539273)) (node (node (lf 1368227) (lf 76972793675788) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 8781415881189735350308) (lf 127008023109831) (lf 127008023109831)) (lf 16577847527) (lf 963859940119330832)) (node (node (lf 6936768500368374268044) (lf 7748542316153569624078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532717199) (lf 891806191687614506) (lf 131405532717199) (lf 131405532717199)) (lf 8389566517) (lf 1134999476013858856))) (node (node (node (lf 96217938911371) (lf 1135024764781297750) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 7305649325995941199894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 135804653068487) (lf 3490065)) (node (node (lf 84626873552489231146975240) (lf 738665108095582216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058221) (lf 93461844148250) (lf 12685058221) (lf 12685058221)) (lf 14832804045) (lf 3375457)) (node (node (lf 127005875314855) (lf 7748308128972945932302) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399305) (lf 9002902910864219226148) (lf 14027399305) (lf 14027399305)) (lf 1925291) (lf 954852741401444376)) (node (node (lf 131403519221903) (lf 675621309711040532) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 1107994367903711282) (lf 5436448785) (lf 5436448785)) (lf 136905775308983) (lf 900815593925050414))))) (node (node (node (node (node (lf 1335431) (lf 981880387217866798) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 7453160227091591118868) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 1098989367538040882) (lf 14027448521) (lf 14027448521)) (lf 113643749955258445950812216)) (node (node (lf 7600842263877932630150) (lf 1135039058432458864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802505322663) (lf 9076536757075279380502) (lf 135802505322663) (lf 135802505322663)) (lf 9076798002144061571222) (lf 3473689)) (node (node (lf 101715094462613) (lf 738665109035188232) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 1071950177184858138) (lf 16980091037) (lf 16980091037)) (lf 16980353181) (lf 3514795)) (node (node (lf 8486322021408760414342) (lf 9224047654872394416142) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1486237360290627659) (lf 945846088681275428) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 16846250155) (lf 1134996726496591896))) (node (node (node (lf 40134926016521) (lf 900819991971561526) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 7305649324896429572116) (lf 7583703081) (lf 7583703081)) (node (lf 133055269994707) (lf 909835983359918150) (lf 133055269994707) (lf 133055269994707)) (lf 16846250203)) (node (node (lf 7674638256168252850312) (lf 78073982828558) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639529) (lf 9224137731262988501014) (lf 8120639529) (lf 8120639529)) (lf 16711885015) (lf 3211559)) (node (node (lf 121506572181645) (lf 765686710423339016) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 945866977925742618) (lf 1564847) (lf 1564847)) (lf 1827023) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 7748371179367729233934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 945847186716246054) (lf 13758980237) (lf 13758980237)) (lf 132507192058031) (lf 756694358199435294))) (node (node (node (lf 13624500363) (lf 1116994973108994106) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 945837291111596052) (lf 33538661834789) (lf 33538661834789)) (lf 16443482325) (lf 16846282943)) (node (node (lf 46732801187861) (lf 1098993768604794962) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450027) (lf 9224281846451064619030) (lf 67624193450027) (lf 67624193450027)) (lf 67626072629275) (lf 3375425)) (node (node (lf 999903581619609742) (lf 6051198665889813790732) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1736904) (lf 747687701452734500) (lf 1736904) (lf 1736904)) (lf 999920078052524192) (lf 734173610343907344)) (node (node (lf 24741897609229) (lf 891790796242960398) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 1071947978162110502) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507124760752) (lf 810740302842593320))) (node (node (node (lf 918828892453732493) (lf 1080977171206242382) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098981675319459988) (lf 891795194289274902) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 135804250415315) (lf 3482023)) (node (node (lf 5838725143) (lf 666607518621007880) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 1071946878649925658) (lf 4094124061) (lf 4094124061)) (lf 6241869853) (lf 3359055)) (node (node (lf 3557105701) (lf 6051198666989325418510) (lf 3557105701) (lf 3557105701)) (node (lf 1035945575865442438) (lf 909817289648783396) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15503777959) (lf 734172511369134104)) (node (node (lf 34637770743847) (lf 8781596013080202592270) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 9224317886243199926314) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641074869) (lf 900814494413422636)))) (node (node (node (node (lf 10134560903) (lf 819754099167117364) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715651750) (lf 9224047658170929299476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948557) (lf 1098993765584617522) (lf 16174948557) (lf 16174948557)) (lf 136905775554745)) (node (node (lf 82209907356971112272592904) (lf 7600743184681767469072) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287310998) (lf 7748380190965030502422) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1777753) (lf 3391773)) (node (node (lf 7969822190145161576596) (lf 8781388844198808289288) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4228341791) (lf 111055640870938) (lf 4228341791) (lf 4228341791)) (lf 6376087631) (lf 3309935)) (node (node (lf 31338833174565) (lf 78068681228302) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416455883) (lf 9224317882944665042980) (lf 120410416455883) (lf 120410416455883)) (lf 16980517037) (lf 783715955829489692))) (node (node (node (lf 92919001391241) (lf 963870386754863158) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702673) (lf 9002749779680795328532) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400632852) (lf 9224317901636362715206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852675792889672658288700)) (node (node (lf 417813) (lf 10804936730) (lf 417813) (lf 417813)) (node (lf 12416639129) (lf 82470351814678) (lf 12416639129) (lf 12416639129)) (lf 14564368537) (lf 3522857)) (node (node (lf 990895282853224588) (lf 1098953083654127624) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 1126010965704917018) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 778329) (lf 3187075)) (node (node (lf 828759099802173576) (lf 9076536752677232869390) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1810637) (lf 1107976775717503014) (lf 1810637) (lf 1810637)) (lf 16040714415) (lf 837759151492251678))) (node (node (node (lf 42333143965709) (lf 981894680869027912) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 1107966880112853012) (lf 64324987412501) (lf 64324987412501)) (lf 1761367) (lf 16577716415)) (node (node (lf 117110136348821) (lf 5534662808028219293704) (lf 117110136348821) (lf 117110136348821)) (node (lf 67623924883483) (lf 1071939182069088278) (lf 67623924883483) (lf 67623924883483)) (lf 122610245066955) (lf 3506497)) (node (node (lf 270361) (lf 765688905285713932) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 8781397866791225835556) (lf 179225630408775) (lf 179225630408775)) (lf 1990891) (lf 810737552788455440)) (node (node (lf 11611234469) (lf 1071934784022134798) (lf 11611234469) (lf 11611234469)) (node (lf 114912858267791) (lf 891806189405749290) (lf 114912858267791) (lf 114912858267791)) (lf 16846348531) (lf 918826693899681832))) (node (node (node (lf 43433863553039) (lf 981901277938794580) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638307680295) (lf 1071939182068449302) (lf 34638307680295) (lf 34638307680295)) (lf 135804250415255) (lf 3211535)) (node (node (lf 118209782161559) (lf 6124994647185017716744) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107765) (lf 909818389160312858) (lf 8389107765) (lf 8389107765)) (lf 8389369933) (lf 3408215)) (node (node (lf 98967590576290) (lf 675618011176157198) (lf 98967590576290) (lf 98967590576290)) (node (lf 57729259986953) (lf 1098968476816916516) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 783715955561054232)) (node (node (lf 61026049810447) (lf 1098956382189453326) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 1125993373519118378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1117027414004367540) (lf 963864889196724268)))) (node (node (node (node (lf 11208351879) (lf 927840490224205876) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 81367216111636) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 134148204068914) (lf 16174948497) (lf 16174948497)) (lf 1121531563521802424)) (node (node (lf 79724190736521) (lf 7600770210677578252312) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 9076545764274534137878) (lf 3825655861) (lf 3825655861)) (lf 5973401625) (lf 3522845)) (node (node (lf 50029859676187) (lf 747672308289945608) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 134148203626522) (lf 12819325111) (lf 12819325111)) (lf 6375989279) (lf 3457393)) (node (node (lf 26940786647049) (lf 78072305106958) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212746) (lf 9003083054849314373668) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 138554573144236) (lf 900809546141335580))) (node (node (node (lf 756688309946753158) (lf 1135007172595253302) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16174686381) (lf 747678908983590932) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 945866979402203210) (lf 134705007206611) (lf 134705007206611)) (lf 139105067245757)) (node (node (lf 679959) (lf 137447611514906) (lf 679959) (lf 679959)) (node (lf 16711622837) (lf 1125982378402398230) (lf 16711622837) (lf 16711622837)) (lf 9150562459341049888920) (lf 3326251)) (node (node (lf 86440483642843358226989070) (lf 9003083039456151584776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548473) (lf 1126015363751493658) (lf 1548473) (lf 1548473)) (lf 761945) (lf 3416479)) (node (node (lf 163831125213227) (lf 747675610448707598) (lf 163831125213227) (lf 163831125213227)) (node (lf 1695823) (lf 9076689888258703278118) (lf 1695823) (lf 1695823)) (lf 13577380161132323209264) (lf 954852741804097566))) (node (node (node (lf 95118293082253) (lf 927853684363739212) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593222676) (lf 945837292588253204) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 65426781003799) (lf 137455464071358)) (node (node (lf 116560313417877) (lf 7305550239107557474312) (lf 116560313417877) (lf 116560313417877)) (node (lf 138001528610987) (lf 9076897045045469675542) (lf 138001528610987) (lf 138001528610987)) (lf 1126021967399051474) (lf 3227975)) (node (node (lf 1319065) (lf 9002758782482003574796) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 7305676355290286866468) (lf 127007486189767) (lf 127007486189767)) (lf 958569) (lf 918823943845543952)) (node (node (lf 12684992677) (lf 891790798524825614) (lf 12684992677) (lf 12684992677)) (node (lf 113813078204559) (lf 1071950177184923690) (lf 113813078204559) (lf 113813078204559)) (lf 68727597867093) (lf 981877088682983464))) (node (node (node (lf 96216999387275) (lf 981902377450422358) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258007) (lf 6125057705276382412822) (lf 65424633258007) (lf 65424633258007)) (lf 135804116164807) (lf 3408145)) (node (node (lf 963870386017198214) (lf 675614717875765256) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685107381) (lf 1098969576328445978) (lf 12685107381) (lf 12685107381)) (lf 14832853197) (lf 3359067)) (node (node (lf 161631833489447) (lf 675618012786769934) (lf 161631833489447) (lf 161631833489447)) (node (lf 13490512009) (lf 7748524313849688014884) (lf 13490512009) (lf 13490512009)) (lf 1958123) (lf 900809545872900120)) (node (node (lf 131403519221931) (lf 9224443971639603740686) (lf 131403519221931) (lf 131403519221931)) (node (lf 7583965263) (lf 108858631045170) (lf 7583965263) (lf 7583965263)) (lf 16712130791) (lf 810743601377476654)))) (node (node (node (node (lf 13356032135) (lf 1080962877555081268) (lf 13356032135) (lf 13356032135)) (node (lf 3288703017) (lf 1098959680723697684) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 1108016358136594482) (lf 120410953392339) (lf 120410953392339)) (lf 68727731871803)) (node (node (lf 114910844559503) (lf 630578723279699976) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639465) (lf 765694407004733462) (lf 3825639465) (lf 3825639465)) (lf 5973286937) (lf 3473695)) (node (node (lf 85835946946058649289785356) (lf 8781397851398063046664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292335) (lf 945864778902454298) (lf 12819292335) (lf 12819292335)) (lf 14967070879) (lf 3252619)) (node (node (lf 97318121824421) (lf 6125057700878335901710) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832738507) (lf 7453250308979743342630) (lf 14832738507) (lf 14832738507)) (lf 1957999) (lf 963859940924637212))) (node (node (node (lf 11476770955) (lf 954865386523361338) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 9002776801278559600660) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 1099009158747635816) (lf 134704470319253) (lf 134704470319253)) (lf 16846348527)) (node (node (lf 1220629) (lf 115459526115378) (lf 1220629) (lf 1220629)) (node (lf 9150418326558640242840) (lf 7748542320551616135190) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 51133398212635) (lf 3359035)) (node (node (lf 105014031999119) (lf 7305550241306580729868) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295642878112) (lf 1099009158747635738) (lf 855787295642878112) (lf 855787295642878112)) (lf 1827025) (lf 3539325)) (node (node (lf 8633913990596238000266) (lf 7453250295785603809294) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556239) (lf 9224281855247157641254) (lf 61028197556239) (lf 61028197556239)) (lf 16175194321) (lf 1116982328389730334))) (node (node (node (lf 774704907479523466) (lf 1117004868713644108) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 846777897163456660) (lf 738672804676976662) (lf 846777897163456660) (lf 846777897163456660)) (lf 103366625961301253300994070) (lf 1056889)) (node (node (lf 30238650343447) (lf 6051198663690790535176) (lf 30238650343447) (lf 30238650343447)) (node (lf 137451705688234) (lf 891802890870751258) (lf 137451705688234) (lf 137451705688234)) (lf 1810525) (lf 3195211)) (node (node (lf 1400995) (lf 1098955282677383180) (lf 1400995) (lf 1400995)) (node (lf 1035945575865450695) (lf 9002776810074652622884) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040911047) (lf 981874338628845584)) (node (node (lf 1433647) (lf 8781559984283183562766) (lf 1433647) (lf 1433647)) (node (lf 131406606491847) (lf 9224263843047671382058) (lf 131406606491847) (lf 131406606491847)) (lf 68727329169461) (lf 783720904101576748))) (node (node (node (lf 113810124955787) (lf 1080983768276009050) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107859607) (lf 7748371183765775745046) (lf 101717107859607) (lf 101717107859607)) (lf 122609976533143) (lf 3522833)) (node (node (lf 84628054252200188107210772) (lf 74770146344968) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 891806189405683738) (lf 12685058205) (lf 12685058205)) (lf 16980353237) (lf 3408225)) (node (node (lf 100617059360903) (lf 675618016410648590) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564270217) (lf 7748542328248197529636) (lf 14564270217) (lf 14564270217)) (lf 16846282987) (lf 963859940656201752)) (node (node (lf 105015105904807) (lf 6051207677487115059220) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965257) (lf 1126008766681628722) (lf 7583965257) (lf 7583965257)) (lf 16577650871) (lf 918829992434565166))))) (node (node (node (node (node (lf 1335435) (lf 1080959579020197934) (lf 1335435) (lf 1335435)) (node (lf 131404458746023) (lf 8781325800401094754324) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 1126010965704917042) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445145505848)) (node (node (lf 7600842271574514024582) (lf 1135043456478969976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135801968320663) (lf 747680004871340054) (lf 135801968320663) (lf 135801968320663)) (lf 9076770979996205891734) (lf 3490073)) (node (node (lf 119307280507017) (lf 7453223270889304653832) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564735) (lf 1098971775351734298) (lf 1564735) (lf 1564735)) (lf 9298154428528259072156) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 738668406630465550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 181424653697099) (lf 8781596025174830497828) (lf 181424653697099) (lf 181424653697099)) (lf 15772246187) (lf 734173611149213724))) (node (node (node (lf 40134926082057) (lf 918834390481076278) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 7453223277486374420500) (lf 7583703057) (lf 7583703057)) (node (lf 133055538430163) (lf 9076707920249398837318) (lf 133055538430163) (lf 133055538430163)) (lf 16846119099)) (node (node (lf 7674638256168252833928) (lf 88520618360852) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639513) (lf 891795194289471510) (lf 8120639513) (lf 8120639513)) (lf 14564384921) (lf 3227943)) (node (node (lf 121508719730837) (lf 909801896485994504) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564831) (lf 111057654333466) (lf 1564831) (lf 1564831)) (lf 14966972575) (lf 3473785)) (node (node (lf 828759099802173604) (lf 738668411193950222) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1712333) (lf 91266444836902) (lf 1712333) (lf 1712333)) (lf 16175194319) (lf 783715955963707422))) (node (node (node (lf 909820592747806859) (lf 1135009371618508858) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 33538661834773) (lf 81370840186900) (lf 33538661834773) (lf 33538661834773)) (lf 14832803989) (lf 16846151871)) (node (node (lf 99516339658901) (lf 135247849914401) (lf 99516339658901) (lf 99516339658901)) (node (lf 32439015923739) (lf 945838392099880982) (lf 32439015923739) (lf 32439015923739)) (lf 104576584825608357357895706) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 666609714020384780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1736908) (lf 7305658340891777351716) (lf 1736908) (lf 1736908)) (lf 1925351) (lf 756694357259911184)) (node (node (lf 97318390292645) (lf 909805195020877838) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 1098969576328986662) (lf 114912858300615) (lf 114912858300615)) (lf 16577896691) (lf 819747502097350696))) (node (node (node (lf 1171471) (lf 1117005968225271886) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 909809593067192342) (lf 1499191) (lf 1499191)) (lf 119311441748119) (lf 3514795)) (node (node (lf 47832447049751) (lf 9002677715489687502856) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 1098968476816801818) (lf 8389107771) (lf 8389107771)) (lf 6241820749) (lf 3457359)) (node (node (lf 99517413531813) (lf 666610813532012558) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 945846087204618276) (lf 1646665) (lf 1646665)) (lf 1108016365720617126) (lf 734173610880778264)) (node (node (lf 25841409253391) (lf 9076743918260092289038) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781587041621250719886) (lf 1071950177185366058) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 139104664330421) (lf 918828892922937388)))) (node (node (node (node (lf 11208302727) (lf 837768497676632116) (lf 11208302727) (lf 11208302727)) (node (lf 8781442908838841073806) (lf 738671705165348884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432081) (lf 1108000964973576242) (lf 14027432081) (lf 14027432081)) (lf 136905775325369)) (node (node (lf 82209907429036952849072140) (lf 6198817656675055681552) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107986675685179542) (lf 747680008495218710) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 5973401685) (lf 3440925)) (node (node (lf 7969822190145161576584) (lf 9002749773083725561864) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 115454224252954) (lf 4228309039) (lf 4228309039)) (lf 6376087583) (lf 3342703)) (node (node (lf 22542605918217) (lf 891790796242763790) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 1071946878650482724) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16174915757) (lf 810737553593761820))) (node (node (node (lf 110511187435657) (lf 981884785264377910) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 9076536755975767752724) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230484) (lf 1071965570348154950) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 14020102025499227422780)) (node (node (lf 679957) (lf 8657453082) (lf 679957) (lf 679957)) (node (lf 16711622839) (lf 1071939182068645910) (lf 16711622839) (lf 16711622839)) (lf 16711885001) (lf 3195179)) (node (node (lf 8117414157133615890572) (lf 1071931485487693832) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564861) (lf 115455700910106) (lf 1564861) (lf 1564861)) (lf 778321) (lf 3219847)) (node (node (lf 828759099802157192) (lf 747675606824828942) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14832738445) (lf 7748524314949199642662) (lf 14832738445) (lf 14832738445)) (lf 8855513644349823500462) (lf 900809546275553310))) (node (node (node (lf 42334217707533) (lf 1080973872671359048) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 1125981278890770452) (lf 31339638464533) (lf 31339638464533)) (lf 65426915254295) (lf 16040845503)) (node (node (lf 98966516727957) (lf 639585915622244360) (lf 98966516727957) (lf 98966516727957)) (node (lf 94905178124558541550665754) (lf 1098960780235964438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 138003676356819) (lf 3522881)) (node (node (lf 270353) (lf 76969169600524) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 9002758795676143108132) (lf 179226167279687) (lf 179226167279687)) (lf 1925283) (lf 819744752043212816)) (node (node (lf 11611234445) (lf 1098956382189010958) (lf 11611234445) (lf 11611234445)) (node (lf 131405666967695) (lf 909820588183666730) (lf 131405666967695) (lf 131405666967695)) (lf 16577880275) (lf 927833893154439208))) (node (node (node (lf 43433863667727) (lf 1080980469741125716) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161715) (lf 1098960780235325462) (lf 65425170161715) (lf 65425170161715)) (lf 122609976631495) (lf 3244303)) (node (node (lf 118209782210711) (lf 675614714251886600) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 945847186716147738) (lf 4094009373) (lf 4094009373)) (lf 6241755165) (lf 3424599)) (node (node (lf 1368103) (lf 6051207674188580175886) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 1107975676205875236) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 66528037642281) (lf 810737553325326360)) (node (node (lf 61026049777679) (lf 1107963581578412046) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 9224443987032766529578) (lf 1712209) (lf 1712209)) (lf 1135041812513849524) (lf 981879287706239020)))) (node (node (node (node (lf 13355835527) (lf 954862087988478004) (lf 13355835527) (lf 13355835527)) (node (lf 3288719401) (lf 891794094777647124) (lf 3288719401) (lf 3288719401)) (node (lf 8855378520966094717072) (lf 135247849914418) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905708208312)) (node (node (lf 97316511015053) (lf 6715398552731947221016) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655849) (lf 765694403380854806) (lf 3825655849) (lf 3825655849)) (lf 8120901717) (lf 3359007)) (node (node (lf 50031738724379) (lf 7305658325498614562824) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 135247849472026) (lf 12819325103) (lf 12819325103)) (lf 14967070935) (lf 3482023)) (node (node (lf 57727112224777) (lf 1071934784021938190) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9076897052742051069988) (lf 1679437) (lf 1679437)) (lf 131957100478636) (lf 918823944650850332))) (node (node (node (lf 900803498022609030) (lf 900822190994817082) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879653521) (lf 8781397857995132813332) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785941) (lf 9076743951245441122378) (lf 121510330785941) (lf 121510330785941)) (lf 16980598973)) (node (node (lf 417819) (lf 91262820859937) (lf 417819) (lf 417819)) (node (lf 12416524441) (lf 7748524306153106620438) (lf 12416524441) (lf 12416524441)) (lf 1794139) (lf 3457327)) (node (node (lf 86441664369572614550798358) (lf 6051171644292049518604) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 130849266532378) (lf 1548465) (lf 1548465)) (lf 106390194915959185433296928) (lf 3441021)) (node (node (lf 163831125229611) (lf 8781397854696597929998) (lf 163831125229611) (lf 163831125229611)) (node (lf 61028197556295) (lf 7748542329347709157414) (lf 61028197556295) (lf 61028197556295)) (lf 13577380161132323012656) (lf 963859941058854942))) (node (node (node (lf 112710479126669) (lf 963882481382768716) (lf 112710479126669) (lf 112710479126669)) (node (lf 101716973625493) (lf 1098959680724336660) (lf 101716973625493) (lf 101716973625493)) (lf 52232641372183) (lf 137454927200446)) (node (node (lf 954862087519273109) (lf 639585920856735752) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 104466222637226) (lf 747687700647411738) (lf 104466222637226) (lf 104466222637226)) (lf 1126021967399051466) (lf 3342663)) (node (node (lf 1319057) (lf 765688905822715916) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 7748398213060121411620) (lf 113812943986823) (lf 113812943986823)) (lf 860197) (lf 927831143100301328)) (node (node (lf 11611185293) (lf 8781541969884674048014) (lf 11611185293) (lf 11611185293)) (node (lf 131406606491851) (lf 1098971775351799850) (lf 131406606491851) (lf 131406606491851)) (lf 68727597867061) (lf 1080956280485314600))) (node (node (node (lf 96217938927759) (lf 1080981569252753494) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 6272631657866327261206) (lf 65424633159703) (lf 65424633159703)) (lf 118211661586583) (lf 3440913)) (node (node (lf 963870386419851398) (lf 8781325793804024987656) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107373) (lf 1107976775717404698) (lf 12685107373) (lf 12685107373)) (lf 16980353243) (lf 3391835)) (node (node (lf 161631833538599) (lf 7305586271203111387150) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614601) (lf 891802893152731172) (lf 114912455614601) (lf 114912455614601)) (lf 2056427) (lf 918823944382414872)) (node (node (lf 97318524477583) (lf 9076897040647423164430) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465169) (lf 1071965570347876402) (lf 5436465169) (lf 5436465169)) (lf 16712130775) (lf 819750800632234030)))) (node (node (node (node (lf 1122313) (lf 1116991674574110772) (lf 1122313) (lf 1122313)) (node (lf 3288702993) (lf 6125057704176870785044) (lf 3288702993) (lf 3288702993)) (node (lf 133605361361107) (lf 1108019656671526962) (lf 133605361361107) (lf 133605361361107)) (lf 16980599003)) (node (node (lf 114908697043081) (lf 747672307484598280) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825639449) (lf 8781415873493153955862) (lf 3825639449) (lf 3825639449)) (lf 8120901657) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 9002758780282980319240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 108858631045146) (lf 12819292319) (lf 12819292319)) (lf 14967038159) (lf 3375481)) (node (node (lf 101716168335525) (lf 6272631653468280750094) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679563) (lf 765703203097755686) (lf 1679563) (lf 1679563)) (lf 62129856700463) (lf 981874339434151964))) (node (node (node (lf 13624254603) (lf 963872585778118714) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 9224137730163476873236) (lf 3691421747) (lf 3691421747)) (lf 16443449557) (lf 16846348511)) (node (node (lf 29139004497941) (lf 137447141163041) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 909809595080851478) (lf 33539064487979) (lf 33539064487979)) (lf 67626072694859) (lf 3391803)) (node (node (lf 122606218043535) (lf 8781289767206029213708) (lf 122606218043535) (lf 122606218043535)) (node (lf 14295867593) (lf 1126030756914511898) (lf 14295867593) (lf 14295867593)) (lf 1810649) (lf 3383707)) (node (node (lf 1417261) (lf 8781415869095107444750) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 8781596026274342125606) (lf 61028197523471) (lf 61028197523471)) (lf 16175194289) (lf 1134996726899245086))) (node (node (node (lf 918820095555379338) (lf 1135019267223158860) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098981675520925860) (lf 747680004065935382) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 103367511432038939215151126) (lf 1056881)) (node (node (lf 47830836387863) (lf 6124985639985762959368) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548349) (lf 909817289648668698) (lf 1548349) (lf 1548349)) (lf 6241869909) (lf 3293515)) (node (node (lf 1351717) (lf 1125976880844259340) (lf 1351717) (lf 1351717)) (node (lf 963883583378350214) (lf 9076563786369625047076) (lf 963883583378350214) (lf 963883583378350214)) (lf 16040911015) (lf 1080953530431176720)) (node (node (lf 26941189349415) (lf 9076707889463073259534) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439662223) (lf 7748542331546732412970) (lf 122609439662223) (lf 122609439662223)) (lf 139104664576213) (lf 810742501865848876))) (node (node (node (lf 113811198828687) (lf 1117012565295038554) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802102669479) (lf 738672809240461334) (lf 135802102669479) (lf 135802102669479)) (lf 135804116066455) (lf 3375385)) (node (node (lf 84628054252200188107210760) (lf 74773770223624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 909820588183601178) (lf 16980091061) (lf 16980091061)) (lf 14832803997) (lf 3440993)) (node (node (lf 127005875364007) (lf 8781325797102559870990) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819656) (lf 909817291662245924) (lf 972891882211819656) (lf 972891882211819656)) (lf 16040943819) (lf 981874339165716504)) (node (node (lf 131403384971431) (lf 6124994653782087483412) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436416017) (lf 945866977925742642) (lf 5436416017) (lf 5436416017)) (lf 9150697582724241866934) (lf 927837191689322542))))) (node (node (node (node (node (lf 10872766598) (lf 1116988376039227438) (lf 10872766598) (lf 10872766598)) (node (lf 131403384938639) (lf 9002686729286012026900) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 115455700910130) (lf 14027448465) (lf 14027448465)) (lf 113643749955257345633878072)) (node (node (lf 1187857) (lf 5829855753602429288464) (lf 1187857) (lf 1187857)) (node (lf 855785096552431766) (lf 7305658333195195957270) (lf 855785096552431766) (lf 855785096552431766)) (lf 9076798002144061472918) (lf 3522841)) (node (node (lf 119309428007063) (lf 7748371176069194350600) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228341815) (lf 1125993373518610458) (lf 4228341815) (lf 4228341815)) (lf 1826911) (lf 3211631)) (node (node (lf 1384489) (lf 747675606019424270) (lf 1384489) (lf 1384489)) (node (lf 181425459003467) (lf 9002956954059747770404) (lf 181425459003467) (lf 181425459003467)) (lf 16980467885) (lf 756694358065217564))) (node (node (node (lf 1188989886728896521) (lf 927841589735833654) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702701) (lf 7748371182666264117268) (lf 11879702701) (lf 11879702701)) (node (lf 133055538446547) (lf 9224281872839343685702) (lf 133055538446547) (lf 133055538446547)) (lf 9298289549712696230074)) (node (node (lf 188437) (lf 88520618557460) (lf 188437) (lf 188437)) (node (lf 12416639157) (lf 909809593067388950) (lf 12416639157) (lf 12416639157)) (lf 14564368585) (lf 3309863)) (node (node (lf 990879889489035404) (lf 74773770420232) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 499745) (lf 1071967769371164698) (lf 499745) (lf 499745)) (lf 1826975) (lf 3506553)) (node (node (lf 792726454291169416) (lf 8781388847497343172622) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027432077) (lf 1071947978161668134) (lf 14027432077) (lf 14027432077)) (lf 16175194287) (lf 810737553727979550))) (node (node (node (lf 1155085) (lf 927851485340483656) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 1071938082557018132) (lf 29140480991253) (lf 29140480991253)) (lf 16443416725) (lf 16577847519)) (node (node (lf 117108525703317) (lf 6124949611188743929864) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924949035) (lf 9076743922658138800150) (lf 67623924949035) (lf 67623924949035)) (lf 121510733439179) (lf 3440961)) (node (node (lf 270367) (lf 9002677717688710758412) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 7748380198661611896868) (lf 1630279) (lf 1630279)) (lf 1990887) (lf 774708755769425936)) (node (node (lf 103915460059301) (lf 945833992576712718) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405666967755) (lf 1107976775717945382) (lf 131405666967755) (lf 131405666967755)) (lf 16846332147) (lf 837761900606865448))) (node (node (node (lf 25840603766799) (lf 1135020366734786638) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 945838390623027222) (lf 31339772796967) (lf 31339772796967)) (lf 135804250415303) (lf 3547567)) (node (node (lf 100615985504407) (lf 9076464691784659927048) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 1125990074983677978) (lf 4094074925) (lf 4094074925)) (lf 8389369941) (lf 3391829)) (node (node (lf 94569275629730) (lf 666610817155891214) (lf 94569275629730) (lf 94569275629730)) (node (lf 57730333745223) (lf 90166933209124) (lf 57730333745223) (lf 57730333745223)) (lf 8121098345) (lf 756694357796782104)) (node (node (lf 61026049810471) (lf 9224317870850037137422) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297806) (lf 1098971775352242218) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135043461982863572) (lf 927836092177694764)))) (node (node (node (node (lf 13355786375) (lf 900818892459933748) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 747678904554307604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948553) (lf 1126015363751493682) (lf 16174948553) (lf 16174948553)) (lf 136905641107641)) (node (node (lf 82209907429036952849072136) (lf 9298086833846011674640) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974220062870) (lf 8781397859094644441110) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 5973401673) (lf 3473693)) (node (node (lf 7969822190145161560200) (lf 9076536749378697986056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4228309023) (lf 6979731482) (lf 4228309023) (lf 4228309023)) (lf 6376054863) (lf 3375473)) (node (node (lf 57727112241189) (lf 909805195020681230) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228362) (lf 1098968476817358884) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16980222125) (lf 819744752848519196))) (node (node (node (lf 110512261177481) (lf 1080963977066709046) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 9224110708565712601108) (lf 11879686313) (lf 11879686313)) (node (lf 14564368595) (lf 1098987168515031110) (lf 14564368595) (lf 14564368595)) (lf 14020102025498824769596)) (node (node (lf 221207) (lf 108860308766746) (lf 221207) (lf 221207)) (node (lf 12416622761) (lf 1098960780235522070) (lf 12416622761) (lf 12416622761)) (lf 14564270233) (lf 3244331)) (node (node (lf 1302559) (lf 1098953083654569992) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 1098993765584617498) (lf 1564857) (lf 1564857)) (lf 1056863) (lf 3375485)) (node (node (lf 32438747504683) (lf 7305658328797149446158) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679501) (lf 891803992664358950) (lf 1679501) (lf 1679501)) (lf 1974385) (lf 918823944785068062))) (node (node (node (lf 42334217805837) (lf 1117002669690388552) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 9002902902068126203924) (lf 64324987297813) (lf 64324987297813)) (lf 65426781003847) (lf 137455464202462)) (node (node (lf 116558702772373) (lf 6272532570977943535624) (lf 116558702772373) (lf 116558702772373)) (node (lf 94905178124558541550600218) (lf 1107967979624923158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 138003407855819) (lf 3547567)) (node (node (lf 1319071) (lf 1125976880844062732) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 9076545771971115532324) (lf 179226167328839) (lf 179226167328839)) (lf 1990819) (lf 837759150552727568)) (node (node (lf 11879686309) (lf 1107963581577969678) (lf 11879686309) (lf 11879686309)) (node (lf 122609439695047) (lf 945849385739501610) (lf 122609439695047) (lf 122609439695047)) (lf 16846315731) (lf 954855490918711336))) (node (node (node (lf 1216014783430656015) (lf 1117009266760155220) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 30239992635415) (lf 1107967979624284182) (lf 30239992635415) (lf 30239992635415)) (lf 135804653068499) (lf 3293455)) (node (node (lf 819742003801809030) (lf 7305586267904576503816) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8389107757) (lf 91266444738586) (lf 8389107757) (lf 8389107757)) (lf 8389369885) (lf 3473751)) (node (node (lf 30239724216359) (lf 6124994650483552600078) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399367) (lf 1125990074983792676) (lf 14027399367) (lf 14027399367)) (lf 62129453998121) (lf 819744752580083736)) (node (node (lf 91277957943850287122137102) (lf 9003083042754686468110) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465229) (lf 909835981346619442) (lf 5436465229) (lf 5436465229)) (lf 2023543) (lf 1080958479508570156)))) (node (node (node (node (lf 11208417415) (lf 963869287243235380) (lf 11208417415) (lf 11208417415)) (node (lf 3288719377) (lf 945837291111399444) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 137447141605426) (lf 1728595) (lf 1728595)) (lf 136905573990584)) (node (node (lf 114908697059469) (lf 7600842268271616311320) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 7305676347593705472022) (lf 3825655833) (lf 3825655833)) (lf 5973385241) (lf 3408159)) (node (node (lf 50031738740763) (lf 7748380183268449107976) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 137447141163034) (lf 12819325087) (lf 12819325087)) (lf 14967070927) (lf 3506545)) (node (node (lf 89464347826477860678582280) (lf 1098956382188814350) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1495245659191222284) (lf 9224471005331995918372) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 138554170245292) (lf 927831143905607708))) (node (node (node (lf 900812294115631238) (lf 918836589504331834) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16174686377) (lf 9002758786880050085908) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 1098989367538286666) (lf 16443416787) (lf 16443416787)) (lf 16980549853)) (node (node (lf 679963) (lf 91268122558502) (lf 679963) (lf 679963)) (node (lf 16711622825) (lf 891795196571336726) (lf 16711622825) (lf 16711622825)) (lf 51133398278171) (lf 3424565)) (node (node (lf 86441664369572614550798350) (lf 6124958620587021942796) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 134148204068890) (lf 1548449) (lf 1548449)) (lf 1827037) (lf 3473789)) (node (node (lf 8633913991695816810658) (lf 9002758783581515202574) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 43435743043599) (lf 909818391173873702) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279995991730552880) (lf 981874339568369694))) (node (node (node (lf 112711552868493) (lf 981896879892283468) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915996881045) (lf 9003083046053221351444) (lf 103915996881045) (lf 103915996881045)) (lf 65427317907479) (lf 135255903944894)) (node (node (lf 1237015) (lf 9002650693891923230728) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261226) (lf 765702099425329178) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1126020867820241098) (lf 3424585)) (node (node (lf 1351843) (lf 9224137725765430362124) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 765702103586127908) (lf 127008023060679) (lf 127008023060679)) (lf 958501) (lf 954852740864573456)) (node (node (lf 12684992653) (lf 9076689875064563744782) (lf 12684992653) (lf 12684992653)) (node (lf 122609439694991) (lf 1107978974740758570) (lf 122609439694991) (lf 122609439694991)) (lf 66528305913909) (lf 1116985077504344104))) (node (node (node (lf 113810124972175) (lf 1117010366271782998) (lf 113810124972175) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 738672805616582678) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 135804116164759) (lf 3457297)) (node (node (lf 1253401) (lf 9002686722688942260232) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 1125991174495322138) (lf 12685107357) (lf 12685107357)) (lf 14832853149) (lf 3318163)) (node (node (lf 100617059377319) (lf 7453160223793056235534) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502125705) (lf 8781541981979301953572) (lf 119310502125705) (lf 119310502125705)) (lf 1925323) (lf 927831143637172248)) (node (node (lf 131403519221927) (lf 9224480000436622770190) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965261) (lf 1098987168514752562) (lf 7583965261) (lf 7583965261)) (lf 16712130743) (lf 837765199141748782)))) (node (node (node (node (lf 22541666230281) (lf 1135006073083625524) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703085) (lf 6272631656766815633428) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954121427) (lf 1126034055449444402) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16980598971)) (node (node (lf 114910844559497) (lf 74773770280968) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639541) (lf 9002776802378071228438) (lf 8120639541) (lf 8120639541)) (lf 14564384981) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 9076545756577952743432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 1098987168514752538) (lf 1564855) (lf 1564855)) (lf 1827031) (lf 3408249)) (node (node (lf 92919941079177) (lf 738668407570071566) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 891803990382493734) (lf 13758980237) (lf 13758980237)) (lf 1648379043718479918) (lf 1116982328255512604))) (node (node (node (lf 11476787339) (lf 981886984287633466) (lf 11476787339) (lf 11476787339)) (node (lf 3959857203) (lf 891794094777843732) (lf 3959857203) (lf 3959857203)) (lf 14564368533) (lf 16846348479)) (node (node (lf 46731190542357) (lf 1071967769371164705) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 9002920917566147346454) (lf 34638576115755) (lf 34638576115755)) (lf 50033349713947) (lf 3506491)) (node (node (lf 999887088878010510) (lf 9002650696090946486284) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 14228750536) (lf 1126034055449444378) (lf 14228750536) (lf 14228750536)) (lf 1810641) (lf 734170311808974864)) (node (node (lf 26941055131685) (lf 9002776797980024717326) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 9076743931454231822374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507191877809) (lf 774711505823563816))) (node (node (node (lf 918828891648401546) (lf 963883580894396494) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675520925844) (lf 765694402843852822) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 103367511432038939215052822) (lf 3350935)) (node (node (lf 47832447000599) (lf 6272559592575707807752) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124085) (lf 945846087204503578) (lf 4094124085) (lf 4094124085)) (lf 6241869901) (lf 3342667)) (node (node (lf 29140078370853) (lf 891789699013197836) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 9224137738959569895460) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577781959) (lf 1116982327450206224)) (node (node (lf 26941189349391) (lf 9224281842053018107918) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491791) (lf 9224281857446180896810) (lf 131406606491791) (lf 131406606491791)) (lf 139104933028053) (lf 819749701120606252))) (node (node (node (lf 6420178585566483398790) (lf 1135026963804553306) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135802102669463) (lf 8781388851895389683734) (lf 135802102669463) (lf 135802102669463)) (lf 9076798002144061571270) (lf 3408153)) (node (node (lf 84628054252200188107194376) (lf 6125057697579801018376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12684992669) (lf 945849385739436058) (lf 12684992669) (lf 12684992669)) (lf 16980353229) (lf 3473761)) (node (node (lf 6715398561535624495238) (lf 9002686725987477143566) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 9002920925262728740900) (lf 1663051) (lf 1663051)) (lf 16040943787) (lf 1080953530968047640)) (node (node (lf 131404458746027) (lf 6272568606372032331796) (lf 131404458746027) (lf 131404458746027)) (node (lf 7583965201) (lf 111057654333490) (lf 7583965201) (lf 7583965201)) (lf 2039929) (lf 954858789453594670))))))
set_option maxRecDepth 524288 in
private def p24473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2415580f099ab07940d84ccd8af615740ac8c9c84af095c0b5471f8e3e1cac31541f78aba07dc0cd8180875b0eb41a24cc7889e114c53c4cb9862233aa634c101019d224e01680a29123088c666468b82921a2a08dc14902351cc632c873084a70ba4129473d8292331a399c89111251c8e0a48c688e2b197467b47058cb63352381c14b19c91bfe32c8cf28d9f052465c46078cb6181a302c65b0c09047e0a4811e823b052408e412182920482045c14d0115180e32d860281230534048408d829a02322d9c65d0b6516c632e85b08b7319742dc40ff829603fa07dc14b01f503e60a580f881fb052c07e462b8cb218aa317c6590c5d18a632c86288c5b196431645b58cba16d2360c6cf0d811a4e36786928d3b1c0c34e46e58e2a1b92370c7150dc11ad638a86b48ddb1c8c37646f58e661bd235ec7330d791bce39e86f28a6b1c1429a46fd8dfe14d237dc6fd0a691be637d85348d971be429a432b8d960caa364c6c9065504d60a38134826f051c09b4133828e04ca047c14d011d04e60a3813899cf0fec68048978a2e225a670c15519f1337e0a98cde99b30bac6704caf829a3362271c4e319cd321632e8cae989300646244c71855e3212052c1550149028e0aa80a281430554050412782a2049a095c151025505160a781448283053c0a041b782b606da61fc65d187d043e0a9810e8213054c084410b82a6042a0bfc15902fd06060ac8180830705640c1418582b206120b3c15702cd05ae0ab816a8287053c0a141bb82b606ea0dcc15b03711c6e01d871a81d7054c075405985fe0162390c04318e11b3619585350e421b32361c6c306552e6619586cf0d990fae00a836287cb07b40f58b98841f0fac29d83e4841b0834198820e9a1f173c2a8471b82b615e438d46f78af21542337c6f70cdd34361cf838e9a17003400346ef8dca1c54377471b839a06ea1a7c34f0da21ab2384c71b0e11342638d87090b411cb636d85a10e0f1cb438346d58daa05d2683c39d0719341613281749a070df41a045dd8bba1542680c65d044615bc2dc4cff8b3e0e1436e870a99fb147c23f48978802225a67dc40909e6150a2dbc65d0b6d33e620880a099ef08642da45e58bca33d627d8638825b05440964cf385e218b2678c6950cf903ae07582ab19bd33be250851d19db100c2a14ceb828e0fbc03686778a6a19dc09c4ce9822e186c11d8b1699cf052417181150239339624980dd01f5338e0a482ed0092048219bc337066a103402a80a499c3196427385db0c5d28fe124824f147d337e252810a99bb11241a146d98076001a33dc67b0d9e1b6266dc7170cf31c0c33c4cd9844a0ffc046466582920bc427786651971335e1b9834099ab052c152849d01f632fc3034cc789de0bc466346918e061a42669c5c50aa133461b98038999f05642b18c7e8d3f172462246678cce1a7a666c56d0546332e63185b899930dcc01b4cc7823a199634886650e7218ba398c2f109de18ac3988602998b010c0034cc3853e052424e80bd01f51b1e19580fd0d8e1a06391868099831b1c1954ca7994e0caa33ac14b01fe024434087230ce91ae639e86b8997f1c9c342c7030d0932c60208cb0997b055c0034cbb81d6043265cc2f1024119de34a86f88cc7198c33b4cb78e1e1a5639e86948d6f067c0b442518d6e09420b4c15702d132d606585e69967111c1a242538292094a389c26b18c91c4633187128daf1b5c39187109963004c00346ab8cce1aaa657c22507fe16e2398c71f0e571ccc39846b78d6e1c8c39a46878cce1a1a350c03f000d19a62ad8362804f009c350872b0cd132b600c83629957148c2a14ca986561814653c6610d8d1a2e3458120994712846514ca5893e0d0a651c40306a20df2650c2f7025305440944c9f992e1342620c339065e3102448c06b00d2224264ec5c70aa132462018517193232442a1838b1937129c1a24c9989e213cc1a2489787160f8a449c89300ce225a362c6c5065532462018c910a85325e21084230b9e135264ac4ab0685324e0ab8159034504fe0a7813e99230dc41f1435586aa001a390c6670e09198633087208d1714d434587330df5046e63d811a991f13f4646c501068901660a8850100b204aa373c7330dcd1c0633287010a69322e29c83e297032e2c25f8b80991315d42cb468d8aea16520b2c22f05f205940ec42538242094c34687230d6d321e2e58550990b0594641c2f904b932062558c7c98ff15d42a84c7d895e0d0a63dc691065619943654c7982ae09540ce816898ef15ec639410d82a60432335c66b0e5a1b6a63ac39d071d31ce2ad855098d30bc46344c6f8afe31ba336c0710d4a1c6c3364c718b0a0e4a637c5590aa131b623984268d771cf435d4c6b8ab62e32634c65909de0cac09086c518cf1ccc3454c658cba16dc631c32b0e261c543644c6188721092374c73d0dd11b8e39e86e298bf09640b54c5d8ab217f2359c1e50369197e32f86b298a30e2462881b498b7312c1a546a98cbe1aa236ac6a9069e197c36a4c5988ea006407a4c578016001a62ac1e70361314e0f6817498a31ac436ec6f70db9313e1da8c4d87120d3c625c6d10db5312623a8362988f004400346d18e5a1b42357c71b0d5d311623a842698871ab4351c72d0d4531060ac815b041130fe1fd82230ade16da61ec1770349) (q (ReplayFast.packedGroup 6 0x38526b8c5631ae1362615c8d88851f128c1474d91882636426c6c2b91b19378618c8de09a8b12bc6a24c5f82ae317a72ec1cb02d5396e20183409cb30ef40f686d49caf0cc419c828689b30ffc0468cdb1c75135e26c853709ad39562b082850309394e24c856b0c0913d627a86389ca3089c1044e4f83aa059a726c2df05261b222dbc59d0b6d392e114831b02ee0822724c339066a096a723c3990682100c1c74e45854a1812216c0bf01fe10b4373867e8d8f127415286c6999708941ff8cca9b73162c6dc816a9c87072c0db4e4180b6163c02e403d807a0e42360c6c10e75388e2bc80431c4515662ac8cd29c7f15646b24c6d8b9a31b271ec3d91c2538ee11285b4874715dc01e83a30721229605588a49c7315dc7114e37886e38d62e484249a330eec0f58d1899530a9424e8ca89c671c7c3034e31808e024213cc6c30d7209e2717c6fb0dda11726bcc65b054a12746bc86049c5b198c3644e2b81b60a5c68081389c5337d42a144f789ee04a22fcc4f70bf122e615880c9113f12ac087489d9172227c0c7889c917306340ca88b89c4f07ac2cf4e258072028a6e3c5851b8d110e11880a4887b10f422185429c470e741c84e218cd20e246994207850a081a335c3bb03da19aa70fc36108060d8a70ec2f904b51ac6180822703b106d635881b49c370e4420083929c3315d42e386310c4d385e0ea8e05075e16546dc85968def0dcc37b4e158a4e194a709c57d0725384627d84ff0689383e6ab8517072105562ae81fd0b59053e0aa814f002a0f4c0404e0d823a04d434a868899831a046604e0b85e218aa704c2af054e060a703c54b05f20bf42cb4e0583aa05aa6c1c4f10a2a360a701c4f70259380615381689bff00e401984a10822150a6fec22507fe16da244c3210a4e169c32b4485891214e42424dfb80ce0c4409c4df9854a180a6fbc39f068137d6253849f06c137ce29b853f07cd37c60e981cf067537be18f851f0bf6195a6f6c37106c1179617e85e49bd701041e9838e9a5b373c69685c29b6708b46da8dcf1b6537a66e785c3082600da643c561190d35b62be83d9071d300600b828103092fd620880a297df00345f782b102d12fbe0198ce11ad9270e4e18bf507760ef45f74bf598020edc5fa4de7864a149c0a14de58baa2aba4e1c9cb13860ed44e24de3839616526f0c5190c4a194a6efc4ad09520d0a6aac3231aa9377618f86529baf12846524ced868a0e441a084a70a2e13c467647218b0a371c390835f06c60e2628a83889ba30aac1434d6f8396165a0e4c1c91ade37440b582f31bad376e2bf81b89bb3156c2d64dd784520cea6eac5010259374e0b582af02cd06860d081689ba307246b782af02d536ce00d8db29b9f103c2e14db185fa36c26e6c19f1b95081e009855d040e06126e5c16705f205a26e4c01b06c536be2bc81c7066a05ac17e8dae9b8f010c1c74dc58946185a6e1c5230ca935562918d549a93158c6a44dc18a2e14742134dbf899e347a0f8c1f1046e08cc0c0800103710e262508cfa828b0eec1c440ed841e006c18e8525041e0f9c0a28563080603b41b0466b871219ac0384dbd881e0df26ddc15502a600340cf80329b17157c6c54db985fa16242f283449b6f164c2ca82fd09fe18e26dac4050b5208b42e14db38ac60d7a6d8c5451b5f165c6d6c5931b57102c2e14da98a4204fa6d3c51d0a85369626783908bf30bfc094428f8bf20a3a6d1c4a30c29120e24f841b0905368623b85cd0845367e15b86169b3b02f424980fa9b370c1c14986c49b330a7c2ea86029b2b147c6ca4d978a4203b418e81409b2b0c7c2fd86529aaf0e746ab4d9389620ae40874d91847202926c7c4a1095e03ca6c6c4b10215362e00c847d06c5362625886169b0f0ebc1a042db89e613e421242d9858e0b2c509426385b20cb416d426184c60ccc1304cb182b232c26c2c3d307251b660ad86d89b07106c268468f823e32bc331868e9b030a9424e86051aff16dc38887249afb0ed462d4d7b88720d1233dc67b06d935e633086fa9aef006c0c146b18d6201c26bac0210ce935ce1b283b718b7316c1c24d7180360d826b7c1c902cd35b6006819f0071199e09a86670a6933260078cc89ad7069401b4d69833e059a6b3c6d3069535962b985509a3334641c24d638af234e26b0c1ed02e11bde0078360839b056c37b403b8af2073401d81b89abf1cac37c4c85990a336c6574d5d833e35626adc5771a1b00f46864d59801a06026abc577071d35562d586569aa7049c09582fb01a1354629e85390956129464f4d4f89e213526a6c07d1a8d352e02080069a93006c0c24d478642050a6a2c031056a043a6a1c3710685350618d82ab05110f8629183e09a7f0b943158d3d8e561b1269dc31705a934e60ab85509a6f0bcc16a4d3585f2089c19d4d338ab60d7a698c4ab021534be227834c9a5b10141af4d2b855e06aa694c5ad0472020a68ccd190dbd349e2e78425084611842644d2587923452147c2ad0c250a36147832f0519348e21b83428993132426685429a4310dc1a24d1f8b9e109a358c66f0d61347605c80b315491b3616f86cc9a3709d40ba4d198cbe06c268bc373068534561b7835e9a2707ac0d84d1188020d02680c69d065533e60f2817499ef1b9437e4cf386860d0424f84f90a8533ae080803899cb) (ReplayFast.packedGroup 6 0x2eee0e78bba83631c2435783bd03d6389c0d885af1d813bde0788d6d8556043a1a9c15106e611d41ae83610a8e0d4c1a18c4505b610042178ef6990f09844064c738aea321a625c39d06890d4e1a9834098870e742bb8590917701046b648ab8ae631ca454c5770b2d009e01381728d43056c00886a0914b18c42f446b38b8616520a9cc430d6505460a988ab02a202dc45d415391520546452815102a610e4067438398960e0a460c39d068122a605c815102a602ac45480cf088e230267cc55d1185335666a8c43988633e2461c5731a712306461855311813d0e2e78ede914f0ebc0ec48a5914a229c05488aa914b02d4452443f887e11142a14f41856e08bc0d54d4b8012352a79fc4ab02113cf66ef86149e7712a42114185830a00340d64f39830608a40c249b5894a12ac2114991895626424d7c9b1136a0ed44d74f3785963cd61638ad898bb127c27d854298570cbc196825a827f0c74079813e984f0bf431c4c218282050c00880f29637195462e865282170ac4062810a9633002c077467b8932008c2b8867b011d1bd637a8b19184e308237ac6f51856130c58d46f5897e12f459044c58702137c37c86f509890db61a4836c87870d241e14197832e1aac3944f3382b20a1a798c771000d3cbe17f81d89e5b08c40ec4f2b8b9217b2794c7ab000d3c9e20685949e4b10341a04f1188263c42789c2fb1e253c8e22380d09e430e941a04f1f8ac6357271ac4331c692e061558b8099770aac65d4e77862204da714c2a71ced35262b985bd1b6d08161028c009a8f033406884fd02552e062528cba9323032408541ff9322276426189e683e707fc0f94add97022b9c56f84bd15b92e065c084c309822dea076c20f01da14946a38d48978338a41f44bbb846e059a575caeb17822bb42618bb495d72eec26084bd15d52eee5dd8af69b4f399c6d34d6f8af235ba1c5c4f30716135278ecaf102622a3a78dc2b101dd07160cd81c49d2301fc74880829e33004c0bf4f178826170a78ac50302553c4e06281289e2308e405041c5838a059a787c31b045a0cea786c4ad0c213c2e2e385ed0bce12b415986149e1316542c88f07860233d2782c5c9086e108a6d3c49f1b4d3c0e278849f0a2a150a77dcefb06853c0618e82889dff386c6558392973b17a42f385fd05f60a9c065825a968305640ab8b410aaa2e7277ec389073633bc1c94efb868a0e242124ef98a32109a77bc5170a853bd640788130692205a779c2fd04b9342e0ac8d0a97a707940f68bd29de306346b04eef84b205a2715c30f1c5532e62898cb8885b13a42164ccb8cba332a6aec00d1ab92fbe19c8bee8ccb19643324ed58ac23b5274fc0151d3d3a162ae8e848b6f0fcc2db4e0f8aee383a776c1e5134d39862578e609dd70ac412e4ee9851a1fd2662c15b19893b9e02c80d2990f056464341f383e60cea667c5c7199d3b9617a82d499a7056c6694ee38396317a770c3d10cd13b7e0ab8c7e98df056c6374edd8a2a134a1f5c3d307d5053e00a814e991318c46444edb8aae2f5276cc6310b253ae62e38eb89daf127c2fe4ed58506080c0c24ed38afa1562768c72b0c5d31be2e28c6e9d9f12fc5ef4c278982309a766c6310b213b2e11a80a29d930aa41444ec7864a195a762c039006a08d40d24ec38aea3272760c1bd0b293afe18c82d49d7b3aac70c4ebb8d46314a75cc6310bd93ade0e38c7906753ad61388c5299a715e46694eb38396059a758c4bd058e3142757c6e908bd2eee25f8bba9d4f36dc0b54dbb8a3e1952687c2731d4d15ee2bd8d0e9ad309bc1398bbe92230b1c48841c7838e095a6aecdbb1b9a35740cf8d69030605a4113831b1c120cea756c2c715ed34d67048d349d570c6432b4ea98bda179c1598da29c4315f47104ea794de09bc57a4b5f858a0b245af4ea58b02343a751c24b16f13a8619185ab1b8501c60f6807094970bcc12f43dd84ea292a1d8c3a907610f2e1ee83cb0a853a7e23c83dd06c53a7626886269d370c6c104414f87a6053c3904e9984de314a74bc2c917b53a562fe8e93863e370a626c3b718993a4629281409d1f00cc67080389d1b065c3558718947709241238a3a8de71bcc2624e8b8302061415481ac96872d9c0c88b429d130dec19f4e8786420502742c1fd03093a0e02d805f0a0204a21d8c3b10a853a0628b8d4e9cff11d41b04e7d846608e402f4e7b84ba0bec0674e7985e6097273bc3130675369e1c98e1b1b4d39d61a489749ce7146c09f4e71931e26541da898c9cdf25cc4b882c512d539ae7358969048e27324b0c0b101562582736c3230ca9075e0eb81d1067539ae124824f12c939a625280389c430f441c98e21071d399e27884f90721399625486109cc71294068447388e6108a730c4a506b538ae0a58e2a885b125c21646c782961b1a665c14d199532a60a58ca89123196c4484e4d860e39326bcc14b1af12fbe0cf8bee9b370b7c6cd41c9862a0722676cced071d397e2008e5a89b3089426c45b7843216da700c2a91c01383e1ce8e0e9b3b0a746ce473d8cb21cf2721c5791c85391624e8e449c770ffc71d4e0b89de382a0d4c4470685069e0d48339034d05562bf81549bf312746fc44838a2a120a6d2c5811b4933460078cd08dff13bc37f46cf89de1b3a72ac0171ca9053e020814e9b93158c6e44e15864a))) (q (ReplayFast.packedGroup 6 0x13c43ce84f91ede1e343d082eb060a08dc26d854f02b200142a6815702b606940d3832f05220aa415b82b5003a165c7b8878f0f3e17a406687631ef218b42ea849d00ba024c39a82091cd61984340878b1b3203f40f28273175110ce3d082371ede1e3429e854f02b2055c2f687991b3e33643cf8735053e125434081a5034e0ad400e8763018203fa182c23702b2055c15f42c19ede1e3408c853d0a6e153c2a6815702b638443d085910b2613e416d84f307420ec411785ed0f321e740ec85db05ea189c3c88f7d0c360b1460f42bf8666069208cce11023109de526824914b1075e16c883f098613045284163848e093c0618c03183e2c4c261886a823304641268276823f165c08dc15b05ea3afa08cc27709e204647b7854f0a9a189c08d87c30fb21e1c3e387d3022a186c58b82470492075a08dc54d09f2165c0c5818909e23dbc26d811b02c6207c3c6880d05e20c1415f854d0a9e189c160811f0cb20c143ce861b0c5a22f469e43058cb20524362872b18ce1bfc165811c823f1e8443f8149022a138c4568c7a823713e427881890316046c002854d0a9e189c7338f6f023e207c3d0884510fe091c127811516162c5c59f84bd08662c3208fc18b031213c427c8f6f09b6196408f814905e20c144068819022a186c37f8b170e760afc5cc43058cb2063c0c5818902b2056c123824f0c5e1cbc39b873b0dc61c445cc81e3058220fc41b87f7075a3944113859b00ca16cc42085a91072142c161c3ef07020f02160c2c105862c5a08fc00509e215347338f6f0f1a1e443ce8247049e186c6028b17183e12fc2198c0e823715342a786271ede136c182832d1ef2011c08d86b90cb2047c3c687910f3a0bac123824f0c3622f469e862e823f19647b784db02920bc4362872b18ce18bc37f811f0e47093c165880c8d733dbc26d881f0f42211443f82e9048e052408a88ad18f6047a08dc54d0a9e189c7b786b9103e1e84422887f05d2045408d88b3058e22b235ccf6f09b61964391878d0f221e74175861b0c5a1cec5cc88bd058a22c213bc55702323dbc13b86b90f861e1c06187ce8d73063c7b780ab0a9e17b460943ad82b2056c113820a84ef3dbc069854f0bda046452481d71ede153c2f6818f14a9075e0ab815b0fb21e1c7c68665058a011c0e187c70f7e0bd416a833103b104667b781190f861f643c381d70f9e030c2ed8f9483af3dbc08c87c30a7e14dc0ac8557075a04642ab81591f1a02d47c98a308233155c7c7853f0a6e056408c81d709f213c413b83ad848e10f45d442779ede136c2a781590a9a207c3c6881905e218bc39c8691023e011c0e187dd1ef20bd4313880d0c362bda0ebcf6f0a9e05642f68af282333e3c7b7854f02b2075c12382c50f1a203408c824d0bda0eb44a9424d82b6153427c831905aa0bd42cb41d781763dbc26d854f02b200142a6815b116e2ea445a85ed0bd210cc73384f909e22e8c5d085970b2212fc119879d10fe20641748119049a02f431789510efa1cbc39d805d1b1a364c15c86b901ae024c0eb8305173209dc10a882d1f2f3a6c4014f958a9e05642f680d3146d3e4e29f8537087d3e3e2ab8f8e9f2309244064f8f9ede14fc29b854f02b23e3c51b843d0bd93e3e7b7853f0a6e10fc0694f8d8fb21cf43c34ecf9d9e2f8a57fcafd097a2bfa4aecf8b12ba0b144a74f8b85960b1c4a64f89831e38ca7b7cf6f1f0f0eac1a24f8582223e0e1958f818d2204727bfc0670f1514161d585049e9f056c7a78afe967f056c08a8b3f160a0b1c5894f7d96522cbc25e8b3e9ef7012402587e49ef315340ab815b0b2208cc0ec4f77803a03f27bac003000a056c3be878305e218bc39c8691023e04547b9c2d51e611b3e0ad887d110a1b3c34887390dfe186430d82d710853dc60ad86190c360b5c3c845a982b2056c2d4820a9edf14fc29b8157087a10fc1304f6d82ae392218bc3171a6d28ae0ab8159034e1efc3b487f10fd2153c3ee85eb01a2175c06088e51456065452a4931923224c413889269ed70a8c2b686049ed308940474f67866a0ce412f4f658872054263bc00518ed346e68d866d826219b27b1c51709e210bc1e58543192234427b0c00106c635b62a38422895703c407a84ab1ad939fe00c8e7e9ebf04040784f5d8a060c0c09448e591ca240c486824b11b52396472892b049e2382472c249048e23927adc92f121209244934f59880233ca740c4231d02109a31bc6370bd93d5e05c8b0e9eab17247a9c43702a13d461d38cf29a8f0ccc1578d469e9f2ccc1638b0c9df7209c003415182a2108a6b9c34506860e546b9415182a23bea69ac1511a6907ce0a881f2887f054421f4c5d82a23172787c1511e1d369e0a88da69dff054477f4f0382a23c0a714c1511c513bf60a88efc978305445e04eb782a23ada1d8c15107610f2e0a883ca9c43054471041d782a2075a21ec151087937c60a88df09bff05446ff438982a20e220e4c15103911c860a8872099db05446764cf382a233ca693c1511a4d13260a884c899f7054467d4cef82a233ba648c151192132ae0a88caa8a8705442a1433b82a20cea1adc1511e9a0e3c1c9833d1e060d6a7a6c36f1e970e641a04f4982a20f3c1e8854309f63d221aac39d0002000c6ab835506813d262c885971e8f08cc6e74e3d808238f27a2c0570885) (q (ReplayFast.packedGroup 6 0x22c608c815702b6011c0ec812d0ed2013c3b148558232055c0ad83330672217c42a84eb07de18bc39b86e1072e011c0ec812d0fd6013c3cd4093803a0564148833301be124c3f480fd0cfe1cac31784eb09c213bc3e588570f2a05bc70187fb0126310237cc76f104a20cc4158827029613ac1f7865905d6124c76886f8915b1f643e987a319d21f1a3ffc119000600e401984110a860a443e1881f0cb21db40a5880b0a0e00740018159067a0dcc21b8811090a13ac079881701be124c07e86810fd21bec0b783ef07ee1fcc4098db510351fa65438a93089e2a2a129c60f05720adc30582b3055a094c1a247e18ece05bc3b5442d8fbe014c3c7425381a204640018039006610442a184fb003a17440ab815b05220ccc19c825303b237541b987e1090a03cc2168869105220543f487790f32037c05e815f13f510b600180f302ae1ffc216878f0f121e343cd815f0186037c4fd47ff82ae1db43b4877b0186057c5168cc7144d094e08c8003007200cc20885430ba20a44023805700aa024c62080d109f6000c01c801d02b20dcc3f0848501e6094c3ff8829102a1de4434879902de02f44564253800603cc0ac82530f161e3c3c6879b0ec605bc06188ad81be27f2129c4e9085a1db43b480c302be094a3f0c7cf0ece10b43c344858a422c64242473d82b23b2239ac5d7053e180a362c157018a096a21ac4350a76046429c8caa886b1b1405881b50e6a04f428f84348e6b1b14001851f036a001404284fd0e6a02d4537473581621b16001851f036a0014293808509fa2ac4332c0af162918de2938084836b147c0da854900060d8c5fc863701622ae20dac51f0e6a076c2a7873d076e217c28c842710c206d425f845114de18de29386c4836b18dc60686650d8a04bc0da82c5166119966068159051a1994563473d82ae26ac39e89e509f610dc2ab89f48e7b02e44e747358c6e153c39a81e5139e147c28c84270172279239ac54f0ffa0edc1da89f10c82147c28c89f7084e200c25e89e48bb7153c2ed46cf9eda05640ab815b1856082a362c00302b21ae607880f5055619ce18f82888ccb09bc413463782b6055c5ae855517d1176e25384a1084516ce266854d099233ec2dd85a98c3a164229bc119000615241b08d330a3a14161e485428a070ebc1a244fd800605640788d4101e913ee2a784230a2a1092271c54f0006152423683630a2e109a26dc1571506155456744358a9e146c2138a6f016e2b1a219c15902ae007400f82f487f30fe4275808d0c5a1cac33942f5834e1f0a061c0c301821d8a16dc003000a20fc0898f288583055c0ac81a6857f1f543eb856b0f9104fe1178c92824b21941a4884e823f04fc0a141198a9a3e1c27d84f9023e3e1c27d84f10232153c2a6815702b6189c15f82c105b6049409184c316a22d7c41f41259f0e13c471a84350a9a001473381250232055c5b18a2504962dfa16dcf8709e20afc71a84350a9e153427d8627024a04640ab8b6f145e092c5cb42c19f0e13c415f8e35086a049408c815715b22b941258a0c857f15340028f871cce13ec27881190a9e055c0ad8627057e20fc0b1824d16a20b2456b416382ae0b02092ce1102c604946468c99024a1412160cf37049b055c0ad8b6f16be2b9a092c1191ede153c2a6815709e213f4126880d024a189c16282c715cd0afe2a7854d02ae189c56e4125901a1e3440f854f0a9a206431381150c362c5a091c4c3059620fa08cc53f0a6e048c21f81230232058c0ad853f0a6e049421e8a3a824b048c08c81630a7e14dc0ad8a39049e10f45ea41238232058c0ad8123024a28ec13bcbd5049e28e2092cf6f0a9e18da091cf6f0a9a034c09181250a02140c7bc859682c73e1c7b7854d09f213ec27e84f1023e20643c6881f0a9e15340ad880d0c4e045430d8b068233323c08c411b9436091c58941199c2204647b7854f02b215340ab827709f216442cb82370236058c2f482b70349058e7b78163058238442a6827709e220642a7880d0c4e155c59f4277858238440b1811902b2055c0ad82db045e09dc15f81d884ef3dbc40a854f0bda207c29e8537008e0ec413b8d9f05e90b6e7b78163102a153c1608e110bda207c08c853d0fba0b6c6cf81c305eb1db440e80bf0ba6199216dcf6f02c604640698d45101e14f415a810f00561d2c1fe801d102a153c1608e110bda207c17884db0fba367c0e181bf103a02442e98ed10ce5075e0ab815b05ea07620b1c2c11c2204647b7853d0a6e153c2a6815702b610cc2c8859309f213cc1d883a1045e07642f682f503ae189c0b14277856a0014030805d045e00ac64941d79ede14f429b854f0a9a055c0ad85910b2613e416d84f307620e8411781d901a60bd4313827705b2075c422883b107e176c7be4433823205640ab823708660ad40d24433823208dc0ac8157034a0b042198e110f0602f414e8f6f019a04642a7815905520adc41988850bd212742ab8a49146e09bc1388cc3197e180a219c119046e0b047088f6f0a9e05642a68157034a0cbc19982b7056a17a406684e30b5217542ed886f09f213c42cb84330d9d16a60ab815b0cca1cf4524804703860b140ec82d50fc1138e26d854d049e02f4061877909f213c42cb8f750867011c7bc4305860a091c1278c12860b29541248a44858304641608e110866) (ReplayFast.packedGroup 6 0x1f141488333065e094c31785ef0d16104420787450faa089432e85f50ffe27dc3e3823b060e0b7c13c468b8ece1f240108f250e8918be6ef80930c21183e138860b954a113c55442539bbe024c30882b71bbe094c00e85f50f9a04642a1854f000600142a6854906c61f441be863d0a321f241c987d3084e22da298cab115060924569452f8e8a14b601087c88a5715342ca4529848e2422283c27304de247a1dcc15902ae0ee4479448582b2055c0c98931077323a40c788ea832705640ab82e7032629cc1b5c1951519064e0c6836a8127024c307819284a7046465541938232397c65540938c16183c08c854f0006152415b82b3065e094c283854301261f34287850b0fa21f4c329861d0bda106c68a847e8127183c08c82530a0e150c298852f0a52182c2e8854f0006152415982ad05220cbc049880b1026143c28588171032194c6f0861d0c3220342f6881f060e0b9420d862b08fe1cec1af8b99082208843a54093865e0a4415c82ad05660adc2e8860b0126094c0c9860f0232141c2a183330d160ee44e7815b104e08ec16a88388773024c15682b70c16094c30781190a0e150c197829105720acc2e881930d16273c296852b000a15340ab815b06660ce4285862f0822102424288dd071e088405d867501fe011c34181d90cc6023c03283b900d6310445e89048c5f094c285850f055a0adc305860f0232141c2a1832f05220ae415985d10126064c34580030a920d7c3668f230c5d1b362a7882d1056194c23f861d083617b2345c15902ae009400f82e707ea142c242841110aa212c11d8de1106912163a6875b047637843a743f5908e10443aa436b832209c45c842e7968606340ca8ba4832714c429785290a0e000c0ac800502ae1dbc3b687670eee142c3be86531bc2187430c8f310f0608ec18382df139e18ac5a1873b03262e62129c15702b60ae41998339090a094c39f877707ea0b9c3ba836b114e1da21f7c0230ee50dae15c8253090a1ddc39f83f505ce1dd415b876705661db4156876f0126182c2a7800302b2055c2a4815f07de17b419e835f0ee6008c4f2836a87df0adc15c82530ece0acc3b6815f037a121439f80050666177c06887791d060fba317c8e7139d139650e819114510fbe08c8157025a1d8c061804912850b9e15c873f056e1d9c159876d055a1dbc04985d1023200140ab829106660ce4197839505ce177c068877911620fbc3b4805f02be04b4061894287df000c0ac800502ae056c2c586310efe0b5c798823b060e0b7c4e78ccb032a2d0a173c73f044205340ab815b05220ccc19c87830cb20bac27582e70ed20764023862f0e6e1cec3318b99011a0c340328c410ed50b9e1ca854d037a165a129c4850126183c2e8815702b60adc15982b906660ce451283ef0f861f343a283f50d9a07643df82e704a61f2c02684e50bbe1d82272c7c3023203443e7812d092e0304272878711421a2a129c1190006152420482528d9b0adc1f787cd090a1d141fa86cd075e1f2a366c047056e1d1415987c3055a1f140a585d1000a056c1488333065e0e5402f87610bbe18c42c587cf05ae1f5424b84e50f8e197411286cc8ec322cc3ec43ef920e12142e8800505660ab4148833306720cbc00f874d0e961d544878047075e1d4c02f83ef122e177c3b088b385d613ac45949178e96052c2a7815b0bda1d5c318858b092e139416b875d0e9e197411186cd860e1b32487c74b02b2055c0ad81d90e8e057c5a1823b05aa1d3a483ca25090a0acc15c8f2311b9240e4168819047620fa46ec0930c16183c15b82b3055a0a4419989030bbe23743e287c30f9e239c06088e091bb055c4e788dd11ce245c41480c111c6063c46d48dd939e04640ac880b0e96204c516881507ea088448f88dd092e09cc05f80fd0f1a1a0c09686631c61240e2a785ed086e055c48387c50f8624c447385551205239e0ab891704e2239c487491782b2055c47f824711b9241e0ac8157139e28dc1be89070a76247c48a88ff11ba245c23f8247089e205a51bc119000615241b18d15145f147c2a149cf82ae273a512c4850126182c0ab82b705660ab41a184471a4628bc41187c913ea28944988907031e240a517ca2f004a00843a24a2f8a92000c1af8a25120e0dac2aa8926920f055c516890711ce091c3e2818f11c5241e46d80ad120d28b60ab880b0f8624c4138818f121d28960ac815711fe155448c48e7848e09c4473493182b224c2504c18f11b9273e4e7890293fb0b5441a49f782b60b524fac01f004a1d424f8c23b1ee5273e0ac89ce86d7055c4818b6106d62d9a4f2c90f04e223fa4e7c913031e249a488c15702b62404488890292a7138c2a149518222298245ec7c102be1f6a45bc3490de922d61378271141121563e28025104512160498485081a0ce41d780a4890b12141a047ff8f8a037c3e847998f3220ac06d87b48f33037406f87a88df3030405e8798890b024c30781190006152420882538a860df428f83628127182c30785d10232000c0ac82b705660ab415c8291003a00cc01c84110a86141c12985df0ffe334419e8437088e121407985230df2024c43c87830fb2037c24987e901fa05bc33e88090d2a310403a80650f7a0c3c09c4093800600cc199833905d6215404987750eee13ac1f788b1116718bc1cb86e10e6d)))) (q (q (ReplayFast.packedGroup 6 0x6aa58cc0b5017202ac58c8a1694b301642808cbd02d6014452c4b198aa615545978adf162f111c12c8c5f1dce0d12563ce0702d5296617d812a94a339ec0684a37866a0ce412e4a2d80320d7a239c43908e528a66a980ce944b369c2124a1d813202024fec3631c3e32aa44bc897068927c61158bf491bb0c9446e49e59dbe07624dbc659061634fa4a7c3fd11ed0f0e1f883c2832f15b40cb8f6a9297339c011856f1d191ffe2db806d06221ffa1f0c52307c20fa4020839092870c3c28981389267145c1f349298646194a48fc24704962b9248bc94b1f16253a48ac43106891ac62c886b10b290d6e1e8857d1e9a156c218842f06b6150c000846d1dc124462ad855118ee000c710490f9e6a2b5a486cdfd19b61b32483c14909de357c37f4905846e373a481c0e9028123fe28d814291ef019c479c217011d23a606d829701f91cd624a873491cf10642848e2e85730ae4258810c81cf039c46ec5270281232e2068f448c2712c415c861287ef0fdc2da43c38a1e0f0a459c14b093a1c0238cc5f51b451b361ff8f688d57037407e469187fa0a746ba446f8b9a11bc213463785e60c5419d460d817202dc58545078036158c0c08d7702d2059c219c31b1a6910b605b8b1287df355c71c8c9111810b5e2178542856f0ed40f38c50855b10bc63e4199816a02a451040938126148c0cc4279895a094e20185428333024c08c8ddf1cbe150a090c9f507de1cfa06fc1590a0e273a049c2530232000c0ac82ad057209e416b812101be273c04985430c1a128c28380f30771024e16b825301be273c09082790126000c0ac81570a920acc15682b90a7222cc21983b906be09bc36689150eda3bd406d85210f4d037e090827904a6024c08c8003056e0acc15682b9067200cc01c84ad1e1a150c21688b302b2056c1998339065e191c31b820b014206643b6881310361fcc2ce816f151e036c06f87a70a42205a0ccc15b02b2191c105815703321a44355816f168207ac4d68249136d1aae08c854d117a015c2c8863d0c711a460ac81570d222d242a98b4c8d23153c002854d02ae05bc31e851f0a320e4c401842715b906660cc8b4b16d209bc53f41998332063c61d8249182106660cc8bc882430b5c13c80930232000c0ac815702b60adc15982ad05720ce4197880b104e04843668039095a3c342a18691105e191c10587f50b3a2f245a5819984922e9a090c2b9055a1dbc41382b305ae09e412980930232000c0ac815702b60adc148833306720cbc0cc8033007212b478685430d2220bc323820b0fea04840c786370b3a3bb45ac463782b60ce419781590c8e082c00180050c6d1a4619c842d8c8e170a0ccc2ad0566202c16b82530126055c7ad818f0aa62432090c15702b6202c41787f5044616dc38b87190d221aac0cc815f0fbe076402b8047085a209417480bd09da048245bc54d000a0e4c4308903138522ce00180ef0a4203ca3f0c82702de1ff2308c7e10edd0b5e13c8253012604640018549057200746ef854305ae184439f802308661dca308c2790232377c2a182d7003a094c04980030a9227d4219c61106fa11e41b142d7867209e400e80a30866094c049815902ae056c2a482b7055a0ae4199832f05ce0b5c459802510aa08ec4fe48b3800600140ad8333065e27c43b748ad8b4e082a219c01d04f2094c04981190a920acc15c83390eda10cc012874b101e028c25682d70a851ffe65b813885af12b43088e9f06f909e612982b3057209e416b876d086600943a58411101d09e615c82b3056e1d8413c876d055a202c2a082530126000c30885f501e6205c06f83b88ec3000c019841100710b5e3b088ad08220ae415682b704a61ffc2a0809300060564002815702b60ccc197861105ce18ec11d82d70e9e007c79848ad8ec20ae415682b704a61ffc2a0809302b2055c199832f0c220b9c11d815b1166009445688349167000c002815b1e6222b631d82d68ec30ae415682b704a61ffc049815902ae056c19c832f04161d8445088ad116622dc3b587730b3a008c3bf84130e7d22de01289f50ff2104c2ce884c91671ddc0128846915b056c5a0815702b2228400180050822020c45688b18ed6007c3a448ad83d6229e4cd8557136d22865e181951695207e03589ae8fff1dbc42a801f08221d323b0c7e102de009400f87f908221d2213cc2530126000c0ac815702b60ab415c8339065e1d8407987ff041609e40ab81590d9a056c7ad89cf0772063c137890103ce1fd23ffc2b900060ab43b080f302ae056404986cd0a82094c0ad8333065e18447ad89cf077218ec0c7826f05ae24444104761812615042fa86108d9b244c48e824911fd094e04986cd04a6184213cc90b0ec224a2129c25305660adc3e1809300060ab415c84a3095a00e413c46cd8c1a0acc15b87c3055a1f1404981190006056c15c8333065e1b343ff80390822150c31e85190a4e18e416b88ac8fff1b34306825305660adc3e180930232055c15682b90672239413c80cd0eea150c052847900aa340a3bac40d08220d023b0c24912651b3615b825305661f0c0498003055a0ae401985f504f11a2e205840f068118be3a2800300661f343b387c5000a03bc3d1808101b601a446542798ece000c0ab80f30ffe23a4476824911ed094e15b82b90ece052c15987c3055a) (q (ReplayFast.packedGroup 6 0x21cc08b8b1514c209d457441dd8c3e21e40ee86290bb21e643bd869701260ac4298469783ba187c43c86290bb21e643bd85d11aea205c2ea8d8910ed18a631487b50632189443981130a1a187c43c84e10c321a5c43b80931e6620ac18786c5102e0bac14981de8d8b056c69b46978c5207743da83190c4a21cc089850d0c3e21e427086190d2e20ac3cc830f05321dec54581df05ba0bac17888170d8a1e6a0efc659028e05640ad862b0e5e1cec34a8b99026e084403281df1c912a2e32c814702b2056c15882b5102e1f44175862b0e5e1cec34a8b99026e085410d8065100239443f546978c3e21e432c8319028e05640ad828d1cae0a1c15485ef0c762d0c105829105561f4440b88010ef60bac1888215194e37e2314c1dd0f6a0c6431288730226187c43c84e10a9e05640ab815b0c322d04314869710ee2a2c4158e57050e0aa45a1829105561f4440b85e90ef60bac5ad849d1f112a2e0ad8b410a9e1524132826f04ea17f45eb469782b62d040498f33105609bc57c462982b62d040ee861f10f2153c2a485d10bb220ac3cc826f04ea1dec5eb8d890bf917660ac828d1cae17dc5a1853190ee175440b41dd83ba056c0ab8a750aaa2a6a0eec7b50632189443981130c3e21e429881dd105617442ec411382b6044c16a82f70f351766187850d09c2186409a86290d2d07763da8531105607740ab8a770aae2aba298c62510e6187c43c84e10632051c2a7815902b618641468e57050e17dc31d8b4304160a4443b88170bd220042ea82eb062239e454841dd861e099431288730c3e21e42708319028e055c30c8a8b1c8a099c0ee8e65102e14c4175863b0bb239e632c815902b618ac568873b03ce2e644008211041539962a781570a9235d4130809305620abc05d85fd10ee1dec3e88a83031e346a0eec50d10f213840ad81dd1a6e205a0eec5d110f219640a3854f02b2056c12082eb0bd218ac049872f0e761a545cc8139042207740328e4986761c844004e4582b2055c546ca730aaa2a32545c54f0c4a109c0ac827101722a2a54bc44f08a62a5a527ce45048e09245274e459d46288a5cfc3791e41177e0ac8aa504ea2e7a128c0bb0ba2177c2f180c710f2205c3cd829305d609447054e3f800632040784c4f896a313a71acf25010138c6001800518f6344442f4ac1886a2b02714c15b01ca09bc41e82c5168138460ac815b062a1c8416a4e07858a29ba701c2790685378e06384489bc305640ab81a49b63024c30b4da3891e0d241f88eaf0d9535d60ab8e789a7f0e3c26842db879a150a08ac2db022a04443db46098cba196c44042b3856618242c68344986b147c75549e98a32189a2dcc3f30b7122360a3814d1119236e1928084911704841dc46098c62182478583428c13171c31885e70c1215d42c883ab074a18f42a144e591b635d4272488980ce27a2443c12f08961e64072876e8e5708cc2e146298e5618a2399c5c30a8218522f9c45304ea20aa2dec7331116221c0368888856732242ba86310b26102c2e385e71d720acc2798da2856732242ba86310b26102c15985c71c320bcc18c833b0b7a30d475e86090be530d629c8d3e836b05645df81b51869368e28c8d330a8530a62aa8c2895732ae456083b7130117ce2a185f302321542535ca710c7629aa68dce45093a32fe65f80fa8507006470f427d850609f419d4c9b83da346a5e0c581099e0e324c8c39d1936230238dc39d1aae383c0dd43558b9a109a0ddc3450682100c21f414f829e010c1aa8f4d1c72383c6ab8c4b037613c45e041c98562264201dc71b039200ea169c2d30675367e12c80d2863715e475989051bc505de114831b02ee082a6cdc01b0ac606026b3cd67016a02c45354d67955a02bc58841b1877a15dc460839d06ca06c46b34d938c620d046448f470b2136160408e87010535de2e68e3e9aeb06340ca8a32860b06541824d4581ae05024ebc34900d2275a0c2c18503493506269838c9a7f18f432086150672170a69ac247049e2aba2f0c2fd0bc134ce256834293eb05640ab89f511b502fe05e80bf102918be07b852f0c5d282611b81a491c722d450048db91c6282446d4d238bbe3992681c18d031e248a48ecb4d123a06545e24ce983ce07b44b84cdb99b2228448d4cd9831a063c49645e18566178412e4389871214547a84cd18a7615042404cc38816150a65eccef068132de1cc85429933096462f8eef1e8217aa647c46d191710c42a145f980ba17e402f4c7d9c922d0a63dc4030822020263bc439068531462e78f64987703cc6c985fc8a0b0f6c282417b8a8e060c0b4818102f6059a615c4b51899307e2b080131daa3ce419d4c0d80263b52600c20318012fe628a84d497eb018c7ae859685170a2c196825e97bb13042618bdc8e5b1cb40a24bc98a82322a5cbc0411b091af621183631c3e145c2788df50a850b3616f823b1b361af41664b59867637c46d8816a823b044c08e49f1805a27c25a1c2f31c512cfe28b84010a852cc632785190a3e1082597c51d19e512a62548ed68e430cb419a82088c6f000421c8c610a960e441a1833d084a10842a58efc8867001c2a48df5068506ee2ad83d10e4105f61538289065a09720bdc17b02fa10ca0dcc57903963acc0dd81b902d6374c1148636945b156c5168cad06e211ec2a141ab856a) (ReplayFast.packedGroup 6 0x2b12128c00303ba03d4029811902b2152412889fd0a861fa428c8d1e84a305641bb85db0fd1090e0ac83b9048609420efc8870f321d920eec0530232000c0ac815b063e077419c829101260aa415382ab01e20a342f7863d0c76150c105848b0006170c0ef81e906f600e20f4c15902ae0af466d81e90772090e0c6836a83d3056444e860902b60b3c10a8485168207a429880dd0f761e9c3dc856d174a090c65445318c1205643b687810efe15b47b58ba50e52090c5cc448583ce340a167c7a501ba1daa15ec15902ae056c12882cf01ba1eec3d282bd0f710b3e0ac815702b61e043bf876b057b15b45ab8b8d03ce2d22128c15902ae0ee4539819114f9077e0ac815702b61e8c3b387c101ba077c53a8a7f03ce29ca0efc7670f861f5c2a781df057e129c06885eb0f9e34d42eb8a0683bf2aac1238d1a83bb0c7c08c800302b20a1c14480f10c7a044e640854280a70464001815900a603d4078831f05560a2431e81131c7e150a089c00300a603d40ac831f01e20aac144863b022607740ad8b4102b2055c0d387d11a0624040c88b5683bb1ed418f8159051217bc2fb887703ba200418883ed0cb6051c001800502ae094419d81a305ba1f4415186c70d922e643318729057a21d40ef8e53059e31ec42442bd9e2e373c3ac8849004623da128c80104a20b043e882bd059f05640ab826503ca07ac450426582b2055c1328191032a266a15ec003000a026c03f426983ca07ac5e1426582b2055c4d2818d136509460ac8157034e20042e081de83c3102c1a041df8fa221dc0ac88750ada24b40f3891883bb0fb4132800302b200140ad81db041a05dc105822b045a019463d80810fa208443ac887510920ecc151867b0932008c36a8196838307040ac81dc82270564001805301ea0c7c07882ab051218ec0858801022604cc0c481c103bb07744d641c182b207940f58ba68313056c1288b408267000c00282688227000c02980f5063e056407882ab051218ec08588011ebe17dc43b80d70f6a153c0ab815b0a92186408981c1107a04cc088879b1eba21e43148b9d031104ce0ad8b410622055c099881704b60bec13082dd05fa1e6c2e882cf10f21b0470541338622196c0a3829f05be0b3c35f86bb0d3a1b0c0f08132838321dc2a7815702b6187c63e88790bd2062640b85d514762d6a089c7b50006014c07a831f02b203c415582890c76042c40083111ebe17dc43b81570c32062441e861f0c4a31f443c8873102e138417585d50a1a044c14f81de831300741f688770cb61ed40a3815706160b1415e81af0fd6387440b829f03120cec108809f0d921d6433188f68313205c43b854f02ae0c0443c85e90baa247c50d410b82b2056c0e0820a80a71ed4029810b0c7e3ccc41580e1031109a604c807e84a32f4c4dc41dd83ce272a0e0c09f00060564002815b041a08a463d80368313014c085863f1e6620ac31d87b503ba20f4185815902ae056c0c48a9514ee2a1455681e71002082c1d68229045608b43f587d10eb221d40e08295031e332a0c4c5490a9e042c029863f1e6617f441581dd107a1ed40ab815b0c3208ec40b85e110f20944162811116821e6c133818884a3056c52f81dd107a055c2a4854f0216014c31f8f330bfa20ac11d88170bc221e417286590c761ed4185814702b2056c30c8a5d04ce06243cd8a6b09de079c400820b0d9e084405d8f828313051c0ab82fb04b6097419d80cb0ba2084443484e7136d042e0ee883d02b21864146882b0bb221dc242861d0216062412882c5032509460ad8b4104e22a820c4c61903ba176443b84850c3a042c41e887905ca19640ac828d1056014c3da830b028e055c0ad8ab1152a29dc542826914c214c412886950d8608440c481a50fa114c60ac815b00ca079440083231aaa0824115885f00d21d62128c159051a20ac3da81190a9e25cc4a1885f016e38c46558f3b1551042e41e887905ca0564146882b0f6a153c06d877b0c2612c46c685d1017614c412888690bda139c085862b0f361ce40888f808a631ed40ac828d105609bc1398e2915e912160ac828d105620f43da88730a6217fc24245d982b20a34415805303ba20f43da86970bb2187443985310bff045c68745d98bfe0564146882b107a153c43c872f102e17a411d85d50bb11cbe43c87b502b20a3441580db0ef617fc41e854f039218a443485e70f36174c0888d0f16251a5e2ff805303ba20f43da84850c3a1cbc34b862912a21e6a34bc8790bfe153c34b88168e5f0564146882b107a1ed411d88170c521e6c08881928c53153c0ab82fb04b632d412e448582b20a34415883d0f6a21cc2988117032729741388a6e80a71ed40ee883d0616153c001815702b6152419783390666024c43b86290ef61cbc40b82a7055e20ac3cc85fd0fa21b1c0c982e305c21e6c3f581d900a600cc24246c782b2056c10a8223100222b443a41938cb6064c363472f8c521dec04988770cb60ce419787b503ba20f4185815902b60b7c397828d055217bc31d87d10416200410a8ca90ada15c443a8dcf10911cbe12086290ef6024c43b81dd107a153c2a4882b0f3217f411d85310c3a21e434bc5e91bc918a6049887703ba20f42a781590a920aac158882b0bfa205c11d85310c3a21e42f485d5155e17665d48275183914c641e87b502b2))) (q (ReplayFast.packedGroup 6 0x1d0c3d283810b3a01ac4ed44578c12001400180850292113422981b503761ebc3d687b10f721e9426f83810b3a22fc6d141bb828e06ec41c8853022e0c2c26f86668377051c0dd87f70ff6045c2624453800a000c042887d0f76201c0dd886486ef15340028e1b07da1004204840b081a0af41bb844d8922123c42743778c12001400180850292113443e87bb06ee2192226c005000602140a481b5089a1eb43d887b90e861e942b5834900d6274a226c37710721d543fe8863108e045c033856b13250dde0dd87f70e92045c0348e708377051c188806d0cee39c425d84b713b106d63db8861109621ec0da8802826b150429d83ed0a9e1534313887f110a1b14284865b092217a409a84010812102c15e82e2826b1ef40a3811910ba137c4738871089206ec15e88671972202204ec18b013a04d2171c7bd110a21444338883101206d62b587fe8293144428787b0826b14ec08c84d1000a1534723409d8c4a187400180f502b20c7c07882ab051217dc31d80d7012e062c02984171b7e368409a8149013a1e143d081470a221e7c32d85410a760fb4001815902ae1174374871d1b321b2c3c684eb117203247b6879519f610346b5409d800603c408c8005018e12ac093809d074e17e20a4c119000a1244247879f109e031c20884090bf2049a09ac0d70a92000c70f83ed036a0b8c0a4851102220c2c09a86990dda11742998491091e383442780bb06f212aa0a4c14907da1eec3de865b092213bc717850f0f6210042028403080e083c3d787b90f5a1d0c032856b009632120dac1490f56210c42285110cb612442778e2e812f000c0ac85ef0d7217bc2a480030316387c1f680530a9e05641468097082e347c211861d0c4a06d40ef845908ae11341bb84530bbe2c243d4882102221e3a229c61904e620cc32c89070f1d0dde06384f7066634c20dac5ef02b206d41bb844f94ba02d4542437784e2055c53b855515550dae2a68401080a16420dac159051a000c002815b0f5220840da88271aaa101c3fa874d00fe019c73741b58f520c2c0ac815b036a39bc0368452836b1ea42888003000a019463d813910461a6424783490dda116a04bc5ef02b20a342a480030316387c02980050a9a055c0ad81dd09921ea41b581b5089e2a5c1bb8827090a0204042840d0826025c358448582b2056c4ba81e508a701a43fa874d064610d6115820886ef05641468003000a355420387f500fe07944ba41b582b207741468003000a056c54c8ab5036a208c1a488271aaa101c3fa807f03ca25e20dac7a90006001463d8411080606d44bc436b8f521524001818b1c3e014c00285f308b20e941a08c7b0822100c4e881b58e9a01a4413418b83160ddc64a81b483bb1fa421a8bb308a22efa0dac0030a920ddc1b081dd01ea014c08c854f02b200142a68543195618f428c86450c82109c77f82bd010a0dac3f481b5086b114c22c8bac836b056424281b486d7001408c8cab0006150c3228641057a02142a685191dfe153c213863d0a920ddc1b081dd01ea014c1b58ac1086a06d42288c2486d7153c08c85430a32109c65580030a920ddc1b081dd01ea014c26487a906d6209a264c27104ea182a1b5c005023232ac00185430c8a190415e80850a9a146477f854f084e15241bb836103ba03d402989c304e2208c3fa836b069201b42f989d086ef062c00181dd01ea014c08c8159000a15342a484af077227f42a18cab0c7a146432286411dfe0af404283770f52209c3fa806d135e0dac26485f308b22742264c43513b90dde0ac837701ca1ec44e1826f04e635a4242c45117650dde0ac87e90c1e136a1b5c1190a8632ac41387a9000600140ad86450c820af43fa808500da33a44be42bd80060564002815b0416083411580808317077408c854f0a92062c15e863d0a8612a469942bd81263cf2128c00302b2055c762418b80a607740ef800301ea153c0ac81570a9217f40c58251034e1f143d187d70ece0c3c24885f105322ac454182bd0cfa1c7407d86030176091c2e882610f850af62888695016a04d2128c1dd00a6077c00180f502b2055c54685490a9e07742fe800301ea014c0ef8251159e062c2aa82bc84a300740c585490a9e07742fe805303be000c07a836b07720ddc30582710f521dbc41887c50a22124c15286ab005e33c412843778232000c2a4837713f90ee668f85db09910dae0ee818b057a014c0ef800301ea153c0ac81570a920d8401c8035046a0694157836b154a2aac2278aa91a3e18742f48553155d0dae001800504e21ea43b788311046202c12382490e0a15ac4178f170b4e16943fa8085104e01b473a42bd803a15242a785fd00a6077c00180f502b2055c5418a7714fa09c43d4876f10621f142888493054a1aac300867d15021a541288235005e06941b082af198e17a453d861d1a3d09463d4800302b200140ad874d1bf61fd41918d5504520204104418b8a92153c0ee85fd00a6077c00180f5000a055c0ad8187048600cc01c825103162a0c53b8a7514fa09c4418856d105e08e46f485a50b4e1fd404281e512d9062e0c3800301ea077c1218039003a15242a785fd02ae063c0c58acf155609c43d4876f1062124c35586850e4e181c2e88249101609841b583770bb60af455b436b8232153c001854913fa2adc7b282bd889e) (q (ReplayFast.packedGroup 6 0x8341c781b503be07a40dd801f11621d542ce875c8377056447588ef037623c20f4c1590c2216f44b741df82b2055c5478a7f031a23d20dac15902b608343d187450faa1f343e0859d00d225f20cbc88b1a2206d20cac159000a1534202840b0826103c15e838f032e0ae40ca81b5024223ac47788f111ea06ee1da87e0836b18bc3b34195812606520cbc09302b2055c504811c8293025c2fb863b0c7e024c04e85490006062c70f805302b2055c0ef82b9003a042c0998149006200ac50481970f4a1eb43a187b9091e06d43d8859d069201ac4ea41b58cba085c0a683ed00060564002854d02b61864200820f0f5e386c30e86250f7a3ca427582e50c5a1cdc39c86630e221c0404783f708aa0f920cbc3ed000a15340a3851101ca1fd441788230e9a19742478067129e19c433186e30dfa065c4138401041e209470d84eb0c3a20ca0cbc59d07850526099801d07da000c0a4811d02be03943fa882f032e00dc4118407091e15bc413836d0dae16da0cbc159000a15340ab8411080610243a68827071e019c2ce890d135e063c4d3415f82b200142a687a90f4a05bc0af8411080610243a187b1071e207a0afc7b902b62d040ac87ad0ade09a44d9411d8006104c2078036812f027404b85490006062c70f80530a9e05640ad811d036a057c31f863b0bfa083479982a905220a9c15582cf0ec2065c06e84930f4607a42028413081e1ec409087430f5a0d2403588d2832f1d843b3878109221a2c0f4415f836a047404e80970a92000c0c58e1f0a82014c0ac828d03be057c15a810d006200ac0cb80e510461d340dd840513ae209a0ddc823106205640ab815b105e06942b58229178e27b45f481e50fe9065e0ac87a90f761eb40ca87b90ad606ec5e3419582b2055c504415f82b20a340a48195003a057c3d487bb0532124411f87a502de08540cb8bc70f7215c420787ac847f0a640ac815b0646083410485a704221ee42b68197037709bc60a415f803a05640ad80e5106212440af81bb0fea0c8c10682091aaa166c2d3822b104e20bc3a6856d00d224320ddc2a3003a14ec001815b03b608540dd82dd047e195c1988de9105e15b40cb89ed03ca2fa211fc0030a9a1524321833b0b7e027c2d68403006d06ee10a83110546196c0a383ed0d922e64331872911ee3dac3a68413105d057e0a3853b02b2055c0ad832f06720ccc1588c410cae202c0af87f4832b056414681490a8214ec0ab815b021a0cbc19c83330562310432b8195028e03943fa88311016057e18881bb0fbe057c5a789ab03ca2d720ddc3ed0a9e15340ad854913ca0ea42dd8591105e187c44882df104106560ac81570f521e9406f816f169e06545e341b5813a000c0c5853b000a31ec09a8323036905263e280e50f45047604e8097031614ec0018159000a055c08e8c7b026a0c8c0a4863b079a169c0408099159e090c0d382be823b027404b815902ae056c08e8323041a082431d85ab045208ac5418a9313022b3c0c787a30f9a01a43a2411d823a027404b815b03762a8455882e31c0e1fda0ddc11d013a062c2a7815b0a9218fc31d85fd1e660aa415382ab0ec2090c3e387c30f8206ec5a08ce9153906ee11f81c0823b027404b818b0a9e152418c81bb023a0a7c40382e30bfa3ccc15482ab0fae1d8412142e382b2056c5508a9303ca260214fce110377062c0028319013a000c29d8c7b026a06d60a483cd1c6905262a7815902b6152432b820b1cae17f209ac003000a01fc2038084823b027404b815902b60474106863b09b504760298491023a14240c5854d000a189470d854f0632187c04e80970a92000c70f853b07da056409a81490802102420585ad05c6195c27085fd1cae3ccc1548b4305220aac3b081e90ece0afc6bc41498922196c284885d0f5e136c3fd84e1028e18ec188820f0cee01b4429413580a6124432d811d0316153400286251c36153c18c809d012e15240018e1f09be136c31d85fd041e3ccc15482ab0ec2090c3d187cd19721f0208ec6250632187c04b818b07da014c0ad87b710fa21fc0a385110cb6124408e885709d61bec3308d991a6e206208ec0530c4a1edc288887d031615340028e1b0632027404b85490006387c20084090816103443081b501020af431d8ab8813b025c2a480030316387c2a083ed00a604642a781590a9a186406b80f501e20c7c15582890c7617dc04e84270292189c09a86c50cb217a408e87b710fa20640a385110922366414f85d50e4e1cc4380879d09ce378c435411d8a820fb40018159000a056c28484e103760474248848d089a0ddc63d84110d1208343af86951bf6201a08ec14709c2142432c81190a6a1bec47386930cc20ddc6cc8815089202ec063878d05e204721bbc4e1023221bc40e844905d602ec063811d0f3d06ee3dd87a709220bac6cc85d50e3d052618f86190c3e0ddc72d8377000a153470d83ed00060af404284530826103c2c5805f02921edc430884b0eb6215c3f6834900d2013449d4149800a000c042814903761eec3d787ad0f621d0c32d84df029a368a0ddc44d0376196c4218125022e22ba229c149000a153470d83ed08ae1044229849110fa1eec421880710ca216c44081170702167459344538c12114c22c87b710c221ec40185670ffd11660028003010a06ec3d787b10f72) (ReplayFast.packedGroup 6 0x5640ab890b19b2246a0cbc56d1b01023e3ba808f0c76014c1928003000a065c1d683a50682100c11f4197832e0e94295429f8f121f7405e8768809f0134027878883d30de401b404d809a01240f4404d8e8201343ca426d8e9a08ec3a7418b8a160534048818b0ce20e0426f86f2832b1d540a68194841f083c431882f1082206c11d89c2845b1f543e287c70f86197472641e98ea6013e7bd804f0e8d077e3a380210ed100ae0ac8157046a00ac0d14197811e18ec0298325000600142028413047e025e0ac815b045a082a047c053064a000c29d80051d8e077c136805305c6025c049808f1102065c19983390a76014c763859b0a9e056c2a481e90fe2279402384d883d3025c049808f1102065c02983250a763b1c0ef859b03d2216c15c84091bfa213c1668c3f057d07a602684d8811f014c192853b1d8e077c2a0808f072a0bc41e6841503d216cc68f41e9812e065c14f87170cf2023c1788065064e14ec0298ec7013e0f341ca814d012618240f483330672166c2a083ed063e0ca40238caf10c60b0c287814886530e542a6815702b61ac2193c3330672055c0ad8875195e011c02681d90fd50c7e08c815702b6124424e849510ea1dec4348caf0892011c025804d018e07643c442f19bce014a047c29f032e025c02983250a763b1c0ef83330672166c2a7815b0a920ae404787e510b2279402384d905c701946f3408f8e2e19e438786e30b360fb42a68549080210242d68c4100ca023c16682e30fa10b36001815902ae0b32047c3330672055c0ad8221011a023c023802303b21f8a15cc7170cf2065c029853b1d8e025c199854907da04640ac854d02ae087415c8401081216b46208065011a023c0238049003a069c095878700461e4a171c7cd07861f2214fc19700a614ec763859b053e38ec43a429f832e014c192853b1d8e077c04b83330672166c2a0854f02b61524248829f05c60bc44f283b11c762162178c7ef0fca37f4204856b0fc50b8e2cd821d1c760fb400181590a9a055c2a48859080210242d68863109a31041a480650cf61f54166c2b5006a069a14fc197012e024c30480530a763b1c19983390b360a7c1ca8e3b058715342d4887a85731534760429f872a05341f6854d0a12137c37e86e11d82137c1f6854f02b6152471d87ef13ca011c1cb4197812e024c3048053064a14ec76381df06660ce42cd854107da153c2a6815b0a921d643ae875f09220a7c3a389e5076216443a9861d0eb6142426f81970e2e0fdc38a85b106521d242b58c411aaa0fd40328148832f024c3af84910c120fb438088b3064e1cfc15582b5032e1d1214fc75d0b360fb42a68549037a087c2ca85b50802102438785ad0eaa1d443718c4100ca0f0a0efc41303bd09b62028489047f020c6f341e98c62025c049853b00a60c942a785e9054e0ac4610418b904a216441b818b1021077e2a68549080e026c03a85ac832b209c43188391026062e32e815f860e0b3204bc053012e379a085c571178d026e0ac854d02b6152420384350b59025e2a08615013605640298325051214ec763859b0a92000c70f83ed02ae01941e68097034a0cec16e809f091201d4085882b10ee1f4443a875905321b1c2b68195029a077a085c60907da05640ab810b02be20c4440875f052a088c0a6818b0ad2077e632890d04da0b9a0c7c7111c75062e0ac818b031e2eac05a8af4831f0534111829502ae063c0c88b6d0d9a06ee1358e2c831705640ab818a82bf0fb40cb815f104e06ec4314197854605643a6875d0be215b411188c5178e1c4c60a415f87da057c2048197104621340ddc5f10329065e11083490cf506560ac81570329057e0ac80050a9a055c1c7815f104a065c42c415f829a143c248853b07da046430c814903761874268841703be17c4417815f1065077e2488e2f08ba13ac37488830e3a3daa0ddc15902ae20b443d81978be206562b6818b978e2e440c6890c821718241f686190f8a1f5c3e687d50e8a12442f8850f029a042c20487cb02be1f640a4861d0fa5052616184df19ed042e3e482bf069230c204fc3cd000600142a685490106104c2d64097879a000c0028096813714ec02983251a89025e0fc809b0105014e0c58541012e024c0298614813b000c0ac800502ae056c11481a3143a0822029c097012602742a480030316387c029815902b618fc31d85f70292065404f810b032e06d6114820a832f1004002854d026a083c2d48e1a82bf13ac32e8d5f0c5904ce0ac815b02bd042e0ac815b057a04d408587b10ffa218c32e821902661d54033815f92e225bc0f3897c8267209c3fe830d028e055c043823507ea06b419d848f003a00ac16e877711d20a5c660410b857a04d40ab8549021601ac11a818480d708fc3d2806b0e85042e0ac80050a9a056c4ba896f12fa0d241da8ce912ee1fe4204838e813f062c2a480031c3e027404b863f0c7617dc0a4819502b200142a68157032e042c099809f006e100c20481b5071e057c0dd81df03d208fc4b6818f12f508fe03680690e9107a654483b712dd077e0ac87550ffa1f84033896e813f027404b818b0a92000c70f863b0bee052431f8195032e024c2a0854d081a027c19d86170c6616420ddc15902ae2a1c53c818f156d065e15c877500060564002854d02b6065c63d84030812))))) (q (q (q (ReplayFast.packedGroup 6 0xbf41308a37190631c405d81d9065e0a446ff804700ba050c0658065010601f42cd863b017a007c07c86830cc6022c3af874d0e8a1d742b68930803f007c22640bd8f021d9c3bf873f0ada321200fc49701f61a0c388801f0e8a38ec3ea401f803e1d7c3ae8755044615b42dc40a58186115c3c640958bea195a047c0210a4204646778003000a36146d4802080fb05640ad83210415014e6cb80218042023c08c81070a860294029863b0282025464a8053000601f204ac08f0232041c2a180530006363c46e407d81e62372010c08f0232041c2a1854f004210bc2114055949e2fdc51f8b6080431524083808f0232150c0018ded00a60294083808f0232150c26483b90bde035c245854f0a920c946f384b10bfa039c02a80bb017a02fc25384410042187403e8095109d01f60ac8157057209440d3807d05860afa03ec003000a153404b85c3047216241f080828043014c19285490a9e0294083808f0232150c26483b9096217f40738055018202f405f8441094e02ec6f385ef01ae122c0ac854d02ae189c268837f00420a9415c80fb0d0a09440d3872700fa21443e48d9905861224407407d82ae15ac2b887d50fb2170c6cc8a370f85008605d806510ee213c07e80fb0cfa1a0c3718663024a01f403b88070ebe0ff401088f2824b213c432812507e2143c1df40fd82b2055c14e82a1103a1f5c51b81a48183056c16a82f705e6033204ac157012a3bcc06640958176046418180cb067604ac40e8211012a011c348875e817f02ec02983250a92153c0528107011e04642a184c9077212c42fe80e70bde035c245815714a217442f3861d018221f443784dd10ee142420c80be81830a9465f8df8817b02ec02983250a92153c0528107011e04642a184c9077212c42fe80e70bde035c24581570ef602f42538a510ef217442f3861d0efa142420c84dd017f117421586e70dd502f619280e70232150c21f84b280ab014c19285490a9e0294083808f0232150c26483b9096217f40738de70bde05640ab80bf00aa1e0405e84b30ee60944160876709ca15c406082e7048e092c21e8b8e8183055c29489ce817b1e0412080650232153c0ad84a70ef217ac39a85d70e4a0e5c33180bd02ee24143b5877f0b3a1ddc03b873f0d9a32bc00e8047027e354c26240bd8f02129c3bc85d70482153c2f5815902ae1d9c1bd88e5123a0c140c88b8e80ab014c19285490a9e0294083808f0232150c26483b9096217f407380bd09660dec052808f0232041c2a184c901ae014c1dc85ef1bce019425883250a92153c2fe80e7017a12cc07e82410bd600142a6815711ca096c06180c10252049c7ae82f7089a015431380771a7d096e14e848b02b2055c07d86850e4e096c39a84e50f9d096e0ac815709ca1f5a07ec15902ae24140d3829d091604640ac8157003a00bc07e81a50cfe1a0c3428335045e319c33187270252030c12d873510da1b343ab425b90de1e7c3af87f109d2338a05ec3250a92153c08c8543077212c42fe80e71bce035c24584a7017a094416040bd8bde0464001815902ae00e417a884f0f92096c2728121017a1e4c094833706810bd6120854f02b2055c17a802509ca239412d80bd0bd23d743cf42f58fae1f4412d80210e8a01dc3e683490a1e117c37886e90d0e1c746ce8d990f0e3d743ec425b853a055c47280fd0ba21a143938df8817f014c19285490a9e0294083808f0232150c26483b9096217f407385ef01ae122c0ac8157017e096c2538429103a1db440782a509b603f434287270c0a15c412882f489b7007401280210f861d2c11a8c928853023c0838157087a098212dc25b102902fe02983250a92153c0528107011e04642a184c9077212c42fe80e702b2055c21484b3017e0dec0d340bf814a014c083808f0232150c26483b90962096c19285490a9e17f4073876d09661f0c1bd81070232153c0ac854d02ae13941a280bf0f1a04a40938f5d05ee0e7c74e44b1864a12c42fb8c208773000c0a083b889932374029425b8a9e055c130825b0c66179a262c7630ed2012439f44b7829a052c39f44938006001411882270105123e00180050a9a15240fc8d28891328dc2e1448582b607b40f58b4088b71374473445984723c5a22bc0c3017e1db21dcc0f31b1e32520a0c1591e01041e2938052814b0294197808f00a604642938543020e0502052c09306660ce4197808f00a60464001831f0a4e150c61082a705520ca41dc80390966361c21f80a508ab0f94229c1210e8a14b43b343e582ae056c472881d0f86203c40689cf0ae2248c16288fc87730464029832f0a4e3084153808f0a86024c19482a90772129c1a2858f07c90ee60298333063e149c08c808f0a860ee42a7854d0c4e2644268444d8ef21f3c00f875687cb129c068809306660ce40ac8157068a0dec51583af014a37541e6876d0f861e3405f84e4879b05640ab80c309ca1f5c3e787450f0e175c0248946872f055c52b8c19048e2e4a1bbc9090aae24ba1b6c0030072055c3b387c30f920afc3a280211eb50ca62a788a48187030c37c8778864f34d4500423f82ae3baa027ccdb047e2d2c0c88b8c809b013402787e4863f056c69d42f18a9a3b3203ec15902b601f410641b582b2056c19081b485c70b0c440856f109d0b0e2b6857110990ae61528d1a847f) (q (ReplayFast.packedGroup 6 0x30c09680c0824b0b8c092412d80b2012a061c51f00410306035804b02320e942a140bd8096163c08c854f0a9a08c420681d713d2150a052c32900f902460108119081228ba03ec15902ae069c1b68453018101ae0ab804b0b1a00840ac8541093e128c25284a10566034c052806b08860242035c00302ae056c128803506663cb2025c15b02ae008408c854f0a9a012c2c582331ef2075c797832d06660be44f4807d00d6104c6c88543094a1284128407d8b4e0eb2035c54d0a9e189c4f4801f00420464001800500fe01ac1c7836b0b4a150c1f484670cad01ae00f8003000a01fc010811902b2055c2a484d11b060acc0698dc500d60a2432b85bb0a86061425284a11d1e1152035c0d30232000c23184770a86337c2078035014a0b0422980bc8097008428f804a80b701ac3d8875500ce1ff2025c15b0a9e15240ab854d0b220c044f2833900b60bc401081190096150c62e84a3094a128403e8a510259012e0ab815b05e2153c2a4854d0b220c044f28a37045e0844198801f00061ac4002805b00fe04641f685411dca04ac0a081490096068c0da80c30e861d243ae874b028e0c2c242865d03a1030e00f806b004204640a680c30616019c3c587f3100a1ff4174829b19de332c2b787f88187007c01081190c321ee43d387b10cba33bc061815f19761ea20dac1bb029a06d43dc87a50f4e1974242830903a30a6c16f8c630b6906ee3a181110e8106d60888f7e83471eac3a780670fed012e0ad81570a9a1644180811902560cc4772805b02ee068c49a899f133a0b143c8874f009620da0d1c157146e09940ad88d1119e235c1628f9082ef05640ab8987119a06344c241498f461d143e087cb0faa1f0c3e3878700ce0b7c08884ed00961a3a0a0c00303d104fe03584850ff9049e4f78557134d013e0ac8157009d049613288d48243000c01b815902ae04841718cdb17190486001800500fe1e8c3a287c1057e222207fc54102020dd424040f982b2056c21a401f8042148400f8541094233ca066c3330309016e0ab815b06023cb200fc01f0042148408c87750a85007e010801f009303a446e401f8092016c00f82fb0232032c094401f803e0d0a060c2e306ed020e0ac8937127209c44a0405b80b601241818f15003e361a02dc049003e016c01085210232127c2a1854f0a9a020c0908627064a0302041c0210232153c2a681271942189c1c4834080b7000c01a80210232153c0ac815701a217b40948ca1066a0ccc0d18dc508a9012600f80210a42153c002804900ba016c04180ff024a17b42c680a5019a03e2092c0210232127c1d3854281ff0014720804881070014024805b00ba163c04140538a9e055c02940838042148408c854f0a9a055c07f86270752150c78184a300a7033c2f382608093007c01085210232153c2a68157009203fc02982611452127c2a180830c4e04867a58d8281070084290811902ae012402982611452127c2a1801f0bc20bf412e832f0286020c1d2807c8107000c002808281ff056c18b4049803e0084066804901fe029415980f981f2041e0498dc481ff007c01085210232127c04bcf210a85014e010852100a606f405f4049803e008429081190092127c0f0854280930acc19280210a4204640018005028601242a18083880a020c2dd8096809300840298049003e02940668003006a128c4fa8003006a05640ab81a7019a000c01a83cd0f8503f6652854281f3000c01a815902ae024616084e506d9014e00f80210a42014c04883310466050c2498ca5018704642a1840100fa0bc46d840bd82b2055c0ad88d911c2237c27282c50f8d014e024801f00a6008429087df000600d405e82c10f7d02f605f87470fc60ff424d829703be008408c8157044202f413080bb145219d407f849f009a1a0c2a187110816339c3f740bf804204642a68631056632242c9849f198502f6001803502b2055c066829f09c902460248003003e00d4010854f02b2055c0ad8549012227940eb80cd0666068c05e8dc507ca048429740bd80421c6419440498006007c01a84b700a6153c0ac815702b6152430c876f0ee61cfc3b180490ed202443b6829305d202f44f281d7066618d43b881a30f060c1c3b386590dfe088469e40bd842208bc11382330ece18444a5877e8123056c0ab80210a420464001800505f20c7c0ec8331146e089c7b6823302860acc70c82f10106110459f40498ee61cfc1fe8763000600d425b804905821d9c090829511360564176821d0092024446381bb1191023e4188571104501f60ac8003006a055c2a481a70042153c2a6815b0b220bc42ca863513ca28dc066836d09ca02947908c5c803f007c0108521023212842a1840f0a9a001467784090006055c0ad8de70d62020a00fc0050042148408c84a10a86102402f81d1081e15342c8805d05fe011c03e8609003e023c07484b707da33bc0298003064a187419d82bb0286019404181b50b3602f406184d911021dfc43180bf10b1030e25b875f0e7e1d543a980bf893a142c0a440bd8eb6136443d408b843208943a4407d8126008408c85210942150c204840f05e2185a00fc0210a42046425085430812007c207854d02ae17842c8401f8042023c07480d70a42046425085430812103c1f68cef00a6000c002854d02ae056c2c882f10b2a) (ReplayFast.packedGroup 6 0x1652025c02102b2055c2fd817c806b012c0108035023232f2025c021023200d4677851d080203f201ac01d003e008408c800302b200142a6815b006a083404080c300be33cc2098f26806b007c026803508b2016a01ac04d006a030c002801f0006021400e80210232055c0ad8549009e267c025898b13721f6c3d287f7022e070c40189391ab6014c6c184d106be103c693404f806a001400f8003010a007408c815b0116013c03087db0f4a1ff43fa851304761fcc0338b41131209bc0888e6f0f163c4c0774067861e051c170815902ae0b144c38985114604dc13381bf1a0101860ac8061058a079c4c3406182ae056c030404f82ae056c3fb804f03ce01864df85571339013e0ac8157114d013601a8005003e000c042801d02ae0134027809500c2049c0ad806701061f9c3fe8827035e08ec5a0881302de0abc3e64095800a007c0018085003a15344e5804b1316019c3d28117100618742c94061806a01340278005003e000c042801d02ae056c030806701061f9c3fe87b1104e06bc11d89891026044412e82fb0f2d020e304815b01061ee444087ef105e20140a38513061e0a641708213035e0cac5a0869d04de04e2041c1570b3a1f6c3d288070fea0b8410f81470a260c3c14c823b065638ac3f9869d0ed6098409b80c502221e2a033c8410fee167441c4061803a15340ab815b132a26f44d389ef058a092440685930c6a0972027c10700410136010810700c215240018119004200d4061801f00b6017c1af8057000a021400e81590a9a055c0268235034a0abc0338595081a02846ad823d00a501362a4800306be015c02d8005010a153c0ab804f009a019c11f8261146e03bc7128f6519a1018600e854d00c20bf42c940618232008401a80c3003e016c02f8057003a019c0838333066a055c2a48185009e013202fc4a10822150a026c15902b60134242826917c901360ab87f7117a08ec5b34035803e0074010854d006a030c2ca8005000602140ab805f00c23c4402d804d127e155c49a405f823200140ad82f719420b54095832f00be35d42098543093e398a02ec005000602140308f1100b6013404140358042147c01a801f0042046402e80919bae150a02ec15702b61524206840908160c6404a82d5025a0cd4066403580ba000c01a8005003e0214010808b00b61034046c0c319e5019e3f9881300da1e9a02ec341006b007400f805d066a0bdc048803480bb008400f801d02b60b5419783311aea0174033833d000a007c00e81190a9a00d4095805f08221aca045c157024d019e002801f0006021400e811901a6034409583af00be1044449405d894200140018085023204a401a8409067a150c27d805d00b6028c01680ef1acd01764ca80b713c500d60028003010a0184670805b009a24f200ec0210232007401a84a1082228ba02bc7a9104e01b43fa4035806a007402b834080a7270c02587fc803b00846eb801c809f0b8c15f404b8382062200ec04b0b1600d4023801f004204640018159000a15340ab815b0a921864027822f034e0694154801d065e0b34157858f06ca33bc0408d5b1ca216b402d851f0c3e18742a183ed06ea083c05288b701161364029859d03161e9408b87f680a71ec441c81170329013e033804b00a6023401a8301003e013c001803700ba00ca052c74b07ea09b44e1405d804204642a780050a3e18742a1840900ba04a407f80c708490236010811919de1474035cd110a85019e029804b0602162c01a81bd003e008408c854f00060564002854d02b6152432180671ca216b431d8cef0c3a32ac01b8537080233f402e84250252348c06382e3024a114c498892319aa2462033c08107be0b6a029c04b0b1600d4023801f02b2055c0ad888d0e8a1f541128067044e18c42c780530f96166c1fb84d90e2201947288c411d360c54641822c80cf1f541ff8225003e1e8c3e08067011a19c434a861f0c3a1f1c3e9850d022e39da029c04b0b161f543a2801f0f4600d402380210232000c0ac800502b618c402987c1075a083419780650102185c6428cef057d014e3ea87450232019c64284d90b3a1f346778107057d012e01a8047003e04640018159000a056c30c80c30a86012c2058e7d080a103c02e808105fe16ec1068053065e0b346f4804f13ee1e8c3a287c10fb21f2c3e3821700ce0b941fc4053809600d400281190186150c205805d00a605640ad801f0006101404081571cfa16ec10680470c3218a40d28de9009e1e8c3a287c10fb21f2c3e1821700ce0bac1fc404f82b2056c002800301020834027813f04ca05dc05a88d080a704640618543006a00142058e7d0b76008404985f50e65012e06180350a9a0ec42c84035803e04640018159000a15340ad8549009616342c780c3018201ac01a854306d602042d683231ca100d6035804b02b6055c2c780910b1a008424f84a3094a0acc01a8053146e3cba01ac0030042129401a84a3014901ae0ab815b04623cb405e8f2f05f201aa060c04b0122008400180c10292232c73480bc829303040258091018600847ac81488183056c0b280c0829305640ad8005003e000c040820d009602442c680210242024c25186170566178c0604091804212840484121825a04820a0c4670a8504b60018037000a01fc09f81250f821f542ce87cc8183))) (q (ReplayFast.packedGroup 6 0x55c1308003000a2034794883d1e6203745008d3514ed08f6113801d02b6098c08c854f02ae23ec490892502460b2c26b84d50a2a3d9478288e5190d08c625e84c3161900b6118802d00aa089c00e815b04c608a4091815b047315545e842298aaa2c3a08dc229044e00740ad8263049e2f54091811a8467093c5894055844e00740ad82630a9e055c5858bcd059620fc0508f651c6e29041308233180500b61188227003a056c13181190a9e055c26b84d50a3614547b284e31e0a098402a802d16162f345208723180508ce127880c80ab055c130801d02b6098c0ca8055101900b60ad8edb044e00740ad8263005a0b2c071c557162500b60ab82610006001441c8f29107a20341db83491cd620d4040802d01e2038c1934231803a153c0ab8ad90456135c7b28198845b155c524422b844e00740ad826302ae2b645a8812316c508a6113801d02b6098c50981231471047e08f80f0844f00740ab8b6f0443155460b421f8b9a10946d38354824f15740ac8126843b072c01a411d803211d4624835d023a151c1b7851b1916108a10dc4750032075a10bc10f02120aac62c421387b619a2107c3031e29082e23e80f48413103c2a140a38afa0e341e380a2840b103c46041e18aee310c71c81e10b2907a62bb8f0883c30c0427a416582ca07b40f58b9a82cb26c40f389ba825b0594096413d88e2004409e84aa830335b40c041df886202642a1813f084d07662178e8882ef006425585250a3604720b2c42f06e20cfa096c1651e9a05dc1e7812c82cb05942a5834506820dbc0da8426835f06bc6f541d79dee03d20e8c193087213cc28b8c9e8383004425541bf89f20b5a0ddc00f06b906d62178098835f15141f54195832a2f2c74b8afa832b06540c482cb17f5065658482c71641064e21c8420831705ac6e98a4a83130b241628bda82fb127c645416588da1184081816508da11840818c8f068905de7a68099071905961b7834082c3172475484ff1a41050623c814082bf0de42a14153820610c45e08253068105262bb8c4b073a3d34781838d06a2230209fc5150a3a0e32096c9150a85049e2e48d64824b10dc159411d988a11d42a38cac821717347b2410786e606a207fcd491a550266265809880c30e7407f806107a215f41c7838d00023b8428a8d4109e2312a081c3a1196d03fe1ad8c4a80c30f442be80610c42341a07ec92111a2079448940fb8336067419d40eb8aa62ffa073c229187902fe02088bb1c7a0f6427980bf027a134a06fce67094e150a06ac5230ca501ce1978142807314f45144033800200e4019807304563382066c271058e054a064c4391ae503167828e37089630aa061c1ed0cda3a62060c521120502fe0088084817b118c20f40bb8b023272052c37108c20d82051c3d50a8502860508c0f09862ff2050c4bf0982301204dc1fb0675016602c80d48133131c2a14097800203ca04ac95d122e2554164895681231bdc1b98091165e0d7a048ce5f1a29023e246845a811b019c0c9408b854e0a2a041c371086501f61dd872c80cf035c6874035806a05aa030c5811221017618e80e68017002c7af405b801e0d4a029c55b1a49013e2ae8204809b071475b404b9b0e0ebc0ea8e4f1c0a24143468034805f10440178eca806f36cc6cd403582ce0d141a085e50b32165c2b98904804b0c6c1a040218b0a343200fc51707150076010851f003a02fc00f80c3004a00d400e80210232190c31d80910a9a152401b85bf045201f42d640378a821cf408c800302b200142a6815b1bc20ad4077804d0a6e121a012c035003a007c01081190a9e000c2a681570c3200dc130804b0176030c012825d1aea0b7417d82fd0c4e18ec6e2804f094a03242a180530f661e8c3dd87a90f7a125427385d3052a016c719856d0f71014e2a680530b26016e2d285a708160172029c1470fbe20c43e288210f1e20a410d865b05460c2c2748f84809f03bc2418a50804b00dc061815704c202ec0258a37006a007400f80210232000c0ac80050a9a056c197829101260ac431d80ef1bfe0134012804f0fbe1f14047876f10aa0584484404f828e0074187804f0f921efc3eb87670932196c06d80fb0d0a014c19582ef05c21f6430f87c680a7087c10987d50b4e1f02027c15902ae090c06f80db05ce1e043b9827304de042a012c003056203bc3d180250f51013667784a100be150c2438081081e08246ec402585621d943d68243004a037a01bc0210a3e008401b84a1023200742a685430812013201bc037011a008201bc05306720cc40278035003e00842a780030a76150401b805b0a6e03bc31d810f1eca11fa029c035004204642a78053094a14dc030832d0666030c2a1863b08fe00dc7b2810e806f000c01b811d0132026a030c03500c2190c19d406180a6018401084a50232040c033809680fb10042ca4067823211c466e406180421294010851f00b5014e0278003003e03bc029834280b700d401085370c76121a029c0350042127c29b863b0a3e121a027c0350c860084029805b1702013c068405b8006056401c8ceb1ba1013e010849f00a6008401a804f0a9e3d942fd8cfd0041014e010828f006a0464001815901d600e41a1849f08920d0431d828d08e2150c206840b00f9013e0ac853708ce11a41464035804237bc01a404d881e) (q (ReplayFast.packedGroup 6 0x1a402b802d058a045c0be80e90f61027611f89c080db007408c854f09a626d42a140698a9a00140348393071e015c00e81190a9e146426989b5020501a600e81190482001400e815b04c6000c6f38f291072015c08c81570a9220fc07a84a50a3e36542a180690fee01b404e864f0caa17d4197833101f20e0441b840b081a10240c2812081f305640ad816513b5027608c84a50a8615342a4868b0b5901a628f800500063ca441c801d02b2056c1068c410b4e24a4191859b108217d407c809d108601a43a740f5826200740ad8263107220f42a78427107e000c2a483630dea0d2441a80571bce046c07a82ab000a3ca40ac85f71086048c106872113e23c3c725859b0e9e2104034c7c700d209942b6890c824704c402b801d02b6098c41c883d0a9e109c41f80030a920d8c37a8349106a12bc0be80fd023215343fb81e7024616b432382088263015c6f380030a9e109c08d80f50556056433940e98a9e089c074842680af045402b4123803a056c13181e5132a276c09189f28253007408c851b09a9045600e80031bce03c46ca80ee811b00b400e823d058a0b1c59e4057812a00740ad82630232000c002813100ae3cc40468241107d0236002801d02b6098c11380031e5220e408a87f700da02344e08989098626ea046c01d02b6098c41c8005044e000c79481150fee01b42a784b5084e04a4115882101b602340918976845700742a78d95084d04a641c87f700da00744c180db1b2a208208ac4b5000a00740ad8263044e000c79481190a9e056439082311042036c08a808d805a0564532808d12d60edc6368a62822b04543c88f650251015e0988227012a00b400e815b045612d412180570462092c5a0826f104e1ea408b8afd13120edc0ca84e318da24a2125c54f096a109c212849f005a007408c815902b60b141638b2b13322bdc13788270f520e041db8069104a06543a6840d12a508c60ac815b0461015e12184b5044e00b400e815902b6093c16282c71656266457b826f03ca015c3fe824b0519093e121854f096a109c113802d003a056c5a0826f049e0b244c48d9500ad093e121802d02b62d0413784b5044e00740ac8bdf13822c1c02b8117051a1ec4125cc6d076e0652121c02d003a056c12182c505922a8a121c02d003a056c52f82c714e108ae0988227012a056c1158e6f0486092c43087b700d21d6c127806d1005093e19180f88497007408c8bf8848704c404a801d0232153c12084268457025400e81190456090628c84d4847f0b244c4423d805a00740ad8b0305922fb2119c2cf100108c672b8e9a845704c4113801d0a9e109c3be87b701b6365441642278a9e39cc6d48426826302546f3811b803a135c016815b04c6000c002811b107e3ca41138131098613040588aba826308ac25f89e702622b22115c9df02622b0a113c01d02b6098c26b883f005a089c05c8b32844f089c0588a66844f12f4306417d803a056c0be8aff160d05f60ad8bdd003a056c767411b803a135c016815b0212046c1648bdf17c62a8c4e084bf02621eda08dc10901fa007426b802d02b2056c7a78b0714be2bf44c484bd04de21843db882d00da395c7cb4109805a0074162810581723d3a07ec01d09ae00b40ad826302b22bac5a0883f058a3ab206fc15915e202dc5de4095800a0fba016c095000a00b42a68c74812b037c00e8095003e00b428b854f0232134c050842281bf046404a85150a9e0074269841b02a102861a080050a9a100c06f4095805a0074002854d07260254750880302b6089c00e8263012a20fc11882cb005a042408d80a110e601ac5e78451152a153400283930232000c0ac8eff0a4608f411580f107b204140be80fc846300740ad8095005a153400283930232056457c8ae91dfe148c750822b10060f640f2898a812b0074016854d000a0e4c7508095005a01ac118854d000a0e4c113801d02b6098c0ac87f7046613045d181e703ca30241ec89c6847b0c946f383d91b8508ce04a801d02b6098c3fb8109107a00b40358231023602840ac8b0d15d211440f281e714c2262c05f8b10812b00b403582310a9a00141c88393044e007408c81590482186c1658ae9012a3bfc2918ea104560f644c581e51012163c3ed4095803a056c0e183a3012908c6113815b15f213045e7422b821200b42a68005072600742a785490c9e377c74a411b8a9a00141c9801d0232153c00185491dc20f3c1b082791d2a193a084c54d02320014016839319de147470d8cf2814300b40358227003a056c1318b09032a2fc4260883e80d7153c002854d144a109a02ac01d0232145c26a402d805a007408c854f00aa3a0428e8cef09aa109424f806a80ab00740ad826309ae089c0508231107e08ac2aa80548143007426b815b04c62c2c08480a1107d0426113815b16160b2c5e64055844e056c5e882cb161d00b600e81190a9e055c016811b16c6015426b84d50a2a3d9429c8f050211046e016823d044e007408d84d7046205f60ac8157034e0b9c3e9411b805a153c0ab8f6502a210bc21b8261021208ac213811b1032204c1c088110a3e0e940be410982ae0984113801d02b6098c08c800309aa146c28a81d7021208fc11987a7102e1db406e8a6105962a52119c241044e056c13b82cb04660b62120c01d02ae056c0b18b50847f) (ReplayFast.packedGroup 6 0x31ec257854280cf08440ac81570fee08540d287c680bb012400f801d02b6098c2d38075108208943a7402b80ae17bc024859b003a056c1318003000a055c6ca85f7107a210c015805d11ba3cc413f80670b56169c41c884107e636042b680e70f8d019e152814b11ba035c32d849100ae012432486470bde166c00f8065003a056c13181190fee027c2a180671072123c287833b05ba01ac41a85db094e134c05f883b107e03f420c817d08ba078c5cc86f080d7143c1a483c30dde117a033c14b11ba035c32d80570bde01242cd801f003a056c13183d90b4a01dc02a88410e9e20fc1ff8105011e20d4253883a805700740ad826300ae17dc4218d95107a124400f80490c92191c08c800300ce3ccc078802b013e044a015c0570bde01242cd801f003a056c1318003000a16ac2d388390102210401583f30f8e3dac2b68d7e80cf001400e815b04c6000c79480570bee210c32d8d95107a17bc024859b003e0194016829105560a9c1548f31018e20343e3806706221fdc2d585a7107221041f9819680cf14440a381390d321a5434086c3048a1c0a02bc01d1c2a0124016801d02b6098c08c854f0006056400285491e52019c2d58929064614e428f851913fa20f402b84fd084e384c41081dd01ca09c45604067803a056c131800500063ca4024801f005a04640ac87f7010a01fc09a83d907be169465580551bba194c420848b107e2084197833104321434034806701b638a4252877080d300740ad826310421fdc18880490b36007c032802d000600140ab81390d321a6c34086b503de099c0b787c7005606b47bb8f3080930074034864f00d2012400f801d00060014293865106460212034c049003e000c00280690a4e192c15e808480d3012400f801d0006001432a8e6d11b50126024801f003a0464034806b1d42148c6e18325026a03d42a1406b803a148c3274069803a3a4a02bc00302b2339414640498a3e00740ad8263009239b43fb40498092007c00181db000a365c0428069093e046467783428093076c00f801d02b6098c02b8771094a0124034c1190006001404281350a3a150a02bc01d003e000c07b805701de04ec6dd4057803a056c13188210006001402b80db11ba3ca202bc02d02b2015c05a8a5c80af055c0ad8d6703ce29d42ab8a9f00ae056c00e8aa314be098c08c8a9909823b7441f40578a9e3d4a00fc01d02b6098c0018159000a01b406e801f1b52015c7988f2900d2208406d8095041a1fdc099848500d63c72034c01d1b2a007a02bc01f089603740418057076600b400e811900060564002815b048601a416280c301f209bc36a81951c420f140a0820d1dd101a606e8243003e112c0418057005a007408c815902b62d041378069012a083404681ed1cb21fd40ca828d078a050204ac0570232007c6778083078e2cba034c02d003a056c04e401f81ba020c036805702b2056c00f852507aa0834034824301d208cc0618095131101a60ad815900ae020c00f83d5041a01a429280dd00da007413180c70fee04cc24280df00d7079454e401f8106015c00e854f021201ac211801f0141030e016801d058a030a063c003000a031c79841098232020c002801d09a638e2082c3fb0ad6360207ac1190a9e15242548e030bf903a60ad8159041a03740368243011a121411940dd80da0452063c83d01ba3ca2041c057000604640848cab1792001404140c3822e03e204ac15b1682015c1d9802d003a0b24046824301862702036c06d00ae149408c8e5f022501b602b80951cbe0464002854d00da320477f4095818e015c00e815b04c604642a7800302b2001402a811101d23ca441f87f7028e143418881050236263c4cc8137130e228c25e84b90d2a079c0ff899500d23a0407a809519de26341f68407080a20d4365874f10820da41b3890c82370414088801d02b6098c07487f700ae068c0f2840701fa01a404a4105803a056c131805700aa03a441f8111018e26240be81a300d2101c04a40e980ae031c074802d003a015c0348104822f0b1c0f289988223015c00e8ea08213397c02b40f9805a00740ac815b1d5a2d0207ac3db07920252023c0470d6103a672f8094818f02d401640958232000c2a4854307c61294257836080db145c03640698a9e370202bc02d003a04640ab815b00ae01a404a80e9021203e45af82c5059203d426b812909f61ec408887971e26031c4098247147903e608480e9012a015c00e80f9022e135c0be8860822f056c0ab8ad7005a153c27d8117102607242388ef8822f091c1248a1108762c12084c15b00d200740848195012a00b408b811b058e26641db8b2a823726241db8afc822f00740ad82c505922f7c1db89c0821303a404a80030a92138c1b1852108f6046a074c09500d2015c016801d0232000c0ad854901d2045c16282c917be27041db83bb0212062208bc0e9012a01a402b801d0232000c0ad854901f2262457e83b707760654084c08d1cc2014c2a140f9805a01a400e82c702c6155459c40e98232007404a84d500d22184074810902f903a608c801d012a135407a886100d200b42a7815902b6109421380f9160e266457b81e50ffa015c08c801d012a1354074854f084e01a46ca8929049611dc12140f9803a000c002861b10ce36542f28efb0476204a07ac861012a)))) (q (q (ReplayFast.packedGroup 6 0x68e2aa89c8832b02e40ca41a18aae265a0cbc55517b10656114818f882e06120c6ca7d0aa62a020c4c9a90aa626920c2c0b5030905f60be8b74830b059405b8b6482fb154c5bc416f8aaa294a0b2c0b70aaa02d40548c07148a133c2e78c6082c7155c5f34161877a0d3c62a415388e2054a0afc55517c1056e0e18c5482b315544f541578aae1554617415580860fba0a6c55517e500f62c08df7073e3434648803c829715546034147816a02a40578a00828315544e941398aae302a09bc03f0402376a09ac447056503e607c8555161e00b404040f9805a03e2094c3af1b2500b604e855515b204a40164133896a311204ec02d0a8e3d9404e41318aa62bca094c5471eca02ac506408381060494046408395c2049404141199e0a046471b405f8aae049458f402d805a017c0948cd3011904a602f802d15c2154c6698ae481f3048407c40d5802e07f42bf804f1d1607c406a8154824302e456f40f984522b62040c0b901f100b6040802d045202c42aa8a688237111c0d4834506ca0e5462d41198896313a040c02d023501ae0588ad8805b017c035805100aa0464040802d0242048e05c808482430204114802d824239540ed8ae715be2b6c56c8eb1076a00b2040c5cb0101048672a8285002e362c10585251a99027e2aa809e82372b640588a5a82332b5c08bc5551601045605880df1eca27e2089c5531435044653481098aa629b2082c5cf00d103e658c8b2c80ab11dc02a40f5966a154c59d406b80d603e402f85c5039a03d4028805f0b8a041404081090aaa105c0288ad915b62b9c56e8ad7058e0adc0478ae282132c7459c8b01161e12f416382b7011e2cd2082c05f0b8a03d400781a7039a003c20b8051020a135c084855504c6135c47c8ae715ba2b5c0c88f37113104261318ae111fa2ce45808b0f031a12f41638898820b171404040fd9eaa03e6046808315c103de2e6808081eb03d404280f51eaa023207acadf15c23d5404140e9973e0544218842f0a86039e28c846e81cb02e40568a1281bf029c0558a608007000c2bd40bb800602ea06ec0031155036e0018c4681a3000c6bb40c780063b4a061c0031a9503060018558817f000c75240a18006327204ac0030bb9001e00180068123000c2a8405f8122025402f409f816629a204ecb0f0156286204ac5551ead017e048805f0119024e6bd847503a2312202fc091010a017c03f409180ee017c570808300fe2b7a047c0031ac901fe21b8f051c6e05845fc405f80fe017c046c5550aae2cda007c00f012102162aa8b2c8107154c572407f80fe2b82040c00318fd01fe2a9805f15c901de05c8ad880eb11d4024406d9a121a92035caef0aaa2b52034c01908ea1af46224067809615cc70b405f80063b0a02ec03f0371016612c8c5f035200c402b401f8006040462b8447068a31a406882fb003d0146306805080af111c02c834480ab000c2b085cd1b420d5428c8d4f0c461542028cb23164a3d542a98b288093172400c86bd0d3d011e12a81a0805b0edc5718207130900ae1bd815e80470d0c1ca83651af9007e28080510255007623a8420800b22d41ee88e28007000c2aa80048007000c016801d02ae056c5af890f04990016001802d003a001416282c716710016001802d003a056c58082c917d5000e00f801d02b6098c08c854f0006001402480570056191c3248023013e150c02388410b4a021446e846b09622c6a023c01d02b6098c02b85490a9e00ac08c80490c8e007c011809f0a8612a441d848b10421fdc18685ef00ca00b400180050a9a16bc10c85ad07b2015441f842501fa09bc0b787c7008e1d3c03b82351e52143409c80690d32024c157866110861cd44064047803a056c131802b104200b4024801f0a92008c2a685af0b5a0f642a780570232191c04f85430952015421280fd04de20fc32e883b0c9217bc0018005010e05341ff8e91011e11ac41e402380ae01243248647003a056c131802b1042007c01681190a9e00142a685ab0b4e07e4420865d00be2c6c049833b05ba019c258805d00ea150c3a7814d00d637843e382950d9209ac011856f106a10241c78129084e03f2011c15b003a098c0158049003e07e402b86490c8e153c02f8b1b0126169c420806700ea1d3c032859b1bc21f1c08c84b10a8615340ab8dfd121a1c5c0118679106a32bc204804680d700740ad8263003e019c03a874f0092169c420859b031d019e00e815b04c601242d5883900be20f428780570c8e153c0158649163620842cd801f00ca046400180051e520c3c07281390d361b941e18835095a31ec2a1405f803a056c13180490b5620e42d3884107e6197402b8647005620842f7859b003e019408c8003000a17d4421829900ce3ca404081470a260c3c02f88351ca6126438e87270dc61a5438083c1026e0dfc25d84d5107d019e00e815b04c6015c2fa8843009216ac41c85a710820fcc32485ef0b36000c002805d01823cc42b38d80805700740ad826300ce210c6ca802a80cf17dc02b402b8056012400e815b04c6019c75085a50fee0864420406780ae0124324802b003e00740ad826300060564002806711ba0a1c04282a90b4e1f1c111884080cf00740ad82631072015c0248647107a124401585ef0b36007c03281190006001406b827f00d620d4033805d01e2) (q (ReplayFast.packedGroup 6 0x17240078194804f035c00280b1034a262a002c0690092009c0028069031e157c0828d6680d3001405285cf009201a40d0812500de1994041406f816201ca034c049014a001403481a118a2049403e80710aea173c76f8275014e01bc523407d8162047c03e406f8b9e0eec0f680e118a612d435386a51a3e10940f2866f0dba1c24236835906ae317403781ad0b3e021c1ca85af0829020e60d8ab10266020a052c18f000901ce0398ad2804b15e40e580251d66164c11b8daa80fb2b442a98aca804f07b463684b500f90016013837f00b60012041c1ed028a19ac36d812f0d46341462c405b803211d402d80a50a8e109c0eb8150800b009c002804900d2020c55683bb03da1684385870d0cde1aa40378d61010e061c7278949011233244764083800a3d5405a811080e7154c567406d8a8e3d92013c0690ab6009c0a1806d0ab600141bf807300e32abc2a98aaa80db050c2ad800500d201241bf80b500e605b45388a6f019a020c52f400f8ab601ca002c0b1001e012400280a718da12d4070822b148d001600780d700d2012405880710b92029c0028f65148d00160f6806d02e2314c0c38eef000901b61dd806c80e302c402480af00e209d460e8553161d01c60348049001e02c406b816d051a03b4353866f0dba03fc0f68071035a03641ca8345043a35ec66b8f3f041a225207fcc190aa63042076c17302ea061c7598bd2801f156c034800f004f1734461400f8162050c0078c1d0aa63052007c06902860124058855b04ea019c00780af014e2c3c2a98a4912b624ac21c808903220d0c1b280268107072c2ad8e5d001e03fc0b34069809201a40a98083133e01240348153010602c40d0896c81070124034815301da157c082808302c202d453b4161815e020a038c3bb00e103b60b0804900d2054c0bb80ed034229da076c04900d205840bb81530b9e0684076417782a605dc0588b690776326c041417781622db20b0c18f00d1050e2e480dc822b02ac4b140ed9eca02ac4fd40699eaa01d40348049022a157c2ad80ed0aaa154c5c9811f172903b62af854701da31ac5c8811f877607b40368eb481db155c7b280ab14a901a603a811f0b9a01a4076411f809205b41bf811f028603b403a414388ea006403482831cfe31242a5893307ce37cc00e852518b203c41558289065a0cc431c8d2d067a164208fc11f00eb01d41208160823f0dfc03980ec822b091408a40ed816206342ab8555159903860a2866b0db6038475d40a588ea0a0c62483e70a721494049805b043501ce23a80190426006423a805b014a047c049821700e6043a03ac24116cd01260c9801b0ac60dfc0bb824308ea01d473f8c49009203b407884af0126086c78f824081db03b4292804f028501260c98049048705dc0c9824b01be090c0a3c1471425090e121801b0ac6003c052824884870dfc01680af048508461088ab282c7058c54a424b82ee2aac0578b0e82ef064c1bf80b5049605dc016404986fe05dc024424b815602d405881930036158c1bf800f014a00b44fc824998f210e46bd810d14b2033a0c9c193174a092423a824b0a8e108c2a984371751092e5d280750aa62ea2124ca85015e2ba20c9c0b10326151c227847500323114211805b03af3d947b1842f023a075a0c9c0ab016a092423a8e7f189232440c98a0e849302d40588a5c848f02d401642458aa615544d442438aaa29da0bbc5631aba312473f8475003602942838c91033a024c00e810f02ee047a120c5530aaa2daa11fc5530aaa2d6a0d0c5cf00b63d940d0423d8aa615545a641df885e077a11dc39d03d105de23a817683c30e740f04235856a351a02bc05718bd08ce2178c8e8463373c460422b8b9a11ca06fc0a901bd039605b80e480b301647774227873a22a2112c39b0689054e0ae81528447100c7a442198aea364a08ac1151349085610a8b4882c7029c51c409d82c62d5a024c37f009202d404e42158aae2f12024cb67042a11d45d285630092058210ac37f013a02bc5554211814e2932105c949014e2512104c15303fe2d92100c55316fd07fe01e81f9816a03e2040c0b5010107c62a98c0a825315d409441ef816e03e20f3c0b1015627fa0f2cc350c4d078e4f08c5112cd077605c8c2883b715d46448ed9072a16bc67f4153807a054c07c41d18aae27320e6c5af1c4d06b61dd8384834f27242a989cc834b02d405789728343173c00c8c4508ea1334211811f0956227c19788fe832b25ec2a9897e82a706546288152832b02a405a85551489063e2ad8002830b155c61b416f815228e20b2c0a9148903ae0758c0282c3155c60941598aaa2ffa0a9c0b702a602d409c41538566111c054816e817b155c05e41178aae056208ac55713d502fe2ab8c02817b155461c40858aaa30ca01ec03d00bf173c2678581084e109424f839d1782077c20188c0807b00f40c7818515bd00f6042803d017e01042c084cf07260f5c5cb8e3d1c3636942e7816d0aca06fc05e8102807b00f4042818f02ca045c08a805e810b063c0b2808480bf021402f8f550341017e4a685cf099e070c2aa805f084e1094225849f02c210c41ce80a31669017e02f812d873a04b208bc165031e045c042811582a6173c08a411782ca063c58684cf1c46045a0a9c5cf099e109c212846502a5063e0ca818f00ed) (ReplayFast.packedGroup 6 0x15404a8b6500aa01da057c11b023902560fc80950143006c02a8021073a05cc4c8834508621074051409580aa0482037c06f154d023e0b28b0e811b037c0a34055811a006c02a808f01f202bc05d8b0d0b92028404a40bb820a0392057c08f011a038a050c1b11315025604a8b10811f02340d180a1011a006c04780af0152047c0628a40815f0284076808f80360284046808f0142023405b80a9020a290a056c39d1af50286046807480ab0234114808d00aa028405b8f55138d028604681d080ab023400d80a100aa3d54047c0b701522ff40478a4280ab02840468edb015a023405480af0176155c60c8a49155e005c02a40bb8036023405480bb004608b205dc08d017d015636c8c5100a902b604680b7027102860468155014202dc5e7811f02dd028604681551db5023e2238d72811b07e404780ed016a023204ac55d0afa0242047c0b50245021e058808680e3010c38d401b80e2006c56d80b516c101c600d8005025a001400d812080ab157402a811101a9006e00d8071029901f60178bf480e3006c03e4037895e0df200dc071000a052c00d81ef00c2158c01b8577073a312c621809503d1006e047801b02062d82047c08f00360532047cccf003601d2024c5051459006e00d80490142023c0568ccd16e226845bb8575077607ac0ed81bd1a26346435683950e0e073476640ad811e01240be408f80920504024808f015a33340ab40ad8252055a047c0a10092006c047855512be33340e18555184630b410c83951a31028602480a102fa02ec2ae81350159028602480b9011e3d54614408f82ae012600280b9028600f404980050109006e00d8181003601242b185830291006e047801b00922d4a00dc01b01722dcc2e78f6502e602b200dc0050036331405c803c811f023c0248196811f01f42b1814f011e01f603e81dc811f024c2c185630142020a020c01d00f615842e6808f003a01ec020811901b20084074837f015e00b2074c5571eaa2aba06cc01d00f6046402080d9196202bc55340d9803a32c40164041808201ec00e856101ed010602080d900f50106020807b003a1734074411981ae0152020c18500f60074020837f00aa02ac058810b140a04642ab8a068083007403d85cd1eca007403d80ab016230340998a03008215dc10f84cb0ca9061603d802101b3158400e85cd011d01ee00e807b01b106060a68b6080ff02c40558a0a80fb3d540ab407b81260074658807b00fa0494041407d803a32c40028181024e01f203dccb1003a01fc093807a80ff0074658807f003a0014041818180422dc2001c55d000505de09a807482eb02dc7ab41738aba023a0b8c2270e56310a0b0c161170900760b88cb1003a03e201ec03d16c905c665881ee82c3166c0564149814201d201bc01b0ac600dc11b8d2c8287160400d856302920e746258dc91ae237d41114049999e0122081cccf00e902b601080ad000a2d84035c0ab144500f60498b7a804300845b480b515c50086010837f0262050c0164021804207e45b14021826200f41a3806b01b6010c21c8007044a18dc44b84cb0042040a035c0d700d629dc05a8a5a828b11942a14131824204b603b8b6480d702bc0354115822a267a06dc199025a2b6203bc0b700ed035e02080da815b0474056403d826200f47aa80d68133031403a403d8262026401e802d16c6050e0118198826715842e68017050a11dc61d4131813200f40f78b64825f2e1c2a98b82822310e40808c69191a28a2011c43900460d1204cc1f9007b00f404c80ed01ad026601e8b6901722e1201ec03d068e0e7404c8b51022204c46d28d0b025d04c638d80ad944202b45b24111808206c44cf4099807a0484076805f009203b41ce857702622e7c08881d906820d1404c854704760e344828db51ab104c61ce8347025e01040d88345130a10e40548962825f03b41ce8d571c72383c0f0820507d206d4009833f194624146da8180824302d4090411d815602e45134105888e312a01ec03d01da0dfc04080fe807b035c052812f023a0e746bd8577007a041402081b1031104be1bf80ff025b02ac05a8a0c823f17247b2411d823a0e741a284470091047650f80a915ad04461ce8b9f03be0d12082c39d1c72383c2698e67068903fe5b180ff00ea0e740568cb3144103fe07f8b648207371c51482ad020503fe03a80ed873a3482075c39f1af50276223850281270dfc0fc4071800a020200ec0b5180e15545b240159c0a05ac0e58044800b01c423a8005002a00741e983eb035e0d742a3833d084501ee041807c803b001400a809d01260074003807108ea001403d811d085e3d8200ec07108ea001400a80f1043607046a8801c81c304c4577409380e201b4049400f801e185a06ec553143103667aa8074804f3d5401340d79726154c5c640a5847a085204ec00506e6345c66b8431085e0e941e58233037501c604e80711eaa2c3c2a98b12813b3d5403880b10221021e05589f880e302bc7aa80b500e1012611f809c800b04b4002400f865e1952002c087001e00147aa8048810f00140588f5501d5020e2aa818480fb08045be4073808a001a037c0b1014e290202dcbb70aa62ee2024cabf0aa62af2013cba90aa62e92007c00f00b500167aa80050092009c1bf805b032901a62a9897a8093009c002837f01ba))) (q (q (ReplayFast.packedGroup 6 0xdc02380490b92016c2a98ba50192016c2a980ab146501267aa805b00920292010c08f000a008401b804700e62e9c02e804b019202ac51a4073806e011c011809300e628c2049c0b50156283a024c5d11eca358c2bc80488107024c041408d811a020a04dc1e702c5021604280828133026404d40398ac2173401c4055800a015204ccc0d0031023e7aa805a806300c404740559eaa015202bcf5500ad01de009801a80eb31cc03b407381522ba2034cf55000a0262010c5570041016e5d480b515e5015e0ae80a4808f011c02b8bb4808f3d5402d402180422d1200cc0470032029a023c01b0032011c58b802e8033028404e85d1013e006c00c81c50af201d46dc80b28033028404e85d1013e01a400d80190076005c0394069815a028404f801b013a174401d80a3016201a2051c9cb138a008c05140b3839615e475340ad815a0312050c55301422782056c5d1000a154c0d380b913c1027e0598047015a027a059c127015a00ba057cc791be201640b340ad80362c5c63c8093008e154c4bd80b11391029e7aa8046814725844b280a712e5011e4cb80b5139900660238e051c9e361c1d781d50032140a03dc07b04bd027e2a9809f12cd012e4c380b51359000e00380450006012a04ec417013a154c0f1809f8152264a04ecc51024a25a4054899680e307140388094813705a40b581d301f502560e280951c8636bc04d404d838a013403881fb1c8502560fe8e428127013c04280591b9502360428cf903a62b1a042c01703ee013c19d827b0aba013c07d81828107006c103807680fb0a9c78d4075839636b46b7407185a20b4a030c0610129018e70082811be1016607d8df104ad015e05c8ba080ab2ebc2a98bb080a7014c05a80b915d9014e57480b71745010e47080a711d900de02180368093072c72e818b1ba606dc12f82fd1b5e168c2c940479c9e075403383af1b0e15d403e403d9902043a01dc39d00aa0d147838034807315dc69c4009807200f4004803b0012154c047403d8072002405580b5143602d4055800901b900ee52480a9162500e60048f55005f039401740378aee0e746764031815602d450c402f805e02ac0548b0c805f290c05a8a16805300a4017820f04b23812017c43b04b23caa015c5c31b5614fc6138d6e805310ec6cf4009801231440178029005500be00481ff005302040b680090052002e00581f1018e002a016c08d163d00ae0bb80088053171c223805919310066065802f00c5002e0ba8c0680130064033800b08720d0c6bd8409000a00b400c8047001635ec0858439068600a40048a59019e00c40b38df1017e00ac3268b308053002c21c83431af610240028029005b0df401280388053002c00c8439068600b405f80291d6600c4514402d815a002a00fc0bf1af60e941a18037145100660058019003e00b408f8074803f10e403580d70186007c0758333145204ac15880d28033002c21c8d7b073a00f408f80050032020a014c439008a28a40148006804b001401b8c76803f047c21c8a51055a043200cc1571ae6045a005c16d0032015c00c800b038e3acc05f85791cba00ec0e582350c7236dc0128bbb03e60cec18c8e4280330064038800a8033006409880af0109006600c800b0262012400f80930295007e659839503520d940298107003e027406684bd01763472029c053013d02762aa80b31595014e659839500a6028c04e40bb876a0e0c1a540a3897a1a841c385550db602e435189271de2272204ec5550126305a029c5550126304200cc1310032021409880af0033012400581310126052c637809319660e540d48365044212f41c385550db602fc3688018809304c405d80bc80170124005813102be02e411c400b826202fc029839d11820d1465981e90016028a029c13100a6052c049808480a704c4060809d015e02ec6598395019a014c2aa86df0cbe02e4608815b12b1027604e80ba818304c405f8573017606a465980c106ca0e5405780cd00a61b6c36885550172006660a8d2f01662fcc00c8aaa819b155405c8c16815f02e40ac40a380aa373c19a8638801723040578991073a0d140f4820506fa15dc05f8543027e028c28d800b017a027e05b809e811b154c58e4049811a2c5c024408d81722c5c04680c78aa610b2062c55313a502665f9855317ed023605b8b0e80a712f41c340498102302c2a98c06803300642ad8053009237d46a1405780b2317c7778057045e06aa03fc07f0421021e04680b5010d024e0ae809280af096402b407b97de006a020c041003501de03d801a80d710c4112401d803a006a01ec03d00d601dc4d1811f022901de01e80b9133d01ae0c4803d80d601dc04c8b73018a0584030803c818b01ac03b801b168e08240358077018a2dec082806b00ee02645b980c5015e2dea062c06b00ee0dfc01e4075816a01d205fc3ab088a0d12057c061189608ec1188055066a33d204cc06b0036026403b8b4704122d1c5b28b8b017e2dec1db80ae817f00840638b89019a2d54021871b0239026604c80bb817201d204cc12f00d7026405d80bf000a047c03540bf800a2d8205dc099000a05f204cc099073a35ec06d4099848e026407f40a1816e264a04ac39d068a0d044c88dbd04750156621820502e1006e05d8055012a267c00d80a101322d8a050c0a10177) (ReplayFast.packedGroup 4 0x214046804f0666372c1d283ab00b200f400a8d9501e2149c0df8c96802b025c00a8144804f006c034402180c200ea001cc510006036c001807502a6015a001c0030023002400d80268007314404385cf02e6017c00080170006001c01080108047067c7278d0b0d6e3734015807b033e004600881671b9605a4031817f004601e403e4025827a193a010c19f0336067400885cf18a23d0c0a8889f02f22d6409d80ee801f003c2fe400d9eaa067c0068d5d02f615847b2802102a1008e0fa8203067500860cf800d1a161adc7b3808b03923a3c0198f188037006c05880b50042008c0048d7b1eca03ac03584390732151c51480251aba040452e4023806202d40558022804302ac05a805100422864011cf550225008605880b5004229a405880b500423d5408440218036002405a802100520382010c01b016a00a463c80210046020c07a402b80da3572010c01b015602d40028a15005200b200dc0b501f900060048000802b11c40794001802a000400d802103963d540c58dd3012900560178001800206e400d4001800200fc00d8021038a00dc0e58ee3015e00540238dd300e2025401583131d09011e00d802103963b8c0598dd30099006e010801b007e01dc003402180a6015401080471eaa04dc02d85570aa6072c5a440478096)) (q (ReplayFast.packedGroup 3 0x17342b0815101ce10bc2188543074a00d40e781d304fa00040328013183e382404c40018022009c020800d000e17340a88431085e3d542b080e70a860e941a08365021604cc00d80d1000600d40e981cf04fa003c225834d0da61abc0488587037a100c2088067007200040028019138601fc021809b041601bc0d98089189a186c447400d80060044013804100ce3d54011800c800f000c00880270082019c00280070872007a003c0870022009c020801500063d540108017000e019c0008f65015e151c6008044802b000c7aa8011004e01040108017000e00540338001008a0094598401580063d540108017000e) (ReplayFast.packedGroup 1 0x240018001005e000400280070002002a003c0010101001658b801c8007014c000c0030022009c020800d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24473 : (runProg 6 (evenMask 217) (s24473,get4 s24473 0) p24473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h66 h77 h89 h98 h116 h118 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s24473 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4398,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1190,(R Z7177 u89 89),Z1190,Z1190⟩,⟨(R u112 Z2058 112),(R Z7708 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3054⟩,⟨⟨Z348,Z4710,Z348,Z348⟩,⟨Z1403,Z7317,Z1403,Z1403⟩,Z2237,Z3434⟩,⟨⟨Z593,Z6794,Z593,Z593⟩,⟨(R u96 Z1560 96),(R (R Z7428 u77 77) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2389 112),Z3762⟩,⟨⟨Z985,Z7066,Z985,Z985⟩,⟨Z1873,Z7545,Z1873,Z1873⟩,(R u113 Z2724 113),Z4110⟩⟩,⟨⟨⟨Z159,Z4470,Z159,Z159⟩,⟨(R u32 Z1218 32),(R Z7204 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7769,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u127 Z3143 127)⟩,⟨⟨Z403,Z6035,Z403,Z403⟩,⟨(R u32 Z1430 32),Z7341,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2273 112),Z3498⟩,⟨⟨Z697,(R Z6818 u89 89),Z697,Z697⟩,⟨(R u96 Z1606 96),(R Z7460 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2434 112),Z3860⟩,⟨⟨Z1029,Z7086,Z1029,Z1029⟩,⟨(R u118 Z1958 118),(R Z7580 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R (R (R Z2813 u51 51) u53 53) u63 63),Z4182⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4538,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z7240 u89 89),Z1307,Z1307⟩,Z2178,(R u127 Z3251 127)⟩,⟨⟨Z475,(R Z6630 u116 116),Z475,Z475⟩,⟨Z1480,Z7375,Z1480,Z1480⟩,Z2314,Z3596⟩,⟨⟨(R Z773 u77 77),Z6899,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7489,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2481 112),Z3978⟩,⟨⟨Z1100,Z7117,Z1100,Z1100⟩,⟨Z2001,Z7617,Z2001,Z2001⟩,(R u118 Z2882 118),Z4258⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4630,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1357 u89 89),(R (R Z7296 u77 77) u89 89),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2217,Z3333⟩,⟨⟨(R u9 Z524 9),(R Z6753 u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1521 32),(R (R Z7405 u77 77) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2351 48),Z3675⟩,⟨⟨(R u50 Z896 50),Z7037,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1815 u97 97),(R Z7513 u89 89),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2616 113),Z4042⟩,⟨⟨Z1154,(R Z7152 u116 116),Z1154,Z1154⟩,⟨Z2024,(R Z7667 u116 116),Z2024,Z2024⟩,Z2985,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4414,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1195,Z7186,Z1195,Z1195⟩,⟨(R u112 Z2067 112),(R Z7714 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3081⟩,⟨⟨Z354,Z4737,Z354,Z354⟩,⟨(R Z1408 u89 89),Z7324,(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2241,Z3451⟩,⟨⟨Z613,(R Z6800 u116 116),Z613,Z613⟩,⟨(R u32 Z1574 32),(R (R Z7435 u77 77) u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2402 48),Z3821⟩,⟨⟨Z990,(R Z7070 u77 77),Z990,Z990⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7550,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u118 Z2774 118),Z4130⟩⟩,⟨⟨⟨Z176,Z4486,Z176,Z176⟩,⟨(R u96 Z1232 96),(R Z7209 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R Z7776 u116 116),Z2136,Z2136⟩,(R Z3179 u54 54)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6206,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1444 96),(R Z7346 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2280 112),Z3506⟩,⟨⟨(R Z720 u77 77),(R Z6835 u89 89),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1639 32),(R Z7465 u77 77),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u48 Z2456 48),Z3864⟩,⟨⟨(R Z1039 u116 116),Z7092,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u118 Z1966 118),(R Z7585 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2823,Z4206⟩⟩,⟨⟨⟨Z261,Z4566,Z261,Z261⟩,⟨Z1316,(R Z7245 u89 89),Z1316,Z1316⟩,Z2185,(R u127 Z3255 127)⟩,⟨⟨Z501,(R Z6720 u89 89),Z501,Z501⟩,⟨Z1485,Z7382,Z1485,Z1485⟩,Z2327,Z3617⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6921 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,(R Z7495 u116 116),Z1770,Z1770⟩,(R u113 Z2514 113),Z3994⟩,⟨⟨Z1127,(R (R Z7122 u89 89) u116 116),Z1127,Z1127⟩,⟨Z2009,Z7627,Z2009,Z2009⟩,(R u113 Z2927 113),Z4274⟩⟩,⟨⟨⟨Z309,Z4650,Z309,Z309⟩,⟨Z1369,(R (R Z7301 u77 77) u116 116),Z1369,Z1369⟩,Z2224,Z3351⟩,⟨⟨Z545,Z6765,Z545,Z545⟩,⟨(R u32 Z1531 32),(R (R Z7412 u77 77) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2361 48),Z3716⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z7050,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1827,(R Z7518 u89 89),Z1827,Z1827⟩,(R u50 Z2641 50),Z4062⟩,⟨⟨Z1163,(R Z7159 u116 116),Z1163,Z1163⟩,⟨Z2028,(R Z7676 u116 116),Z2028,Z2028⟩,(R Z2994 u114 114),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R Z7190 u77 77),Z1201,Z1201⟩,⟨(R u112 Z2074 112),(R (R Z7719 u89 89) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z379,Z4923,Z379,Z379⟩,⟨Z1413,Z7329,Z1413,Z1413⟩,(R u48 Z2248 48),Z3456⟩,⟨⟨Z621,Z6805,Z621,Z621⟩,⟨(R u32 Z1580 32),(R (R Z7440 u77 77) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2408 48),Z3828⟩,⟨⟨Z999,(R Z7075 u77 77),Z999,Z999⟩,⟨(R Z1922 u97 97),(R Z7555 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u118 (R Z2781 u114 114) 118),Z4146⟩⟩,⟨⟨⟨Z187,Z4502,Z187,Z187⟩,⟨(R u96 Z1241 96),(R Z7216 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2167 98),(R Z7785 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u9 (R u1 Z420 1) 9),(R Z6345 u77 77),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1451 96),(R Z7351 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2287 112),Z3524⟩,⟨⟨Z735,(R Z6872 u116 116),Z735,Z735⟩,⟨(R u96 Z1645 96),(R Z7472 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2460 48),Z3874⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7099,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1970 118),Z7602,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R Z2861 u54 54),Z4222⟩⟩,⟨⟨⟨Z282,Z4582,Z282,Z282⟩,⟨Z1330,Z7265,Z1330,Z1330⟩,Z2204,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z6737 u89 89),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1501,Z7392,Z1501,Z1501⟩,(R Z2343 u77 77),Z3644⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6960 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,(R Z7501 u89 89),Z1796,Z1796⟩,(R (R u113 (R Z2521 u97 97) 113) u114 114),Z4010⟩,⟨⟨(R u118 Z1137 118),Z7138,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2015,(R (R Z7637 u89 89) u116 116),Z2015,Z2015⟩,Z2946,Z4290⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4666,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1375,(R Z7306 u77 77),Z1375,Z1375⟩,Z2228,Z3392⟩,⟨⟨(R Z560 u73 73),Z6771,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1535 32),(R Z7419 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2375 112),Z3724⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7056,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1846 98),Z7531,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2648,Z4078⟩,⟨⟨Z1175,Z7168,Z1175,Z1175⟩,⟨(R u48 Z2035 48),(R Z7698 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3009,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4450,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1210 32),(R (R Z7196 u77 77) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z7727 u89 89),Z2084,Z2084⟩,Z3105⟩,⟨⟨Z386,Z5368,Z386,Z386⟩,⟨(R u32 Z1420 32),Z7336,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2259 48),Z3463⟩,⟨⟨Z676,(R Z6812 u116 116),Z676,Z676⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z7453 u77 77),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,(R u127 (R u112 Z2430 112) 127),Z3832⟩,⟨⟨Z1015,(R Z7081 u77 77),Z1015,Z1015⟩,⟨(R u98 Z1951 98),Z7569,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u118 (R Z2786 u114 114) 118),Z4162⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4522,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1247 96),(R Z7227 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2171 98),(R Z7820 u116 116),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6425 u116 116),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1458 96),Z7368,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2303,Z3572⟩,⟨⟨Z749,(R Z6890 u89 89),Z749,Z749⟩,⟨(R u96 Z1652 96),(R (R Z7478 u77 77) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2473 112),Z3878⟩,⟨⟨Z1091,(R Z7107 u89 89),Z1091,Z1091⟩,⟨Z1992,Z7609,Z1992,Z1992⟩,(R Z2866 u54 54),Z4238⟩⟩,⟨⟨⟨Z293,Z4606,Z293,Z293⟩,⟨Z1353,Z7291,Z1353,Z1353⟩,Z2209,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u9 Z513 9),(R Z6749 u77 77),(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R (R Z1517 u77 77) u89 89),(R (R Z7400 u77 77) u89 89),(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,(R Z2347 u77 77),Z3660⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6986 u89 89) u116 116),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1808,Z7508,Z1808,Z1808⟩,(R u113 Z2612 113),Z4026⟩,⟨⟨Z1142,Z7145,Z1142,Z1142⟩,⟨Z2019,(R Z7654 u116 116),Z2019,Z2019⟩,(R u50 Z2964 50),Z4306⟩⟩,⟨⟨⟨Z340,Z4686,Z340,Z340⟩,⟨Z1383,Z7311,Z1383,Z1383⟩,Z2232,Z3397⟩,⟨⟨Z586,(R Z6779 u77 77),Z586,Z586⟩,⟨(R u96 Z1556 96),(R (R Z7423 u77 77) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2385 112),Z3758⟩,⟨⟨Z971,Z7061,Z971,Z971⟩,⟨(R u98 Z1857 98),Z7536,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u118 (R u113 Z2714 113) 118),Z4094⟩,⟨⟨Z1184,(R Z7173 u77 77),Z1184,Z1184⟩,⟨(R u48 Z2045 48),(R Z7703 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3035,Z4382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4402,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1191,Z7180,Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z7709 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3075⟩,⟨⟨Z349,Z4714,Z349,Z349⟩,⟨Z1404,Z7318,Z1404,Z1404⟩,Z2238,Z3436⟩,⟨⟨Z594,(R Z6795 u89 89),Z594,Z594⟩,⟨(R u96 Z1561 96),(R Z7430 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2390 112),Z3763⟩,⟨⟨Z986,Z7067,Z986,Z986⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z7546 u116 116),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u113 Z2725 113),Z4114⟩⟩,⟨⟨⟨Z160,Z4474,Z160,Z160⟩,⟨(R u32 Z1219 32),Z7206,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7770 u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u127 Z3145 127)⟩,⟨⟨Z404,(R Z6111 u77 77),Z404,Z404⟩,⟨(R u32 Z1431 32),Z7342,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2274 112),Z3500⟩,⟨⟨Z715,(R Z6823 u116 116),Z715,Z715⟩,⟨(R u127 (R u96 Z1607 96) 127),(R Z7461 u77 77),(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,(R u127 (R u112 Z2435 112) 127),Z3861⟩,⟨⟨Z1036,Z7088,Z1036,Z1036⟩,⟨(R u118 Z1960 118),(R Z7581 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2820,Z4190⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1312,(R Z7241 u89 89),Z1312,Z1312⟩,(R u98 Z2179 98),(R u127 Z3252 127)⟩,⟨⟨Z478,Z6642,Z478,Z478⟩,⟨Z1481,Z7376,Z1481,Z1481⟩,Z2315,Z3614⟩,⟨⟨(R Z774 u77 77),Z6903,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7490 u89 89),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R (R u112 Z2487 112) u128 128),Z3982⟩,⟨⟨Z1101,(R Z7119 u89 89),Z1101,Z1101⟩,⟨Z2002,(R Z7619 u116 116),Z2002,Z2002⟩,(R (R Z2891 u116 116) u128 128),Z4262⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4634,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1358 u89 89),(R Z7298 u77 77),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2218,Z3335⟩,⟨⟨(R u9 Z525 9),(R Z6758 u116 116),(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1522 32),(R Z7407 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2352 48),Z3680⟩,⟨⟨(R u50 Z898 50),Z7039,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1817 u97 97),(R Z7514 u89 89),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2617 113),Z4050⟩,⟨⟨Z1159,Z7154,Z1159,Z1159⟩,⟨Z2025,Z7672,Z2025,Z2025⟩,Z2988,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1196,Z7187,Z1196,Z1196⟩,⟨(R u112 Z2070 112),(R Z7715 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3082⟩,⟨⟨Z375,Z4743,Z375,Z375⟩,⟨(R Z1409 u89 89),Z7325,(R Z1409 u89 89),(R Z1409 u89 89)⟩,Z2242,Z3452⟩,⟨⟨Z614,Z6802,Z614,Z614⟩,⟨(R u32 Z1575 32),(R (R Z7436 u77 77) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2403 48),Z3824⟩,⟨⟨Z991,(R (R Z7071 u77 77) u89 89),Z991,Z991⟩,⟨Z1899,Z7551,Z1899,Z1899⟩,(R u118 Z2775 118),Z4134⟩⟩,⟨⟨⟨Z184,Z4490,Z184,Z184⟩,⟨(R u96 Z1235 96),Z7212,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2159,Z7781,Z2159,Z2159⟩,Z3181⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R (R Z6306 u77 77) u89 89),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1445 96),(R (R Z7347 u89 89) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2281 112),Z3515⟩,⟨⟨(R Z721 u77 77),(R Z6836 u89 89),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1642 32),(R Z7467 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2457 48),Z3866⟩,⟨⟨(R Z1040 u116 116),Z7093,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z7586 u89 89),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u127 Z2833 127),Z4210⟩⟩,⟨⟨⟨Z262,Z4570,Z262,Z262⟩,⟨Z1317,(R Z7246 u89 89),Z1317,Z1317⟩,Z2189,(R u127 Z3256 127)⟩,⟨⟨Z504,Z6732,Z504,Z504⟩,⟨Z1486,(R Z7384 u116 116),Z1486,Z1486⟩,Z2332,Z3618⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6934 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7497,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2515 113),Z3998⟩,⟨⟨(R u118 Z1128 118),(R Z7124 u89 89),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2010,(R Z7634 u89 89),Z2010,Z2010⟩,(R u113 Z2930 113),Z4278⟩⟩,⟨⟨⟨Z310,Z4654,Z310,Z310⟩,⟨Z1371,(R Z7303 u77 77),Z1371,Z1371⟩,Z2225,Z3384⟩,⟨⟨Z548,Z6766,Z548,Z548⟩,⟨(R u32 Z1532 32),(R Z7415 u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2362 48),Z3718⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7053 u77 77),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1828,(R Z7519 u89 89),Z1828,Z1828⟩,Z2645,Z4066⟩,⟨⟨Z1164,(R Z7160 u116 116),Z1164,Z1164⟩,⟨Z2029,(R Z7677 u116 116),Z2029,Z2029⟩,(R Z2996 u114 114),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4438,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1203 32),(R (R Z7191 u77 77) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2076 112),(R (R Z7720 u89 89) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3101 u128 128)⟩,⟨⟨Z380,Z4929,Z380,Z380⟩,⟨(R u32 Z1414 32),Z7330,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2249 48),Z3458⟩,⟨⟨Z622,(R Z6807 u89 89),Z622,Z622⟩,⟨(R u96 Z1599 96),(R (R Z7441 u77 77) u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2410 48),Z3829⟩,⟨⟨Z1001,(R (R Z7076 u77 77) u116 116),Z1001,Z1001⟩,⟨(R Z1923 u97 97),Z7561,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u118 (R Z2782 u114 114) 118),Z4150⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4506,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u96 Z1242 96),(R Z7221 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,(R Z7797 u116 116),Z2168,Z2168⟩,Z3191⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z6347 u77 77),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1452 96),(R Z7352 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2292,Z3525⟩,⟨⟨Z745,Z6878,Z745,Z745⟩,⟨(R u96 Z1648 96),(R Z7473 u77 77),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2461 48),Z3875⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7101 u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1977,Z7603,Z1977,Z1977⟩,(R Z2862 u54 54),Z4226⟩⟩,⟨⟨⟨Z287,Z4590,Z287,Z287⟩,⟨Z1333,(R Z7272 u116 116),Z1333,Z1333⟩,Z2205,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6739,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1507,Z7395,Z1507,Z1507⟩,(R Z2344 u77 77),Z3645⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6968,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z7503,Z1797,Z1797⟩,(R u50 (R u49 Z2524 49) 50),Z4014⟩,⟨⟨(R u118 Z1139 118),(R Z7139 u116 116),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2016,(R Z7639 u89 89),Z2016,Z2016⟩,Z2958,Z4294⟩⟩,⟨⟨⟨Z329,Z4674,Z329,Z329⟩,⟨Z1376,Z7307,Z1376,Z1376⟩,Z2229,Z3393⟩,⟨⟨(R Z562 u73 73),(R Z6773 u116 116),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1546 96),(R Z7420 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2376 112),Z3733⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7057 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1848 98),Z7532,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u118 (R u113 Z2708 113) 118),Z4082⟩,⟨⟨Z1178,Z7169,Z1178,Z1178⟩,⟨(R u48 Z2038 48),(R (R Z7699 u89 89) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u127 Z3030 127),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1212 32),(R Z7199 u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R Z7728 u89 89),Z2110,Z2110⟩,Z3115⟩,⟨⟨Z389,Z5955,Z389,Z389⟩,⟨(R u32 Z1424 32),(R Z7337 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2260 48),Z3464⟩,⟨⟨Z692,Z6814,Z692,Z692⟩,⟨(R u96 Z1603 96),(R Z7454 u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2431 112),Z3854⟩,⟨⟨Z1016,Z7082,Z1016,Z1016⟩,⟨(R u98 Z1955 98),Z7570,(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2787,Z4166⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4526,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1255,Z7235,Z1255,Z1255⟩,⟨Z2172,(R Z7837 u116 116),Z2172,Z2172⟩,(R u127 Z3248 127)⟩,⟨⟨Z459,(R Z6506 u89 89),Z459,Z459⟩,⟨Z1463,Z7370,Z1463,Z1463⟩,Z2304,Z3589⟩,⟨⟨Z767,Z6892,Z767,Z767⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7483 u77 77),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u112 Z2474 112),Z3879⟩,⟨⟨Z1093,Z7110,Z1093,Z1093⟩,⟨Z1993,Z7611,Z1993,Z1993⟩,(R u118 Z2869 118),Z4242⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4610,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1354 u89 89),(R Z7293 u77 77),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2211,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z518,Z6750,Z518,Z518⟩,⟨(R (R Z1518 u77 77) u89 89),(R Z7402 u77 77),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,Z2348,Z3663⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6989 u89 89),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u97 97),Z7509,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2613 113),Z4030⟩,⟨⟨Z1148,Z7148,Z1148,Z1148⟩,⟨Z2020,Z7659,Z2020,Z2020⟩,Z2965,Z4314⟩⟩,⟨⟨⟨Z341,Z4694,Z341,Z341⟩,⟨Z1394,Z7313,Z1394,Z1394⟩,Z2233,Z3399⟩,⟨⟨Z588,(R (R Z6782 u77 77) u89 89),Z588,Z588⟩,⟨(R u96 Z1557 96),(R Z7425 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2386 112),Z3759⟩,⟨⟨Z979,(R Z7062 u116 116),Z979,Z979⟩,⟨(R u98 Z1859 98),Z7539,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u113 Z2718 113),Z4098⟩,⟨⟨Z1185,Z7174,Z1185,Z1185⟩,⟨(R u48 Z2047 48),(R Z7704 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u127 Z3044 127),Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4406,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,Z7184,Z1192,Z1192⟩,⟨(R u112 Z2064 112),(R Z7711 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3077⟩,⟨⟨Z352,Z4722,Z352,Z352⟩,⟨Z1406,(R Z7321 u89 89),Z1406,Z1406⟩,Z2239,Z3437⟩,⟨⟨Z600,Z6798,Z600,Z600⟩,⟨Z1572,(R Z7431 u77 77),Z1572,Z1572⟩,Z2399,Z3764⟩,⟨⟨Z988,(R Z7068 u77 77),Z988,Z988⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7548,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R u113 Z2726 113),Z4122⟩⟩,⟨⟨⟨Z161,Z4478,Z161,Z161⟩,⟨(R u32 Z1221 32),Z7207,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7774,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u127 Z3147 127)⟩,⟨⟨Z405,(R Z6174 u77 77),Z405,Z405⟩,⟨(R u32 Z1432 32),(R Z7344 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2275 112),Z3501⟩,⟨⟨Z716,(R Z6831 u89 89),Z716,Z716⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z7462 u77 77) u116 116),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,(R u112 Z2436 112),Z3862⟩,⟨⟨(R Z1037 u116 116),(R Z7089 u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R (R Z7582 u89 89) u116 116),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R u127 Z2821 127),Z4198⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4546,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1313,(R (R Z7242 u89 89) u116 116),Z1313,Z1313⟩,(R u98 Z2180 98),(R u127 Z3253 127)⟩,⟨⟨Z497,(R Z6665 u116 116),Z497,Z497⟩,⟨Z1483,(R Z7377 u116 116),Z1483,Z1483⟩,Z2319,Z3615⟩,⟨⟨Z775,(R Z6906 u89 89),Z775,Z775⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z7492,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2511 113),Z3986⟩,⟨⟨Z1122,(R Z7120 u89 89),Z1122,Z1122⟩,⟨Z2004,(R Z7620 u116 116),Z2004,Z2004⟩,(R u113 Z2921 113),Z4266⟩⟩,⟨⟨⟨Z300,Z4638,Z300,Z300⟩,⟨Z1360,(R Z7299 u77 77),Z1360,Z1360⟩,Z2219,Z3337⟩,⟨⟨Z531,Z6761,Z531,Z531⟩,⟨(R u32 Z1523 32),(R Z7408 u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2359 48),Z3684⟩,⟨⟨Z920,(R Z7042 u89 89),Z920,Z920⟩,⟨Z1818,(R Z7515 u89 89),Z1818,Z1818⟩,(R Z2626 u116 116),Z4054⟩,⟨⟨Z1160,Z7156,Z1160,Z1160⟩,⟨Z2026,(R Z7674 u116 116),Z2026,Z2026⟩,Z2991,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1197,(R Z7188 u77 77),Z1197,Z1197⟩,⟨(R u112 Z2071 112),(R Z7716 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3088⟩,⟨⟨Z377,Z4768,Z377,Z377⟩,⟨(R Z1410 u89 89),(R Z7326 u116 116),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u48 Z2243 48),Z3454⟩,⟨⟨Z616,Z6803,Z616,Z616⟩,⟨(R u32 Z1577 32),(R (R Z7437 u77 77) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2405 48),Z3825⟩,⟨⟨Z992,(R Z7073 u77 77),Z992,Z992⟩,⟨(R Z1918 u97 97),(R Z7553 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u118 Z2776 118),Z4138⟩⟩,⟨⟨⟨Z185,Z4494,Z185,Z185⟩,⟨(R u96 Z1236 96),Z7213,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u34 34),(R Z7783 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R Z3182 u54 54)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R (R Z6307 u77 77) u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1446 96),(R Z7349 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2285 112),Z3519⟩,⟨⟨Z723,(R Z6870 u116 116),Z723,Z723⟩,⟨(R u96 Z1643 96),(R (R Z7468 u77 77) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2458 48),Z3868⟩,⟨⟨(R Z1041 u116 116),(R Z7096 u89 89),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u98 Z1968 98),Z7598,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2836,Z4214⟩⟩,⟨⟨⟨Z263,Z4574,Z263,Z263⟩,⟨Z1321,(R Z7247 u89 89),Z1321,Z1321⟩,Z2199,(R u127 Z3257 127)⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6733 u77 77),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1489,(R Z7385 u116 116),Z1489,Z1489⟩,Z2333,Z3619⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6935 u77 77) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7498,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2517 113),Z4002⟩,⟨⟨(R u118 Z1131 118),(R Z7125 u89 89),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2013,(R Z7635 u89 89),Z2013,Z2013⟩,(R u113 Z2933 113),Z4282⟩⟩,⟨⟨⟨Z320,Z4658,Z320,Z320⟩,⟨Z1373,(R Z7304 u77 77),Z1373,Z1373⟩,Z2226,Z3385⟩,⟨⟨Z557,(R Z6768 u89 89),Z557,Z557⟩,⟨(R u32 Z1533 32),(R Z7416 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2363 48),Z3719⟩,⟨⟨Z936,Z7054,Z936,Z936⟩,⟨Z1843,(R Z7520 u89 89),Z1843,Z1843⟩,Z2646,Z4070⟩,⟨⟨Z1167,(R Z7161 u116 116),Z1167,Z1167⟩,⟨Z2030,Z7684,Z2030,Z2030⟩,(R Z2997 u114 114),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4442,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1206 32),(R Z7193 u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2079,(R (R Z7721 u89 89) u116 116),Z2079,Z2079⟩,(R (R Z3103 u116 116) u128 128)⟩,⟨⟨Z382,Z4967,Z382,Z382⟩,⟨(R u32 Z1418 32),(R Z7332 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2254 48),Z3460⟩,⟨⟨Z628,Z6809,Z628,Z628⟩,⟨(R u96 Z1600 96),(R (R Z7442 u77 77) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2428 112),Z3830⟩,⟨⟨Z1005,(R Z7078 u77 77),Z1005,Z1005⟩,⟨Z1924,Z7564,Z1924,Z1924⟩,(R u118 (R Z2783 u114 114) 118),Z4154⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4514,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u96 Z1244 96),Z7223,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2169,Z7801,Z2169,Z2169⟩,(R u118 Z3193 118)⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z6405 u89 89),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1456 96),Z7363,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2295,Z3540⟩,⟨⟨Z747,Z6887,Z747,Z747⟩,⟨(R u96 Z1649 96),(R (R Z7475 u77 77) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2471 48),Z3876⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7103,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1989,Z7605,Z1989,Z1989⟩,(R Z2864 u54 54),Z4230⟩⟩,⟨⟨⟨Z288,Z4598,Z288,Z288⟩,⟨Z1347,(R Z7280 u116 116),Z1347,Z1347⟩,Z2207,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R Z511 u66 66),(R Z6742 u116 116),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1513 u77 77) u89 89),(R Z7398 u77 77),(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,(R Z2345 u77 77),Z3651⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6971 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z7505,Z1798,Z1798⟩,(R u50 (R u49 Z2526 49) 50),Z4018⟩,⟨⟨(R u118 Z1140 118),Z7141,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2017,(R Z7640 u89 89),Z2017,Z2017⟩,Z2959,Z4298⟩⟩,⟨⟨⟨Z334,Z4678,Z334,Z334⟩,⟨Z1380,Z7308,Z1380,Z1380⟩,Z2230,Z3394⟩,⟨⟨(R Z564 u73 73),Z6775,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1547 96),(R Z7421 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2377 112),Z3735⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7059,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1851,(R Z7533 u116 116),Z1851,Z1851⟩,(R u118 (R u113 Z2712 113) 118),Z4086⟩,⟨⟨Z1180,Z7170,Z1180,Z1180⟩,⟨(R u48 Z2039 48),(R Z7701 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u127 Z3031 127),Z4374⟩⟩⟩,⟨⟨⟨⟨Z141,Z4458,Z141,Z141⟩,⟨(R u32 Z1215 32),Z7202,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2115,(R Z7730 u89 89),Z2115,Z2115⟩,(R u127 Z3134 127)⟩,⟨⟨Z392,Z5977,Z392,Z392⟩,⟨(R u32 Z1425 32),Z7339,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2261 48),Z3465⟩,⟨⟨Z694,Z6815,Z694,Z694⟩,⟨(R u96 Z1604 96),(R (R Z7455 u77 77) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2432 112),Z3858⟩,⟨⟨Z1017,Z7083,Z1017,Z1017⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z7572 u116 116),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,Z2797,Z4170⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4530,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u9 Z1257 9),Z7237,(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u98 Z2176 98),(R u127 Z3249 127)⟩,⟨⟨Z471,(R Z6529 u89 89),Z471,Z471⟩,⟨Z1471,(R Z7371 u116 116),Z1471,Z1471⟩,Z2312,Z3591⟩,⟨⟨Z768,Z6897,Z768,Z768⟩,⟨(R u98 Z1749 98),(R Z7485 u77 77),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u112 Z2477 112),Z3881⟩,⟨⟨Z1095,Z7114,Z1095,Z1095⟩,⟨Z1996,Z7614,Z1996,Z1996⟩,(R u118 Z2870 118),Z4246⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4614,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1355 u89 89),(R Z7294 u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2212,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z519,Z6751,Z519,Z519⟩,⟨Z1519,(R Z7403 u77 77),Z1519,Z1519⟩,(R u48 Z2349 48),Z3668⟩,⟨⟨Z883,(R Z6991 u89 89),Z883,Z883⟩,⟨(R Z1813 u97 97),Z7510,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2614 113),Z4034⟩,⟨⟨Z1149,Z7150,Z1149,Z1149⟩,⟨Z2021,Z7660,Z2021,Z2021⟩,Z2978,Z4318⟩⟩,⟨⟨⟨Z346,Z4698,Z346,Z346⟩,⟨Z1395,(R Z7314 u116 116),Z1395,Z1395⟩,Z2235,Z3432⟩,⟨⟨Z590,(R (R Z6787 u77 77) u116 116),Z590,Z590⟩,⟨(R u96 Z1558 96),(R Z7426 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2387 112),Z3760⟩,⟨⟨Z980,Z7064,Z980,Z980⟩,⟨(R Z1869 u116 116),(R Z7540 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 Z2719 113),Z4102⟩,⟨⟨Z1187,Z7175,Z1187,Z1187⟩,⟨(R u48 Z2048 48),(R Z7705 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3049,Z4390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z4410,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1193,Z7185,Z1193,Z1193⟩,⟨(R u112 Z2065 112),(R (R Z7712 u89 89) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3078⟩,⟨⟨Z353,Z4734,Z353,Z353⟩,⟨(R Z1407 u89 89),Z7323,(R Z1407 u89 89),(R Z1407 u89 89)⟩,Z2240,Z3439⟩,⟨⟨Z601,Z6799,Z601,Z601⟩,⟨(R u32 Z1573 32),(R Z7433 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2401,Z3820⟩,⟨⟨Z989,(R Z7069 u77 77),Z989,Z989⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7549,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R u118 Z2769 118),Z4126⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4482,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1229 96),Z7208,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z7775,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3156⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z6190 u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1440 96),(R Z7345 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2279 112),Z3505⟩,⟨⟨(R Z719 u77 77),(R (R Z6833 u89 89) u116 116),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1634 32),(R Z7464 u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u127 (R u112 Z2437 112) 127),Z3863⟩,⟨⟨(R Z1038 u116 116),Z7091,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u98 Z1963 98),(R Z7584 u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u127 Z2822 127),Z4202⟩⟩,⟨⟨⟨Z247,Z4558,Z247,Z247⟩,⟨Z1315,(R Z7244 u89 89),Z1315,Z1315⟩,(R u98 Z2182 98),(R u127 Z3254 127)⟩,⟨⟨Z498,Z6718,Z498,Z498⟩,⟨Z1484,Z7381,Z1484,Z1484⟩,Z2326,Z3616⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6914,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,Z7494,Z1765,Z1765⟩,(R u113 Z2512 113),Z3990⟩,⟨⟨Z1126,(R Z7121 u89 89),Z1126,Z1126⟩,⟨Z2006,(R Z7621 u116 116),Z2006,Z2006⟩,(R u113 Z2924 113),Z4270⟩⟩,⟨⟨⟨Z308,Z4642,Z308,Z308⟩,⟨Z1362,(R Z7300 u77 77),Z1362,Z1362⟩,Z2223,Z3339⟩,⟨⟨Z544,Z6762,Z544,Z544⟩,⟨(R u32 Z1530 32),(R Z7410 u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2360 48),Z3708⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z7047 u116 116),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1826,(R (R Z7516 u89 89) u116 116),Z1826,Z1826⟩,(R u50 Z2639 50),Z4058⟩,⟨⟨Z1161,Z7157,Z1161,Z1161⟩,⟨Z2027,(R Z7675 u116 116),Z2027,Z2027⟩,(R Z2993 u114 114),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4430,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R Z7189 u77 77),Z1200,Z1200⟩,⟨(R u112 Z2073 112),(R Z7717 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3094⟩,⟨⟨Z378,Z4881,Z378,Z378⟩,⟨(R Z1412 u89 89),Z7328,(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u48 Z2247 48),Z3455⟩,⟨⟨Z617,Z6804,Z617,Z617⟩,⟨(R u32 Z1578 32),(R (R (R Z7438 u77 77) u89 89) u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2406 48),Z3826⟩,⟨⟨Z993,(R Z7074 u77 77),Z993,Z993⟩,⟨(R Z1920 u97 97),(R Z7554 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u118 Z2780 118),Z4142⟩⟩,⟨⟨⟨Z186,Z4498,Z186,Z186⟩,⟨(R u96 Z1238 96),Z7214,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2164 98),(R Z7784 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3184 u54 54)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z6315 u77 77),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1450 96),(R Z7350 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2286 112),Z3521⟩,⟨⟨Z724,(R Z6871 u116 116),Z724,Z724⟩,⟨(R u96 Z1644 96),(R Z7471 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2459 48),Z3873⟩,⟨⟨Z1044,Z7098,Z1044,Z1044⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z7599 u116 116),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,Z2840,Z4218⟩⟩,⟨⟨⟨Z267,Z4578,Z267,Z267⟩,⟨Z1327,Z7262,Z1327,Z1327⟩,Z2203,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6736,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1490,(R Z7386 u116 116),Z1490,Z1490⟩,Z2338,Z3620⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6945 u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7499,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2519 113),Z4006⟩,⟨⟨(R u118 Z1134 118),(R Z7126 u89 89),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2014,(R Z7636 u89 89),Z2014,Z2014⟩,(R u113 Z2936 113),Z4286⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4662,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1374,(R Z7305 u77 77),Z1374,Z1374⟩,Z2227,Z3388⟩,⟨⟨(R Z559 u73 73),Z6770,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z7417 u77 77) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2364 48),Z3721⟩,⟨⟨Z941,Z7055,Z941,Z941⟩,⟨(R u98 Z1845 98),(R Z7521 u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2647,Z4074⟩,⟨⟨Z1173,Z7167,Z1173,Z1173⟩,⟨(R u48 Z2032 48),(R Z7697 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2999,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4446,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1209 32),(R Z7195 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R (R Z7722 u89 89) u116 116),Z2083,Z2083⟩,(R (R Z3104 u116 116) u128 128)⟩,⟨⟨Z383,Z4971,Z383,Z383⟩,⟨(R u32 Z1419 32),Z7334,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2255 48),Z3462⟩,⟨⟨Z634,Z6811,Z634,Z634⟩,⟨(R u96 Z1601 96),(R (R Z7443 u77 77) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2429 112),Z3831⟩,⟨⟨Z1014,(R Z7079 u77 77),Z1014,Z1014⟩,⟨(R (R Z1950 u34 34) u54 54),Z7565,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R u118 (R Z2785 u114 114) 118),Z4158⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4518,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1245 96),Z7224,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2170 98),(R Z7805 u116 116),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u118 Z3201 118)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6407 u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1457 96),(R Z7364 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2302,Z3566⟩,⟨⟨Z748,Z6888,Z748,Z748⟩,⟨(R u96 Z1650 96),(R (R Z7476 u77 77) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2472 112),Z3877⟩,⟨⟨Z1090,Z7104,Z1090,Z1090⟩,⟨Z1990,(R Z7606 u116 116),Z1990,Z1990⟩,Z2865,Z4234⟩⟩,⟨⟨⟨Z289,Z4602,Z289,Z289⟩,⟨Z1350,Z7287,Z1350,Z1350⟩,Z2208,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z512,Z6745,Z512,Z512⟩,⟨(R Z1514 u89 89),(R Z7399 u77 77),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R Z2346 u77 77),Z3654⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6981,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R Z7506 u116 116),Z1799,Z1799⟩,(R u50 (R u49 Z2531 49) 50),Z4022⟩,⟨⟨(R u118 Z1141 118),Z7143,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2018,(R Z7641 u89 89),Z2018,Z2018⟩,Z2962,Z4302⟩⟩,⟨⟨⟨Z335,Z4682,Z335,Z335⟩,⟨Z1381,(R Z7309 u89 89),Z1381,Z1381⟩,Z2231,Z3395⟩,⟨⟨Z565,Z6776,Z565,Z565⟩,⟨(R u96 Z1548 96),(R Z7422 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2378 112),Z3756⟩,⟨⟨Z967,Z7060,Z967,Z967⟩,⟨Z1853,Z7535,Z1853,Z1853⟩,(R u118 (R u113 Z2713 113) 118),Z4090⟩,⟨⟨Z1181,Z7172,Z1181,Z1181⟩,⟨(R u48 Z2044 48),(R Z7702 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u127 Z3032 127),Z4378⟩⟩⟩,⟨⟨⟨⟨Z158,Z4462,Z158,Z158⟩,⟨(R u32 Z1216 32),Z7203,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),(R Z7731 u89 89),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3135 127)⟩,⟨⟨Z398,(R Z6005 u116 116),Z398,Z398⟩,⟨(R u32 Z1426 32),Z7340,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2269 112),Z3467⟩,⟨⟨Z695,Z6816,Z695,Z695⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z7458 u77 77),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,(R u127 (R u112 Z2433 112) 127),Z3859⟩,⟨⟨Z1018,(R Z7084 u89 89),Z1018,Z1018⟩,⟨(R u98 Z1957 98),(R Z7579 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R (R Z2810 u51 51) u53 53),Z4178⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4534,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u9 Z1260 9),(R Z7239 u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u98 Z2177 98),(R u127 Z3250 127)⟩,⟨⟨Z472,Z6613,Z472,Z472⟩,⟨Z1477,Z7374,Z1477,Z1477⟩,Z2313,Z3595⟩,⟨⟨(R Z772 u77 77),Z6898,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7487 u77 77),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u112 Z2478 112),Z3974⟩,⟨⟨Z1096,Z7115,Z1096,Z1096⟩,⟨Z1999,Z7616,Z1999,Z1999⟩,Z2876,Z4254⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4626,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1356 u89 89),(R Z7295 u77 77),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2214,Z3328⟩,⟨⟨Z522,Z6752,Z522,Z522⟩,⟨(R u32 Z1520 32),(R Z7404 u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2350 48),Z3670⟩,⟨⟨Z894,(R Z7003 u116 116),Z894,Z894⟩,⟨(R Z1814 u97 97),Z7511,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2615 113),Z4038⟩,⟨⟨Z1151,Z7151,Z1151,Z1151⟩,⟨Z2023,Z7666,Z2023,Z2023⟩,Z2984,Z4322⟩⟩,⟨⟨⟨Z347,Z4702,Z347,Z347⟩,⟨Z1396,Z7316,Z1396,Z1396⟩,Z2236,Z3433⟩,⟨⟨Z591,Z6793,Z591,Z591⟩,⟨(R u96 Z1559 96),(R Z7427 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2388 112),Z3761⟩,⟨⟨Z983,Z7065,Z983,Z983⟩,⟨Z1871,Z7543,Z1871,Z1871⟩,(R u113 Z2720 113),Z4106⟩,⟨⟨Z1189,Z7176,Z1189,Z1189⟩,⟨(R u48 Z2050 48),(R (R Z7706 u89 89) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3052,Z4394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24473 ok24473)
