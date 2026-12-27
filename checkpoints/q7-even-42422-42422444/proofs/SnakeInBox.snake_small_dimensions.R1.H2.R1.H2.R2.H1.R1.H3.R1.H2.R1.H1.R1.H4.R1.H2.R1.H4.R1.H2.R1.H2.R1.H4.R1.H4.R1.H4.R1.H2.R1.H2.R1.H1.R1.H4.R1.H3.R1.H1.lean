import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s17794 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 9002902897670079692812) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 115460130095146) (lf 64324987297813) (lf 64324987297813)) (lf 16711885013) (lf 3162467)) (node (node (lf 43433863667727) (lf 945837291111366676) (lf 43433863667727) (lf 43433863667727)) (lf 12819325111) (lf 942183) (lf 7822203192758487072784)) (node (node (lf 1286173) (lf 1098968476816801814) (lf 1286173) (lf 1286173)) (lf 1663051) (lf 139104933028021) (lf 9298059818845317169180)) (node (node (lf 1342130966965370923) (lf 13288128538) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 16174948553) (lf 3178761) (lf 9126985736))) (node (node (node (lf 13221798021) (lf 7305577264003856629774) (lf 13221798021) (lf 13221798021)) (node (lf 12819292327) (lf 137452107808836) (lf 12819292327) (lf 12819292327)) (lf 138003676356811) (lf 3244411)) (node (node (lf 97316510998665) (lf 7231871355800711905300) (lf 97316510998665) (lf 97316510998665)) (lf 1515697) (lf 6912794663) (lf 6420178589958019465240)) (node (node (lf 270365) (lf 1107978974740693014) (lf 270365) (lf 270365)) (lf 42336231399437) (lf 1144050661371723990) (lf 7600959370658021179432)) (node (node (lf 11611234445) (lf 7748380198661611896868) (lf 11611234445) (lf 11611234445)) (lf 64327135158341) (lf 3522847) (lf 108860778528776))) (node (node (node (lf 110510650499205) (lf 945833992576516110) (lf 110510650499205) (lf 110510650499205)) (node (lf 16711622809) (lf 137452510462026) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 963877533915988008)) (node (node (lf 46732801155093) (lf 108861583835156) (lf 46732801155093) (lf 46732801155093)) (lf 7822338331541218279556) (lf 16980418733) (lf 7600959361861928157208)) (node (node (lf 1026919682362613892) (lf 13556596758) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 52232104534087) (lf 139654822838458) (lf 9298113886230101524552)) (node (node (lf 97318524477583) (lf 115459727441956) (lf 97318524477583) (lf 97318524477583)) (lf 119311307415701) (lf 3359035) (lf 7231790286609372577804))) (node (node (node (lf 1206988891270283277) (lf 115458251046926) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 8389107741) (lf 14967038159) (lf 5829855753602429288464)) (node (node (lf 84628054252200188107210772) (lf 9224470996535902896148) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 44535120453701) (lf 131956832059566) (lf 7600770212876601507868)) (node (node (lf 22542605918217) (lf 882796790993436698) (lf 22542605918217) (lf 22542605918217)) (lf 13893165199) (lf 17114816735) (lf 7305541231908302716936)) (node (node (lf 11879702701) (lf 115459861659686) (lf 11879702701) (lf 11879702701)) (lf 999917878962176198) (lf 3162443) (lf 882782497342177292)))) (node (node (node (node (lf 1597575) (lf 115458116829196) (lf 1597575) (lf 1597575)) (node (lf 12685058213) (lf 9224471008630530801706) (lf 12685058213) (lf 12685058213)) (lf 16711884953) (lf 3309923)) (node (node (lf 6420178585566483398790) (lf 765693303332225044) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819292335) (lf 1876163) (lf 7896161305839299887120)) (node (node (lf 121506572181645) (lf 882796790993436694) (lf 121506572181645) (lf 121506572181645)) (lf 1486246156383649867) (lf 1135043461982748884) (lf 7895963155152276619294)) (node (node (lf 102266259726474) (lf 14093533210) (lf 102266259726474) (lf 102266259726474)) (lf 50033618231379) (lf 3244301) (lf 765686706262458376))) (node (node (node (lf 13355786375) (lf 78067070582798) (lf 13355786375) (lf 13355786375)) (node (lf 3825655833) (lf 7748542346939895201862) (lf 3825655833) (lf 3825655833)) (lf 1126021967399051466) (lf 3441021)) (node (node (lf 7674638256168252850312) (lf 7231889370199221420052) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1663171) (lf 16577781959) (lf 9371657641756916432920)) (node (node (lf 1319069) (lf 945863679390810134) (lf 1319069) (lf 1319069)) (lf 114912724082829) (lf 9445854497302812229816) (lf 8855364989270316662824)) (node (node (lf 103915460010125) (lf 7305676355290286866468) (lf 103915460010125) (lf 103915460010125)) (lf 64327135043605) (lf 3309861) (lf 9076743914961557405704))) (node (node (node (lf 7379382255801213173892) (lf 1125977980355690510) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685107371) (lf 134154512400466) (lf 12685107371) (lf 12685107371)) (lf 14832738461) (lf 981891933230809140)) (node (node (lf 810733705035423876) (lf 7748542319452104507412) (lf 810733705035423876) (lf 810733705035423876)) (lf 1630279) (lf 131956697825452) (lf 9298059816646293913624)) (node (node (lf 1324114368627277863) (lf 1098993765584617494) (lf 1324114368627277863) (lf 1324114368627277863)) (lf 14027448523) (lf 14020102025499227422780) (lf 270358)) (node (node (lf 96218744414351) (lf 9224480012531250675748) (lf 96218744414351) (lf 96218744414351)) (lf 9003002018649834406084) (lf 3178821) (lf 9002677717688710758412))) (node (node (node (lf 95117487743109) (lf 135249460641806) (lf 95117487743109) (lf 95117487743109)) (lf 16980091067) (lf 14966972575) (lf 7600743184681767469072)) (node (node (lf 828750302635262088) (lf 93461307146262) (lf 828750302635262088) (lf 828750302635262088)) (lf 12101460473106039078920) (lf 1657395039200477232) (lf 7822176177757792567324)) (node (node (lf 97318121824393) (lf 1107976775717404698) (lf 97318121824393) (lf 97318121824393)) (lf 5436448841) (lf 1056893) (lf 9224002615577585745928)) (node (node (lf 11879686313) (lf 9076897053841562697766) (lf 11879686313) (lf 11879686313)) (lf 1108007568553951430) (lf 3342667) (lf 1125976880844062732)))) (node (node (node (node (lf 10000343173) (lf 134149814779916) (lf 10000343173) (lf 10000343173)) (node (lf 16443154597) (lf 9076689904751377694788) (lf 16443154597) (lf 16443154597)) (lf 50033349713947) (lf 3457393)) (node (node (lf 7600842271574581174406) (lf 1125981278890573844) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 17114325167) (lf 1876165) (lf 6715317487938654404632)) (node (node (lf 990895282853224588) (lf 11140382742) (lf 990895282853224588) (lf 990895282853224588)) (lf 113813212455051) (lf 2023543) (lf 9297978755151535980574)) (node (node (lf 33538124849165) (lf 16375513114) (lf 33538124849165) (lf 33538124849165)) (lf 6107619411) (lf 3293455) (lf 1098953083653931016))) (node (node (node (lf 891803995215036551) (lf 891790796242731022) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12416639145) (lf 115462009143366) (lf 12416639145) (lf 12416639145)) (lf 6241869853) (lf 3539327)) (node (node (lf 679957) (lf 9224137730163476873236) (lf 679957) (lf 679957)) (lf 1459212463857270853) (lf 8255266859) (lf 7379481339386699038744)) (node (node (lf 29140078370853) (lf 1126007667169984534) (lf 29140078370853) (lf 29140078370853)) (lf 13758980237) (lf 114248065300118170422165562) (lf 9298122875837170237480)) (node (node (lf 6936768500368374268044) (lf 107763145932836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 134704738771155) (lf 3227943) (lf 137448081276936))) (node (node (node (lf 7379454317793767399556) (lf 7453367389375915655182) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16845889723) (lf 9224471030620763357266) (lf 16845889723) (lf 16845889723)) (lf 6376054863) (lf 981894683016511560)) (node (node (lf 954862087519248516) (lf 115458653700116) (lf 954862087519248516) (lf 954862087519248516)) (lf 1468229559387799623) (lf 16175128783) (lf 8855392002071987912728)) (node (node (lf 819750800968704134) (lf 16509747222) (lf 819750800968704134) (lf 819750800968704134)) (lf 14027448463) (lf 16980598973) (lf 1318938)) (node (node (lf 11745452175) (lf 7305793449980110340134) (lf 11745452175) (lf 11745452175)) (lf 65426781003847) (lf 3342661) (lf 882782497342144524))) (node (node (node (lf 6346382602072256233604) (lf 9224480000436622770190) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12684992669) (lf 1827033) (lf 6198808649475800924176)) (node (node (lf 2080612379) (lf 134148203429910) (lf 2080612379) (lf 2080612379)) (lf 114912455614601) (lf 7986913395) (lf 7896026204447548293148)) (node (node (lf 828759099802173604) (lf 945849385739436058) (lf 828759099802173604) (lf 828759099802173604)) (lf 7583965201) (lf 2105593) (lf 7748299118475156291592)) (node (node (lf 16174686377) (lf 107763548586026) (lf 16174686377) (lf 16174686377)) (lf 5973401625) (lf 3424597) (lf 7748398199865981878284)))) (node (node (node (node (lf 11074117765) (lf 9224470992137856385036) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 115461874925636) (lf 1499191) (lf 1499191)) (lf 138003542139091) (lf 3277175)) (node (node (lf 82209907429036952849072140) (lf 7453223277486374420500) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1564857) (lf 15369543845) (lf 7895909108658213191704)) (node (node (lf 104464343359630) (lf 891806189405683734) (lf 104464343359630) (lf 104464343359630)) (lf 981896882577490058) (lf 140204444672215) (lf 7896161313535881281566)) (node (node (lf 103915460059301) (lf 1126034055449444378) (lf 103915460059301) (lf 103915460059301)) (lf 117661972979906) (lf 3391773) (lf 9224119709167897591816))) (node (node (node (lf 40134926082057) (lf 1098956382188781582) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622745) (lf 137452242026566) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 963877532842246168)) (node (node (lf 1220629) (lf 9076680871163843870740) (lf 1220629) (lf 1220629)) (lf 117111747322053) (lf 16175112365) (lf 7822239225953552613400)) (node (node (lf 99517413531813) (lf 1098987168514752534) (lf 99517413531813) (lf 99517413531813)) (lf 14832738445) (lf 139654890217690) (lf 7896107283534492270646)) (node (node (lf 25841409253391) (lf 108862657576996) (lf 25841409253391) (lf 25841409253391)) (lf 134704470319301) (lf 3195179) (lf 639588114377064460))) (node (node (node (lf 11476787339) (lf 9076689875064563744782) (lf 11476787339) (lf 11476787339)) (lf 4094124077) (lf 14967070935) (lf 963886881576763476)) (node (node (lf 5838725143) (lf 134150351650836) (lf 5838725143) (lf 5838725143)) (lf 8486430125394151096454) (lf 17114652879) (lf 9371909843336049639448)) (node (node (lf 1035927981531652230) (lf 1126035154961088534) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14966972619) (lf 2089087) (lf 945864782056669254)) (node (node (lf 7010555477762724118670) (lf 9224254833649393369126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 135804250415303) (lf 3293511) (lf 9395421196))) (node (node (node (lf 1171471) (lf 765693303332192276) (lf 1171471) (lf 1171471)) (lf 4228341807) (lf 1810593) (lf 7600815242275805528080)) (node (node (lf 50031738724379) (lf 891802890870751254) (lf 50031738724379) (lf 50031738724379)) (lf 936859236700815496) (lf 7986896979) (lf 7600959364060951412764)) (node (node (lf 828759099802157192) (lf 945863679390810138) (lf 828759099802157192) (lf 828759099802157192)) (lf 14027448465) (lf 3350935) (lf 747672307484508168)) (node (node (lf 1491124) (lf 7748524317148222898218) (lf 1491124) (lf 1491124)) (lf 14564384969) (lf 3473761) (lf 9224254819355742208012))))) (node (node (node (node (node (lf 1138821) (lf 9224263826554996965388) (lf 1138821) (lf 1138821)) (node (lf 12416622757) (lf 9002956957358282653738) (lf 12416622757) (lf 12416622757)) (lf 14564368537) (lf 3195235)) (node (node (lf 1215997190170869775) (lf 9932292116) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12819325103) (lf 942187) (lf 7822239221555506102288)) (node (node (lf 15944730714125) (lf 1107975676205760534) (lf 15944730714125) (lf 15944730714125)) (lf 50033081294923) (lf 136905641205941) (lf 9298122869240100470812)) (node (node (lf 102266259734699) (lf 1098987168514752538) (lf 102266259734699) (lf 102266259734699)) (lf 14027399313) (lf 3211529) (lf 1098953083653898248))) (node (node (node (lf 7231862348606289805445) (lf 7748299121773691174926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16577388711) (lf 9076897070334237114436) (lf 16577388711) (lf 16577388711)) (lf 138003407855819) (lf 3375485)) (node (node (lf 114908697043081) (lf 91269397528596) (lf 114908697043081) (lf 114908697043081)) (lf 9445588753034933305504) (lf 2023655) (lf 7379409281792660979736)) (node (node (lf 270361) (lf 1125993373518610454) (lf 270361) (lf 270361)) (lf 44535388872717) (lf 1144050661371723958) (lf 7896107275837910876200)) (node (node (lf 97318390243469) (lf 91270471270436) (lf 97318390243469) (lf 97318390243469)) (lf 46734814781461) (lf 3178789) (lf 7748542312855034740744))) (node (node (node (lf 92919001391241) (lf 9529671694) (lf 92919001391241) (lf 92919001391241)) (node (lf 1531963) (lf 9076897073632771997770) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 981891932425502760)) (node (node (lf 99516339658901) (lf 9002902902068126203924) (lf 99516339658901) (lf 99516339658901)) (lf 8412634141899923931268) (lf 16980222125) (lf 7822320290746845429784)) (node (node (lf 1026919682631049348) (lf 1098989367538040854) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 43435743043599) (lf 2072701) (lf 9127075848)) (node (node (lf 11879702695) (lf 135250937036836) (lf 11879702695) (lf 11879702695)) (lf 134704738771093) (lf 3506491) (lf 7453151215494289850380))) (node (node (node (lf 1207006483456327693) (lf 9002956941965119864846) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 12685107381) (lf 17114587351) (lf 6198790635077291409424)) (node (node (lf 84628054252200188107194376) (lf 9224480003735157653524) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 48933166964805) (lf 139654084542638) (lf 7895918118056491204636)) (node (node (lf 97318121824421) (lf 891803990382395418) (lf 97318121824421) (lf 97318121824421)) (lf 14966972559) (lf 17114816703) (lf 7453115184498247565320)) (node (node (lf 11879702697) (lf 134151559610406) (lf 11879702697) (lf 11879702697)) (lf 1108007568621101266) (lf 3195211) (lf 945832893064888332)))) (node (node (node (node (lf 1597579) (lf 9002956940865608237068) (lf 1597579) (lf 1597579)) (node (lf 12685058197) (lf 7453376426261984362564) (lf 12685058197) (lf 12685058197)) (lf 9150562459341049888920) (lf 3342691)) (node (node (lf 7600770206283894702214) (lf 945837291111399444) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12819292319) (lf 1892547) (lf 9298113855443775946768)) (node (node (lf 846764701413179532) (lf 891803990382395414) (lf 846764701413179532) (lf 846764701413179532)) (lf 1486246157188956235) (lf 1135043461982748852) (lf 7822203200455068467230)) (node (node (lf 1417261) (lf 1098993765584617498) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 3293453) (lf 882780298318921736))) (node (node (node (lf 11208351879) (lf 738668406630432782) (lf 11208351879) (lf 11208351879)) (node (lf 3825639449) (lf 111063962566726) (lf 3825639449) (lf 3825639449)) (lf 1126020867820241098) (lf 3473789)) (node (node (lf 7674638256168252833928) (lf 7305676346494193844244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1728707) (lf 16577781927) (lf 6715371531134182948888)) (node (node (lf 1319065) (lf 13153894422) (lf 1319065) (lf 1319065)) (lf 13758980293) (lf 1153058410315055288) (lf 9298086847040151207976)) (node (node (lf 12684992677) (lf 93469494558756) (lf 12684992677) (lf 12684992677)) (lf 102762974726248130400632852) (lf 3326245) (lf 9224317867551502254088))) (node (node (node (lf 7379454313395251101828) (lf 91268994875406) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16845873339) (lf 135254024044626) (lf 16845873339) (lf 16845873339)) (lf 16980353181) (lf 963877534855512118)) (node (node (lf 954848893111279748) (lf 111060607123476) (lf 954848893111279748) (lf 954848893111279748)) (lf 47834058006599) (lf 138554572898476) (lf 7896134288639582126104)) (node (node (lf 1324114369164148775) (lf 1108000964973576214) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 114912858300559) (lf 14020102025498824769596) (lf 1318934)) (node (node (lf 11745452199) (lf 7231889380094826070054) (lf 11745452199) (lf 11745452199)) (lf 9003002018649834406036) (lf 3195205) (lf 9224038646573628030988))) (node (node (node (lf 112709673787525) (lf 137448483930126) (lf 112709673787525) (lf 112709673787525)) (lf 12685058221) (lf 17114587295) (lf 7822104113566684741648)) (node (node (lf 972878685320454292) (lf 107756703137814) (lf 972878685320454292) (lf 972878685320454292)) (lf 114912455614661) (lf 1974481) (lf 7895963154052764991516)) (node (node (lf 101716168335497) (lf 1125991174495322138) (lf 101716168335497) (lf 101716168335497)) (lf 5436448785) (lf 1056881) (lf 78074452492296)) (node (node (lf 11879686289) (lf 9224471006431507546150) (lf 11879686289) (lf 11879686289)) (lf 1777753) (lf 3277139) (lf 7231871351402665394188)))) (node (node (node (node (lf 11074084997) (lf 135249326424076) (lf 11074084997) (lf 11074084997)) (node (lf 16443154581) (lf 9224263857341322543172) (lf 16443154581) (lf 16443154581)) (lf 67626072694811) (lf 3506545)) (node (node (lf 7600842271574514024582) (lf 6125057704176870785044) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 17114325151) (lf 1876133) (lf 7379400274593406222360)) (node (node (lf 8117414157133615890572) (lf 1107976775717404694) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 120410282221707) (lf 65428660084791) (lf 7600896314765679738910)) (node (node (lf 97318390292645) (lf 16509747226) (lf 97318390292645) (lf 97318390292645)) (lf 7718264915) (lf 3408145) (lf 1125974681820807176))) (node (node (node (lf 1122313) (lf 909805195020648462) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 9002956972751445442630) (lf 12416639129) (lf 12416639129)) (lf 6241820749) (lf 878285499884830736)) (node (node (lf 221207) (lf 7453367392674450538516) (lf 221207) (lf 221207)) (lf 178125984563269) (lf 7181262891) (lf 7600842268271616311320)) (node (node (lf 160531650773029) (lf 909835981346619414) (lf 160531650773029) (lf 160531650773029)) (lf 14027432133) (lf 140204713140443) (lf 9298239969427482083368)) (node (node (lf 1433647) (lf 9076680879959936892964) (lf 1433647) (lf 1433647)) (lf 119311307530389) (lf 3309863) (lf 9076897037348888281096))) (node (node (node (lf 9597722763) (lf 107761669537806) (lf 9597722763) (lf 9597722763)) (node (lf 138001528610987) (lf 9224480037820018114642) (lf 138001528610987) (lf 138001528610987)) (lf 6376054815) (lf 963882483530252364)) (node (node (lf 30238650343447) (lf 9002956945263654748180) (lf 30238650343447) (lf 30238650343447)) (lf 118211393167559) (lf 17114734799) (lf 9371900836136794882072)) (node (node (lf 1035927981531660455) (lf 16778215446) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 122609439695047) (lf 16980549853) (lf 2105370)) (node (node (lf 105015105872015) (lf 107763280150566) (lf 105015105872015) (lf 105015105872015)) (lf 65426780905495) (lf 3162439) (lf 891789696731103244))) (node (node (node (lf 7526974222789667537028) (lf 81365605466132) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16980091053) (lf 1827025) (lf 7379400270195359711248)) (node (node (lf 50029859676187) (lf 137447140966422) (lf 50029859676187) (lf 50029859676187)) (lf 119310502125705) (lf 8255348851) (lf 7379535384781250838556)) (node (node (lf 792726454291169416) (lf 11408850970) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027448525) (lf 3187075) (lf 81372987424776)) (node (node (lf 16174686353) (lf 9002893906963499352106) (lf 16174686353) (lf 16174686353)) (lf 5973385289) (lf 3318163) (lf 93467883945996)))) (node (node (node (node (lf 13221601413) (lf 9224479999337111142412) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 9002956971651933814852) (lf 65424633159703) (lf 65424633159703)) (lf 138003542139083) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 90169885884436) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1564849) (lf 1892455) (lf 8855139800492854706200)) (node (node (lf 122058542678175) (lf 909820588183601174) (lf 122058542678175) (lf 122058542678175)) (lf 981897982089117834) (lf 136905775308983) (lf 7822203205952626606120)) (node (node (lf 95119232770189) (lf 1126035154961088538) (lf 95119232770189) (lf 95119232770189)) (lf 119860996235458) (lf 3473693) (lf 93467615510536))) (node (node (node (lf 1188989886728896521) (lf 1125977980355657742) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16711622837) (lf 115462277578826) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 981891931351760920)) (node (node (lf 3557007381) (lf 9224254823753788719124) (lf 3557007381) (lf 3557007381)) (lf 125908377247941) (lf 16980517069) (lf 9297978751853001097240)) (node (node (lf 810742502202318980) (lf 1107994367903711254) (lf 810742502202318980) (lf 810742502202318980)) (lf 8117504253868195217548) (lf 139654890217658) (lf 7896161326730020814902)) (node (node (lf 97318524510375) (lf 9076689887159191650340) (lf 97318524510375) (lf 97318524510375)) (lf 117112149942421) (lf 3244331) (lf 78074720927756))) (node (node (node (lf 13624270987) (lf 9224263827654508593166) (lf 13624270987) (lf 13624270987)) (lf 4094124061) (lf 14967070927) (lf 1135024766928781398)) (node (node (lf 5838921751) (lf 135249863294996) (lf 5838921751) (lf 5838921751)) (lf 8486466154191170060422) (lf 17114652847) (lf 9298239960631389061144)) (node (node (lf 1384489) (lf 945846087204503578) (lf 1384489) (lf 1384489)) (lf 122609439694991) (lf 14093889002893308837950) (lf 1126015364221583442)) (node (node (lf 1450033) (lf 108862791794726) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 3342663) (lf 1107962482066112524))) (node (node (node (lf 25840603766799) (lf 882786895388655636) (lf 25840603766799) (lf 25840603766799)) (lf 4228341791) (lf 1777873) (lf 7822176171160722800656)) (node (node (lf 3959676955) (lf 909817289648668694) (lf 3959676955) (lf 3959676955)) (lf 972888033719779464) (lf 8255332435) (lf 7822320292945868685340)) (node (node (lf 1400875) (lf 13153894426) (lf 1400875) (lf 1400875)) (lf 14027432137) (lf 3482023) (lf 765686706262425608)) (node (node (lf 1523892) (lf 108863060230186) (lf 1523892) (lf 1523892)) (lf 16711885015) (lf 3490145) (lf 7453376395475658784780))))) (node (node (node (node (node (lf 1597573) (lf 7748542315054057996300) (lf 1597573) (lf 1597573)) (node (lf 12416622741) (lf 9224317886243199926314) (lf 12416622741) (lf 12416622741)) (lf 16711885001) (lf 3228003)) (node (node (lf 1216014783430770703) (lf 1098959680723664916) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 12819325087) (lf 194621209395302) (lf 7822320286348798918672)) (node (node (lf 85837127663781805736280084) (lf 1125990074983677974) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 58829174317131) (lf 136905641074869) (lf 6715371534432717832222)) (node (node (lf 95669055742090) (lf 1126008766681628698) (lf 95669055742090) (lf 95669055742090)) (lf 16174948497) (lf 3293449) (lf 1125974681820774408))) (node (node (node (lf 9597689991) (lf 81373390077966) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974287311014) (lf 9224471022924181962820) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 999920078253867210) (lf 3391869)) (node (node (lf 7674566190327676371080) (lf 9076545763175022510100) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1614019) (lf 1892551) (lf 7600770210677578252312)) (node (node (lf 270353) (lf 891820483057057814) (lf 270353) (lf 270353)) (lf 114912724082885) (lf 1117028512710705334) (lf 8855337967672552390696)) (node (node (lf 11879686309) (lf 9076545771971115532324) (lf 11879686309) (lf 11879686309)) (lf 64327135158293) (lf 3195173) (lf 111059801817096))) (node (node (node (lf 110512261177481) (lf 1098956382188814350) (lf 110512261177481) (lf 110512261177481)) (node (lf 67623924883483) (lf 9224471026222716846154) (lf 67623924883483) (lf 67623924883483)) (lf 16980353237) (lf 981891932693938220)) (node (node (lf 117110136316053) (lf 9076689878363098628116) (lf 117110136316053) (lf 117110136316053)) (lf 8412670170696942895236) (lf 138554573095116) (lf 7896107267041817853976)) (node (node (lf 1368103) (lf 1126010965704917014) (lf 1368103) (lf 1368103)) (lf 52232104501263) (lf 14020102025499227619420) (lf 93467145748502)) (node (node (lf 11879702671) (lf 9076897052742051069988) (lf 11879702671) (lf 11879702671)) (lf 134705007206597) (lf 3506497) (lf 7748299120674179547148))) (node (node (node (lf 1207006484530069517) (lf 9076743918260092289038) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 12685107373) (lf 14967038111) (lf 6420151563962208682000)) (node (node (lf 101715094446217) (lf 90162369609750) (lf 101715094446217) (lf 101715094446217)) (lf 40136939708425) (lf 139653413453998) (lf 7379454319987958022172)) (node (node (lf 101716168335525) (lf 945847186716147738) (lf 101716168335525) (lf 101716168335525)) (lf 8191291231262545068174) (lf 9445881521099733975230) (lf 7748263089678137262088)) (node (node (lf 11879702673) (lf 135251071254566) (lf 11879702673) (lf 11879702673)) (lf 1108004270019068102) (lf 3244363) (lf 9395453964)))) (node (node (node (node (lf 106661890015364) (lf 9076743917160580661260) (lf 106661890015364) (lf 106661890015364)) (node (lf 16443220149) (lf 7748524331441874059332) (lf 16443220149) (lf 16443220149)) (lf 1794139) (lf 3285391)) (node (node (lf 7600842263877932630150) (lf 9932324884) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 17114325175) (lf 15436906690) (lf 9371900831738748370960)) (node (node (lf 990879889489035404) (lf 909818389160312854) (lf 990879889489035404) (lf 990879889489035404)) (lf 1486246157188972619) (lf 1117027413064843444) (lf 7379517371482252951582)) (node (node (lf 26941055131685) (lf 1108000964973576218) (lf 26941055131685) (lf 26941055131685)) (lf 7718215763) (lf 3211535) (lf 891787497707880456))) (node (node (node (lf 13355835527) (lf 765690004797308942) (lf 13355835527) (lf 13355835527)) (node (lf 3825541145) (lf 9076707920249398837318) (lf 3825541145) (lf 3825541145)) (lf 1126021967331868874) (lf 3506557)) (node (node (lf 188437) (lf 7748398204264028389396) (lf 188437) (lf 188437)) (lf 1613893) (lf 15503777959) (lf 7895963151853741735960)) (node (node (lf 1319057) (lf 1098986069003108374) (lf 1319057) (lf 1319057)) (lf 14832738507) (lf 1153058410180837560) (lf 9298113868637915480104)) (node (node (lf 11611185293) (lf 9002776810074652622884) (lf 11611185293) (lf 11611185293)) (lf 102762974726248130400518164) (lf 3162407) (lf 134149546344456))) (node (node (node (lf 7379454317793297612932) (lf 7231889366900686536718) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 138001394393259) (lf 137453047332946) (lf 138001394393259) (lf 138001394393259)) (lf 6376087631) (lf 954873085252239432)) (node (node (lf 954862087519273109) (lf 9002920916466635718676) (lf 954862087519273109) (lf 954862087519273109)) (lf 1468229558850879559) (lf 138553767592108) (lf 8855364980474223640600)) (node (node (lf 1324114369164197927) (lf 1126015363751493654) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 14027448519) (lf 16980599029) (lf 1056790)) (node (node (lf 105015105904783) (lf 93469628776486) (lf 105015105904783) (lf 105015105904783)) (lf 9003002018649834291348) (lf 3227973) (lf 738667307118805004))) (node (node (node (lf 112711552868493) (lf 9076897040647423164430) (lf 112711552868493) (lf 112711552868493)) (lf 12685058205) (lf 106390194915959185433296928) (lf 7895891089861657165840)) (node (node (lf 972878685320454280) (lf 115454224056342) (lf 972878685320454280) (lf 972878685320454280)) (lf 119310502125765) (lf 1974449) (lf 9297915703657241051164)) (node (node (lf 97318121808009) (lf 882798990016725018) (lf 97318121808009) (lf 97318121808009)) (lf 7583965257) (lf 2105599) (lf 666607513118081032)) (node (node (lf 16174686381) (lf 9224480013630762303526) (lf 16174686381) (lf 16174686381)) (lf 5973401685) (lf 3293523) (lf 91268860657676)))) (node (node (node (node (lf 13221568645) (lf 137448349712396) (lf 13221568645) (lf 13221568645)) (node (lf 103915996881045) (lf 9002920942854914785348) (lf 103915996881045) (lf 103915996881045)) (lf 67626072629275) (lf 3211639)) (node (node (lf 1187857) (lf 6272631656766815633428) (lf 1187857) (lf 1187857)) (lf 96718788214909369626001440) (lf 16443547845) (lf 7600761203478323494936)) (node (node (lf 86441664369572614550798358) (lf 1125991174495322134) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 981897982156300482) (lf 69826975031351) (lf 7896107270340352737310)) (node (node (lf 97318390292621) (lf 16778215450) (lf 97318390292621) (lf 97318390292621)) (lf 12470512453668972429395) (lf 3457297) (lf 90169080578056))) (node (node (node (lf 22541666230281) (lf 945833992576483342) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622839) (lf 9224317901636362715206) (lf 16711622839) (lf 16711622839)) (lf 8389369941) (lf 878288798956634136)) (node (node (lf 679959) (lf 107762072190996) (lf 679959) (lf 679959)) (lf 178126521434181) (lf 16980517093) (lf 7379517368183718068248)) (node (node (lf 160532187643941) (lf 945864778902454294) (lf 160532187643941) (lf 160532187643941)) (lf 14027432077) (lf 140204713140411) (lf 8855337970971087274030)) (node (node (lf 26941189316623) (lf 7453376408669798318116) (lf 26941189316623) (lf 26941189316623)) (lf 121510330785989) (lf 3326247) (lf 9224470989938833129480))) (node (node (node (lf 11476770955) (lf 9224254820455253835790) (lf 11476770955) (lf 11476770955)) (node (lf 16845856939) (lf 137455463252086) (lf 16845856939) (lf 16845856939)) (lf 8523604047) (lf 954876383787122766)) (node (node (lf 47830836387863) (lf 9076743921558627172372) (lf 47830836387863) (lf 47830836387863)) (lf 8486466157489772093634) (lf 17114734767) (lf 8855401009271242670104)) (node (node (lf 1035923583082487942) (lf 1108019656671526934) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 13893198023) (lf 16980549821) (lf 11140382753)) (node (node (lf 12819226791) (lf 9002893904764476096550) (lf 12819226791) (lf 12819226791)) (lf 119311441748167) (lf 3211591) (lf 909804095509020684))) (node (node (node (lf 7527046280383705464964) (lf 738671705165316116) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 16980091037) (lf 1810649) (lf 7822131135164449013776)) (node (node (lf 3959660571) (lf 765702099425329174) (lf 3959660571) (lf 3959660571)) (lf 114912455598217) (lf 7852679251) (lf 7600896313666168111132)) (node (node (lf 828755251310133384) (lf 1125993373518610458) (lf 828755251310133384) (lf 828755251310133384)) (lf 14027448521) (lf 3252619) (lf 9002677715489687502856)) (node (node (lf 12550856885) (lf 9224254835848416624682) (lf 12550856885) (lf 12550856885)) (lf 5973385241) (lf 3408225) (lf 107761535320076)))) (node (node (node (node (lf 11074183301) (lf 666610811652964366) (lf 11074183301) (lf 11074183301)) (node (lf 12416639143) (lf 9224317900536851087428) (lf 12416639143) (lf 12416639143)) (lf 122610245066955) (lf 3187075)) (node (node (lf 79724190736521) (lf 9224110708565712601108) (lf 79724190736521) (lf 79724190736521)) (lf 1548473) (lf 7986798663) (lf 9297861658262689251352)) (node (node (lf 999903581619609742) (lf 945849385739436054) (lf 999903581619609742) (lf 999903581619609742)) (lf 1679437) (lf 140204310323415) (lf 7896026211044618059816)) (node (node (lf 11611234469) (lf 7231871364596804927524) (lf 11611234469) (lf 11611234469)) (lf 119861130453186) (lf 3490077) (lf 107761266884616))) (node (node (node (lf 1188989886728962057) (lf 882783596853805070) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12416524441) (lf 9224317903835385970762) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 963877533110681628)) (node (node (lf 5704491029) (lf 7453376399873705295892) (lf 5704491029) (lf 5704491029)) (lf 117111747289221) (lf 16980517037) (lf 9371765728147973521432)) (node (node (lf 1026919682631073957) (lf 1126008766681628694) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1695823) (lf 1144052860663316666) (lf 8855337977568157040698)) (node (node (lf 97318524510351) (lf 111061680865316) (lf 97318524510351) (lf 97318524510351)) (lf 134704470319253) (lf 3309867) (lf 9076437672385918910476))) (node (node (node (lf 13624500363) (lf 7748542316153569624078) (lf 13624500363) (lf 13624500363)) (lf 8389107771) (lf 17114587355) (lf 1144031966183538774)) (node (node (lf 47832447049751) (lf 137448886583316) (lf 47832447049751) (lf 47832447049751)) (lf 8486466157489704943750) (lf 139654084739278) (lf 6715326497336932417564)) (node (node (lf 26940786663461) (lf 11006148634) (lf 26940786663461) (lf 26940786663461)) (lf 13893197967) (lf 17114816759) (lf 630578716099051528)) (node (node (lf 7583703081) (lf 111061815083046) (lf 7583703081) (lf 7583703081)) (lf 135804653068499) (lf 3424585) (lf 1125976880844029964))) (node (node (node (lf 43432789811215) (lf 891794094777614356) (lf 43432789811215) (lf 43432789811215)) (lf 4228309039) (lf 9445732885817342951584) (lf 7895963147455695224848)) (node (node (lf 6107160603) (lf 945846087204503574) (lf 6107160603) (lf 6107160603)) (lf 972891882211819656) (lf 2007157) (lf 7896107269240841109532)) (node (node (lf 1342130966160048171) (lf 1126007667169984538) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 16174948557) (lf 3514795) (lf 882780298318888968)) (node (node (lf 1523894) (lf 7748542331546732412970) (lf 1523894) (lf 1523894)) (lf 14564384921) (lf 3514795) (lf 7748524300655548481548))))) (node (node (node (node (node (lf 1138823) (lf 111060070252556) (lf 1138823) (lf 1138823)) (node (lf 16443187381) (lf 137450362978346) (lf 16443187381) (lf 16443187381)) (lf 14564270233) (lf 3260771)) (node (node (lf 96216999387275) (lf 1125981278890541076) (lf 96216999387275) (lf 96216999387275)) (lf 17114325179) (lf 1892581) (lf 7822347307946563190800)) (node (node (lf 103914386137229) (lf 765703198936973334) (lf 103914386137229) (lf 103914386137229)) (lf 1486237360290627659) (lf 139104664330421) (lf 7379454321087469649950)) (node (node (lf 102266125508746) (lf 13556596762) (lf 102266125508746) (lf 102266125508746)) (lf 1728595) (lf 3178765) (lf 738665108095582216))) (node (node (node (lf 11208302727) (lf 9224038647673139658766) (lf 11208302727) (lf 11208302727)) (node (lf 3825655861) (lf 9224480030123436720196) (lf 3825655861) (lf 3825655861)) (lf 1126021967399051474) (lf 3416479)) (node (node (lf 7674638256168252850316) (lf 9224119715764967358484) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1630403) (lf 1892519) (lf 9297870665461944008728)) (node (node (lf 1319071) (lf 909834881834975254) (lf 1319071) (lf 1319071)) (lf 14027432139) (lf 1144050110474928310) (lf 9298059825442386935848)) (node (node (lf 11879686285) (lf 7231889378995314442276) (lf 11879686285) (lf 11879686285)) (lf 64327403610181) (lf 3227941) (lf 115457848393736))) (node (node (node (lf 6198790635083801870468) (lf 1107963581577773070) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11585104751533025091610) (lf 9224480033421971603530) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14832803997) (lf 963877534318641198)) (node (node (lf 117110136348821) (lf 9224263830953043476500) (lf 117110136348821) (lf 117110136348821)) (lf 8412670172895966150788) (lf 138554573095084) (lf 8855337958876459368472)) (node (node (lf 30239724216359) (lf 14093533206) (lf 30239724216359) (lf 30239724216359)) (lf 114912858300615) (lf 14020102025499227619388) (lf 111059332055062)) (node (node (lf 105015105904807) (lf 9224471005331995918372) (lf 105015105904807) (lf 105015105904807)) (lf 134704470204565) (lf 3522881) (lf 81373255860236))) (node (node (node (lf 1207006484530167821) (lf 9224317870850037137422) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12685107357) (lf 17114587343) (lf 7379382255796850196496)) (node (node (lf 119307280490633) (lf 91262015455254) (lf 119307280490633) (lf 119307280490633)) (lf 12101460473106039095304) (lf 1657395039200477232) (lf 7600815248872875294748)) (node (node (lf 92919941079177) (lf 11140382746) (lf 92919941079177) (lf 92919941079177)) (lf 5436465225) (lf 1056895) (lf 76974940848136)) (node (node (lf 16174686383) (lf 137450094542886) (lf 16174686383) (lf 16174686383)) (lf 1108007568621101254) (lf 3293515) (lf 1098955282677186572)))) (node (node (node (node (lf 9463472261) (lf 9224317869750525509644) (lf 9463472261) (lf 9463472261)) (node (lf 12148056213) (lf 108864805060676) (lf 12148056213) (lf 12148056213)) (lf 67626072694859) (lf 3375473)) (node (node (lf 7600842271574581174410) (lf 1098959680723697684) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12819226783) (lf 2007269) (lf 5829873772398985314328)) (node (node (lf 990895282853224596) (lf 945847186716147734) (lf 990895282853224596) (lf 990895282853224596)) (lf 120410416455883) (lf 1135041811574325428) (lf 7600878300367170224158)) (node (node (lf 24741897609229) (lf 1126015363751493658) (lf 24741897609229) (lf 24741897609229)) (lf 63228026216531) (lf 3244303) (lf 9127018504))) (node (node (node (lf 13356032135) (lf 882783596853772302) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 9224281872839343685702) (lf 12416639157) (lf 12416639157)) (lf 6241869909) (lf 3383707)) (node (node (lf 221205) (lf 9002776801278559600660) (lf 221205) (lf 221205)) (lf 46734412161093) (lf 8255266891) (lf 8855193843688383250456)) (node (node (lf 1351717) (lf 1107993268392067094) (lf 1351717) (lf 1351717)) (lf 121509793849485) (lf 2056315) (lf 8855401018067335692328)) (node (node (lf 12684992653) (lf 9224137738959569895460) (lf 12684992653) (lf 12684992653)) (lf 119311307530437) (lf 3211559) (lf 135249057988616))) (node (node (node (lf 7379454317793767399558) (lf 7748398200965493506062) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819325099) (lf 9076897078030818508882) (lf 12819325099) (lf 12819325099)) (lf 6376087583) (lf 963880284506996808)) (node (node (lf 954862087250813060) (lf 9224281845351552991252) (lf 954862087250813060) (lf 954862087250813060)) (lf 1468229559387750471) (lf 17114734823) (lf 7896161310237346398232)) (node (node (lf 100617059377319) (lf 16375513110) (lf 100617059377319) (lf 100617059377319)) (lf 114912858267791) (lf 16980599005) (lf 2105366)) (node (node (lf 12819226795) (lf 9076563787469136674854) (lf 12819226795) (lf 12819226795)) (lf 1761367) (lf 3293509) (lf 765688905285681164))) (node (node (node (lf 112711552966797) (lf 9224470993237368012814) (lf 112711552966797) (lf 112711552966797)) (lf 16980091061) (lf 1827037) (lf 9297843639466133225488)) (node (node (lf 7969822190145161560200) (lf 213014) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 110514274869385) (lf 16174948529) (lf 7379481341585722294300)) (node (node (lf 101716168319113) (lf 891806189405683738) (lf 101716168319113) (lf 101716168319113)) (lf 5436416017) (lf 2105597) (lf 7231790284410349322248)) (node (node (lf 11879653521) (lf 7748515309948968140842) (lf 11879653521) (lf 11879653521)) (lf 5973401673) (lf 3391829) (lf 9076545758776975998988)))) (node (node (node (node (lf 10000375941) (lf 9076897039547911536652) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 9224281871739832057924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 121510733439179) (lf 3252619)) (node (node (lf 9346855575561) (lf 7231862348601457147924) (lf 9346855575561) (lf 9346855575561)) (lf 1564861) (lf 16443547813) (lf 7822122132363240767512)) (node (node (lf 86441664369572614550765582) (lf 882798990016725014) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 927853687049044106) (lf 113039213249465437307715638) (lf 7822347315643144585246)) (node (node (lf 11879686315) (lf 1108019656671526938) (lf 11879686315) (lf 11879686315)) (lf 120410953392339) (lf 3424537) (lf 91268592222216))) (node (node (node (lf 40134926016521) (lf 9529638926) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622761) (lf 135253218738246) (lf 12416622761) (lf 12416622761)) (lf 6241820701) (lf 900827138058944536)) (node (node (lf 679963) (lf 9002893894868871446548) (lf 679963) (lf 679963)) (lf 178126521466949) (lf 16175112397) (lf 7600878297068635340824)) (node (node (lf 160532187676709) (lf 13288128534) (lf 160532187676709) (lf 160532187676709)) (lf 13758931085) (lf 139105067032763) (lf 7822347324439237607470)) (node (node (lf 34637770743847) (lf 7748524313849688014884) (lf 34637770743847) (lf 34637770743847)) (lf 121510330785941) (lf 3162411) (lf 9224479997138087886856))) (node (node (node (lf 13624254603) (lf 108861181181966) (lf 13624254603) (lf 13624254603)) (node (lf 1126004373065261226) (lf 9224480056511715786868) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 8523603999) (lf 981897981551394894)) (node (node (lf 47832447000599) (lf 9224317874148572020756) (lf 47832447000599) (lf 47832447000599)) (lf 7896134315035445444742) (lf 16174932143) (lf 9298122867041077215256)) (node (node (lf 1035927981128999046) (lf 1126034055449444374) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 113813078204559) (lf 9445872513900345000124) (lf 11408850977)) (node (node (lf 11745419407) (lf 9076680881059448520742) (lf 11745419407) (lf 11745419407)) (lf 135804250415315) (lf 3227975) (lf 945832893064855564))) (node (node (node (lf 7527046286980775231620) (lf 747678904554274836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9298010295745849426076) (lf 1810641) (lf 7379454313390888255504)) (node (node (lf 6107144219) (lf 882795691481792534) (lf 6107144219) (lf 6107144219)) (lf 972891882211819716) (lf 8255365235) (lf 7822257242551085383708)) (node (node (lf 828759099802173576) (lf 891820483057057818) (lf 828759099802173576) (lf 828759099802173576)) (lf 16174948559) (lf 3318163) (lf 9224038644374604775432)) (node (node (lf 12483739828) (lf 7453376411968333201450) (lf 12483739828) (lf 12483739828)) (lf 14564384981) (lf 3440993) (lf 9076680866765797359628)))) (node (node (node (node (lf 13221666949) (lf 6272559595874242691086) (lf 13221666949) (lf 13221666949)) (node (lf 16577405111) (lf 135253084520516) (lf 16577405111) (lf 16577405111)) (lf 138003676356819) (lf 3219847)) (node (node (lf 114908697059465) (lf 6272640663966070390804) (lf 114908697059465) (lf 114908697059465)) (lf 1548465) (lf 7986798631) (lf 6198817661073102192664)) (node (node (lf 270367) (lf 11408850966) (lf 270367) (lf 270367)) (lf 51132458688581) (lf 140204310192311) (lf 7822257249148155150376)) (node (node (lf 12684992683) (lf 7305658340891777351716) (lf 12684992683) (lf 12684992683)) (lf 1744981) (lf 3490079) (lf 9076680864566774104072))) (node (node (node (lf 92918464454789) (lf 891790796242763790) (lf 92918464454789) (lf 92918464454789)) (node (lf 16711622825) (lf 135253487173706) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 963877533244899358)) (node (node (lf 46731190542357) (lf 7748524305053594992660) (lf 46731190542357) (lf 46731190542357)) (lf 8412670172896167502018) (lf 16174915757) (lf 7379535382582227583000)) (node (node (lf 1026915284316102788) (lf 945866977925742614) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 44535523139655) (lf 138555311210682) (lf 8855392028460266979400)) (node (node (lf 11879702699) (lf 9002920925262728740900) (lf 11879702699) (lf 11879702699)) (lf 134704738771141) (lf 3326251) (lf 666609712141336588))) (node (node (node (lf 1155085) (lf 111060204470286) (lf 1155085) (lf 1155085)) (lf 4094074909) (lf 14967070879) (lf 5756068777307456864272)) (node (node (lf 1253401) (lf 9076897043945958047764) (lf 1253401) (lf 1253401)) (lf 1646665) (lf 139654084739246) (lf 6862900449926877265948)) (node (node (lf 31338833174565) (lf 765703198936973338) (lf 31338833174565) (lf 31338833174565)) (lf 14966972615) (lf 140204578889919) (lf 7231754255613330292744)) (node (node (lf 7583703057) (lf 9076707902657212792870) (lf 7583703057) (lf 7583703057)) (lf 135804116164807) (lf 3490121) (lf 747674506507796492))) (node (node (node (lf 43433863553039) (lf 909808493555531796) (lf 43433863553039) (lf 43433863553039)) (lf 8523341871) (lf 876647) (lf 9297915697060171284496)) (node (node (lf 6107389979) (lf 11006148630) (lf 6107389979) (lf 6107389979)) (lf 972891882211803272) (lf 64329148440629) (lf 8855337961075482624028)) (node (node (lf 1342130966965354539) (lf 945864778902454298) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 14027432081) (lf 3547567) (lf 945830694041600008)) (node (node (lf 1482805) (lf 111062083518506) (lf 1482805) (lf 1482805)) (lf 14564368585) (lf 3539297) (lf 108861046964236))))))
set_option maxRecDepth 524288 in
private def p17794 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8640fe4b31856e0e2c1854b2f837205f2596c24b03f51a8624c86a0965710240674215842a050a594c0b511dd2c9e2b084dc964b129c0e1816302a92c8e28b855909c92c8605a8936963f02d405b88ee963b075c0aa4b1982b2055c0d9815b16312c6e16f833d05b12c660be8a83950604ca58bc57902662bfe0be815b0366055255ac2a500192a9605a88e68d67126416346a18042050a30fc30905be0c7416145fd82fe090c2fe46098486182230dc22f0449185e05a89108c1307fc0fd45fd83f607fc09b45f986860b42236c4e70c2211b22bec1210af917de35086b281c70fd407145498ad215222f9c2371549041609081048a8f15a42a340e1824603822a5c5690a9515162b485448bbf17f42ef459f8bfa167a2c5c5f30b1516162f985848bbb186c2ee45898c2e16222c1c61f0b051216304848488db17e423645f58bee11b22e2c5f508d90a562e282948b7f0a942df4115823e045204dc1250135045e08f81169557116c55a456f89420532283c56f0a0d15c62b88aaa85f704b417d4afd825a2bfa57dc2a515f92af61528afa81f310c407c44e98ad613a255bc2a5156d04a60948abc815704b405540a5825a0292054c12d0151043e094810e85870a9416140a7825a029a086c1290219042e094810a822304a4088431785520c5a08dc12702350b0615282c0858f0a94163439985560e622b6c4b3061507762b581dc857f0a9415f42db854e0b6a16bc2a705ad0b6615382d887370aac1cd431585520c52077c12b01dd03ae09580ea86330aa418c452d8ae214b2295c5710a5514a62b88528823b049c08e45658ada15922abc56f0aad2c4602a8b1095eb04ac57a4ab184e22ac22ffc05d1531171e14a846d0bfe171a58ac4a506c200b416e4b1380a6027403a4af3873e0ad22d1c5a302651806300848494cf016457945778aee0c342068a67073b0aac1ce4b118342061a533c3cf14cd2c3e31382ce95a72b4c1664b0d80b2024a585c3a10569163e2c7814c8b2317cc2c8460b8942182a30cc3d305a1183630686188c3b00a400645a3890a18742d14b098b920ada583c41514ed2c1625784150619181e3038484960716bc0a5460b951a0532301c60b090901463018484809f0144000804e81c7048405f822d01c50bee0f580a685f30be423d82fa956b0dcc55a4b0186f610f423e44e78ad6139a57fc383014d141e28384450aad044e09481128a9309842a44af584662bd257ec49105852bee24882c695f30fe4230837508f903e6090825b01f2041257bc2ab077a0e6a57ac3fd01d52bce0e4818895b32b6415a4af1802e01540064aef802e033a576c011001915f621c82610af916762fe859c95d7123c24645a1854e123c54d431b854e0d5c18d457f8afe1682574c24502fd2b9e25284dc8afb04142ce857d0c5a152a3a7c0b30e9d2b6e02c800c958f016c00645978c36165a2cac05b15b5026623680990bf215ee2bd85948be32b1c2f84ae3854a2b8a572c05d00192b8e248801f058d185630f861495c3015c0064adf892e050256ec2b315972b2c09a4a6980b229a2532ca650909297e2428a5f06112b6e015800c95b32b2c09946118af6184256bc01700192b5625082cf15a70ad4313ca6d0ba513a60ef837109d11896313862495a32b3c15b45738ae6168c09b42b185622b3e2e885ab026d2b3653f814a959716a42e7c5f30b9d2b26256848c958f186c3144139827205c22e4c4850b92187630e8600958b128c26e4ac3894a0b72545c03b0b5a160630e85808b6b16d454582ce9583080409b4abf8ada119c23e4abd8882044216ec2a705b92abe2368aaf07592aee094826705020a8a55cc39908491a8603f807d0d412ace152837508b62adc559847d061e0ffc1634ab7887610f41634ab5861e0d92359c6a500f61aca559c375156611f2162c2a505892ace17683648bff15fc2ff4ab1825211240378110955f17d42f7c6270bdd17ee2be85fb08d92ab61878424955710142954aa984a208840fe4aa783d209ac09c81b0954b09ac0f482a281d304ac0744aa387fe0dec15c82fe8c430a943104aa188062a7253aca7502fd2a7e248848c81db04ac20380ec953b04ac0764119824e0a1408c4a9b894a12322d8c4a30919163e04285b10c2e163a54cc2a9063518be2ae84a30a4d170631785c0952f09540c442d5854e0b522adc5670ab5166631385988c430eec1cd45d98c2e1882292c4a30a4916ee2f985d88aeb15d42dd4a9583720602549c149026a29fe53e85ac8b7f014c53f45798af216fa548c4b3061a29d40c04a8f8af216d2546c5b505a22a2e2bc85da8b1b187c2c64a89802604fa543c01514d129de53b84848bcb185c2f245ab8af216aa542c137150729f42db45ed8be617b22f5c60d0bd516be24285af0c3e180a540c32b098929fe00d800c94fb18742d145878c3a161a53dc5770615297e52f85e494f302740128053011929de30485e7061929d62de85e78be6179a2bbc5e7090a15dc3044a7380a600b40064a7185a217542f14a6f86160adc2f08a6d8c3a1722535c05314d300940064a67890a0b44532c6030bab187c2ea45bb8b7605fa530c48514c20602531c6170b7529762508a5c8c0b18142424a618b76297e30b860494bb053452dc5b914b3187c2d7436d8956148a0eec36d03ba139a169c2d305ed) (ReplayFast.packedGroup 6 0x7e4111855d03ee129c291862f0476140462f853904a211645338503091a0aa400482ab084a056423c81c305451406253855d044618bc29183fb0a0214b2533c4a7044615742918a670c5d317e11181fc83ef092c620826f03ed3176250814a98b711040874c5985fe0e041bd84ca8eab09240fd4133831e04ca1f0c45907c11d0e090812500c1044e3a181610ea901be03781128a0b08ec282852c878b07ac05543bf877e0f1423e4c5786560c6262ac1d10311314e5618b0110152b2e16d837505b9120e2418aca86f30bec1bc838509c5314618c837315311ace2a6853e835b00541604091835a124c048833709921acc2664c4f85562e725d7c2ef175d31361cf80d0989708442874c49839a06f41514c1d83f608bc0fe4c018926307256fc2810286300456f4bf586e62e0c1ce8bf507350c1623f82b3060a0b32535c00f14d5311e5f1845b06312b162ae8ac494ff058453f85c2988b00242d84a758ada12cc53a4c43831604da060ca6d14fa0ad406081349883092c29d4c3f846e08bc0ab4091803206b40a1408f811e001c0484c3d808e01341c182fa987707e45fec26303f90fa6117849302810f96026804707f20e0c23e436b87d211c41f2414f86d610cc2fa411d8462078c0a781768233047408c81fc823b0a2c5fe811d08be0e7261cc15902ae07e40fe828303c608dc10682a2986f0ffc1fb82da835712b4017842b0852116c1ed82dc835306ac0d282a28347068c0d482a28a0f09bc2834b1d8056129c58e4c3586ba0c5a619c499028130c6149846b023930be0c28003000e0554243813e985b061c0c481990326071c1514c2b85120a045df4c2988ce309e1468564960311645804c2586420aca611c1b3030930760038001030e061409f81431836098c60e4c21894a138260fcbc1030a307614181e30545044e22481129837050c11b813e82df004c0b7814098330e741cd83f707cd2fde0178bf69827004c0b38c12982f00ac25381d702b13056221847c982704fc1358140980700bc16e426d84da050a533c3fb0a5908fe11f8178839301640e4802b094e300c5334c1188460e72607c18904ca0612606c1bb03e207b40aa80070309302e0e581849813129c2724b0187f22c02603c23515d614b2602c19f049a061a601c155030a0a04600c23117f52ffe0c48bfb03092ff6145846502392fee0f48265054504b61d482b4825704b409580270026059c0234127825a049c0e4808896872d0c2d64bf9893a0b3a359c02104de12ec28386b297ef12b416c4bf587ee118423e4bf3894615742904bf188460c625f7c2850a53117c08d451b8a3614a25f6c3fb0a552fae135826503f52f962318be497d302445f3c4650516046a5f2c28d0a3e15925f1c32b062d03be204824101dd2f860f980aa97bf10240754bdd820e005c0644bdb88460e6a5a5c33716952f6602a81850506061a5c1c43d08860e6a3a7c74f17052da63a78b68883f1d3c20f4b018e9e2c0257cc74f15f12ace3a78ab28be71d3c2f94abb8e9e2aea23ec74f08f90a8e3a782a297af065c0c24bd5863a0cf418b4acb8aea04da2b9c1ff0ae51b8e56582b48dbb0cf416646918dc6034c34c459b8dba0354348457b8af6166a5e9c021027d2f461228180979f09742e34bcd8942052230cc49d0c312f2e27b8484979310541228a90978f015403a4b13801e2c4a52fc32114bd2f16017815697870adc18e8076978301740c34bbf80ba06225dec3bb07312eee01782da97730aac2464ac18026059c09f4201840204d23a9c18f15811d3e3a7875294ff29fc0a44bb785562baa5dac21903fe07e2567cacf05652ece0ad818b02652ec627a83a107292ebe01482da975b00a45764bab834201540c24a83950605fa5d4c6250b8917262e482b4974f2b340994ba5805616fa5d1c167173d2e8602b8331062d2e7e01381548b47063c2d14b9d892612325cdc2350a552e660038003014e02940f7804c821b0434088826d019d2ae623a847108060ff455c4b9784ce04425cac43b08512e4e1ff83f705a924260568908972307940554b65873e2d925c7c20f03f52e361e78b8b873e0e623e0c7c1015a1f425c4c961170f02cc4844b858236024a5c1c26b03c20a8a405c4a505b11f163e283a910152e06206856c96ff08245964b7d8c0a12142f285bb0b4d2dee253848c96f30b943c74b77816220925bac3d1059d2dce11b817696e308440fc4b6f879e145a2cfc21b0b3d2db624382d896d7225c05688f696d30e6c1cc83d5083d20f61a68b3a905f20f4059882e92ef02cc4bb4529846a14a25b3c30d16cb10341cd4b6392b6187e05988fc8b4f0d0c30f45758aea169a5b0c98916bf02cc4a34b5d815e226a30fc61f05992d6e30284850bca173c185840d07362d661cf82b696af0edc1cd4b5582fe090c0fd4b1b8b7a298c2e785e70c0a0acc184849b16352d4e41b80ad10492d461e78398967f0f3c59f441f8832107c23e4b4f87f20e625a6c49d13b52d2e00d82c29693127c4e94b4788322d161da839a93c3127c4f04b4394fa170a5a0c3b907312cfe206839c9663181424285e50b9e2cc21c5c38b056d239605a88e491f302d447c4b3d816a249259dc2eb05b1170e0b081328b3f127c0a64115848e04542cf85c2967306e40a64b378022013259ac6050372298c0be4b338486)) (q (ReplayFast.packedGroup 6 0x34be23083e299bb0a1466e4d2d880603aa5fec22317fa32320a9c4ab02a534ae1ce839b07ee11841f34d2988b20e6a693c3e7192d34960ac802702f1055e0ab81e302b1348e01781c302aa07c46104445888a14e2690c4df06be1592201c3fd08060e62682c4031a09347e1fd8cb49a3b0bdc17e801515790b4e1fc82d28a5b31842964d1b87ee111423e4d1984de155a68bc1e3008d345624384c49a270aa424482a5098e1334224837d067534461bf84ca9a1f07ac0d84d0d893204fa657c1e503092b7e1088ade995312b40954831846620c2652c22f194930e6245800918712a5e1178caf19522a5a65cc54d0d6614ec22e843b08491d5602a8cb90ea9342e10f820503f134262c285cf007a0ad406f8d07873e033a223c0c9019e111c0884d05818a03aa655c1cf1955071e02e824f038e0622619c0211865054611081509a0710f418784289a0310f4214413d8422125c09e4cff844612ac293461b83fa186c0fd4cfd86d60f8c1fc82d899bb0a2c0fe419382c6064a617c08919ba0232235c46b0235112e22581108377111c0874193832606ec6174adf95be07ea060c58102c2030401e4cfb8732000424a8b0099f30a240f382a299ef143c2848405047614aa593c4a506be2c9a67ac4c9098a09cc2228556998310ec1fb845908f92c0658082c496572cac286430b86420c2a611c38109892c061638b010735305616282c307ee30521a9c3a106a505260b085c3184605225f4c4a517d1077e2b581de8257009c0954ae989622ba20ccc01d0331312e2538cc097a312c45e841c980aa312a093c1c90056049a638c00f013a00940254407880e31c25d9cbb316252b961548ae494e70a9c5394cf38396129c0aa4045805e12b40224ac9891e2b22678c471084933be2a6853899db0d5456149bf937e12cc4d64bad854e2eb2675ca9d08ea0442674c0130281339e02c81868b2b0aa42ca4cd18a9a1332209c919096224f2208c413082228ba022c361162a075c02282d907f2326417f4c13896612bc4914c0b83420cc42644ba38a9a143a502c19d181527f65d189fd095e28125d1c4b1096628f253ac321031e29d22a1c543099918c65cd850c8aff266c27c83388ab722b427c8958842b0444066419983320852095c12b1745045e2ad81170afe18c25f6c19b02852e8e6098ba302ce2b040ab814103c20a2461f82a2931b143c284894b84762fb2456c94b09ee253219cc98d09ee263a19ac33506710d4e1d488ac865f0d4c210841b065d2fa658a836103ae305c58e804519a22fa2022cb1506c2075c60b8b1d17d2011416c435395320d4c18c4b0d97de2c3244bc491112d08d611a852c99cb0a1408d4ce384a60622670c48f129d337e033858b0b511b7636e8a7899bb11a408d4cdb9492125450c4cd9891e264266bc04715fa0132457c3a3115d33561d183a10f91332e2498cca95ff063c57f8132915f0e844574cd38942274a668c1ef1999333e04e8070999b05540ac823102f1332e24889b099930b941664cc78b9a179418340e981d2011a147c28f023533161118c16998708740ac4cc183960562074c0e901d6101c025407580e201d4224810e86730ce423e4cbf88b62e52425c84b093e21a265ec1610ed50cbe02b832f08fa0d1c18b4cbb849e07f41448188997309241358186996f2a6418b8459087a109a1a9c353065d32d611d852c996708e4418c3fd1539208641080ad1061054e11181529963072c0a94caf84aa061a656c0b3106d32ae0df82a299530a243a74b7796ee208e41180ad1069329e243834d09d6137429984ca8147028c03a4109802e0ce40848076994b0a04151432f86520cba651c487194914de29b8ca2994b0f5461b8398994709a42ab4a7b882a29ea1e6c46f08e20f32650c47708f60f3264fc55d0a71327624384dd096a14e264dc48709da070c27043b7802e0edc08480d099330d342758c20992f0e641ce843b0799303e0e58c0e835f06bc0d382a2992b015c6474c9389ae132a648c1cb02a9323e1aa8a9918a60c5a646c22303f1322e17282b4991310ec2218318861b12cc1864c8798de2182642c0b7108d320e1ea839898fb31f418c4c8180ae0d24194831695ab0b9456a4c7f84aa07ea611c18b18452fc62118bf118fb2fd454c4c07980e10041cc4c7b887611f263cc60304322a3c0a54c77906e02cc4214c7584aa2c42371c2e502c21b8a197c32f08f9210642080b3106931ce21185ee81db2a740768c7187fa0b52637c0b5106d2a860648aa101a131b605a883a989706540df818483bf04940ef414f824a053a56fc49715bd307e02e8c1e98930dcc62443e984620fa2623c32b188d2dd624e8b748afb15a42be4175892e312a0b9c175054205ca600c19d180107260e48c16824f01640934c0983963022635c4b3061131a625082ce969b127c5a6454988721522037c27100dd14162008504980712b46014bbb895a2eea28dc3fb0a352f861c28be0969712445a54bdf84822f7a633c2a909192b261538ac8989311dc23d837505860b0424a83ca885b0924624442b885a11bc2154c65887e155a2a5c4390a95318e0ce818298ab016462a4c6189462baa62fc3df07392dee1ae8a9888db13dc53b41df83be0dc42364a6785522dea2f7c05706620c62280c3b9073511e62078a7a875717bc1d541f78446) (ReplayFast.packedGroup 6 0x37e2c08a7d14da00f406f8d06851f022c147808c8da70aac2d8457f800612542bf46cf8b0e29b403382b70202313235ec16111451aa635e80dd0d510e961d28885125a0e8c4a443a5874a22041d48928874b0e941d0887a8d870dbc2e246b9859624da28ac6d30d9e145435c468d9a4a05c2341c427062918ce152879d006e00e4319467589da0a8a204c9b10f2a0b944dc436986d210cc382424188120904295466b84fe34e4342427f806e00d436141178d1a19d4335868304fe034c08b48af81662de21a9c353115e280a538ca71060d2e8e2478ba2828305045c74db1880214145cd81f88c5f0aac5f98c610b6205643174cc18002000c22d845f0125311e27d86008aab15542844c07862a330416e4bcb83f2055e0ab81fc96db107463e451b893a2f2a1a3c34716d90efe623805b077e0d2c5f141598912121c28d8c0682af055c0ac8c3f1ae12fe61058b2c8c4f0ad43138bf89b5f016c5f84dad873a0e6c6d5c3db076a11f2356c01f09320506107814103f11436356850c9b530ee400d8495160135be2b1853a8f1302cc3c44d2f85b634bc16c4739892a0ee415f8739058927ce2578d6e86bf0d7c4f94da7842607e26d2c2131b4707ec0fc8243043235026d0c1071541367e10781fb03f2124c0a04d9d88b210a20b1c22502c60a8a528c29b044205da527ca5714a213dc5274a5789f613e452b4a1b9b3a289427d8a1a9b3b13cc27a8a1c9b3702cc48e4d99816a02c44394d97816e24d26cac0b71b2702bc05988809a630874698431b80b60c6a6c8c4a907be363e1ce839915970b74565845b087630dc23e42298452035c070432f80ae0cba652c263194905061408143028208c45fd4d8d852e0a7c0ec4d7b89e235ea6b2c4a31ac9302e12a8bc183f62f040fe44d79756302c26b8ba09aef0e6c1cc841707ae11f2624c4950a1e007c0fd8c2b9aee034255ec5ef1742116c198801b1a9612446248abd07fe2adc23e4bc1845e2efc5e08c2b0e9d29ee2578a7a833300740cc8141028607a41514bc5895a2f126c5c32b12512ace00f8ab31b130cac61a4d118892032a1c2c3851a212de65bc89809b0f01745f84acd959a04d26c2c49d12a1360e2708ac315cd36066be84849aff0d0c2bb4d7d8b76173c16783cf17160ad256ec2e502c22b725eac5bb0b9e0b345ea82b298f731ec1ce410d821a032a6bdc49d090935e61fe80ca842b2bbc10a4b6f89ca0b742ac8b6e85270a4c2354d7784d2112a6bac1f104620a8a6b2c55d09bd045e22b8081022d2ea61288541051a07f2589c1e5014d2b0e1488564955f0d5454c8315000e35941968327096e2b0c4058b2707f211f23a5c28117f50c262d485e70b4a17542fc847f06111c763a58b708bf70ef41cc454b84c2152a22ac45506ce17ea384c12108722ea42a4470587e60abc55746ad8482102454e46ab88860dec23e406d86fe01b2039c00f00a62c4c13880728d3f1a7c38286ad01ba1aaa382c0d301aa1c7234fc7090d3e035c3824d7387ba0e726b8c26305060a8a23cc4fb08f135be27d840f14ed330e2538cc29a0f000409a82b503fe341a559cbe30922315c5598d4a9a8b0ebc23e4a65893a13e45328b7494b7053452d8d4499f70ee467d4d6d88c613726b5c46108c613926b4c4a112752d3e1ff8b4e93e70d3423e435386a627bc1d288a8915f22bc4f9459d83d2131a14ac2950b3a04126b3c01f07762c0257fc5d10b561734531800715fd300e2568c031596116c23e4d6580162a6a232c45f08ca0e720b4c16902d60a8a60ac46105860dcc60a4cbf873232fc1ce457f87722c0219cc57f09f60ce268dc29d046e111a580cb0107312a362508a8d17992b7e1ba838115891d2e3a58ade98731d2c61c4b018e962c02655c74b195530563a58c149a1b1d2c68d4cf98e9633e267dc74b19f531f63a58c7c952f1d2c54b4cc18e963302652c74b19490cd63a58334865f1d2c1974bf18e962fc264ac74b1929323e3a58c8e835f1d2c0d743bf8e960efa629c74b18a510b63a5842c83471d2c0d14c2d8e9630b20d4c74b035130063a58c0087cb1d2c1f24bf58e962fd25ffc74b17fd307e3a58c1e97f71d2c5fd474f8e961d3a5b4c74b16d1107e3a5841e95f31d2c57c4ab38e962aca55fc74b157d17ce3a585f288fb1d2c23e42a38e960a8a63dc74b090e0b7422d8acb0732328c63d4b6d864a2db40018316857b1d2c15e8b6d062e2a6415c8cc105a92db61758325062e0b0c0038b6c995f1d2c1958abd0006000464742bd80060af418b4b7b80b62dea036c06d078906960d281f11a19311e02d8c4697a7029c17d8cae8de312645e946918d221bc26b1c3bd0426143a668c48f19a115d60c78575026530d602d8c34965f0c842b64a85950a2cba6b0c4a715d5120e12184829abf03c40304d5d84aa31526adc25503f935660b08d579516052a6aac161026916d62b784a10b69354e2d98c5c9a83350454a4d518af22cce59c8b331529353e24884cc9a9b2e740d84d4b86562bea39cc2bd07351c5638a873901aa1c3238ac0d701a61c526a4c2ab1a8f129c5ce4d45896605f26a1cb2f1a83296c59c4d3f854e12945ce4d3d855216c269dc4a70ea134e601c866a8ea30aa45ce474b8e9602cc3a84ac785522b1a69bc1b9179934d61538a9a958f00945634d33850e095a698c20303f1))) (q (q (ReplayFast.packedGroup 6 0x84c03780dd091a05d4284811f12960e64069823b00f6098c29583eb08e211d467b8241063a09ac0c581ff09fa14bc29f81f306622a045df81b1154e343c0ed804f094e129406a80ef022e02fc20480e302061d9c01c803703c1038e08980e303c21a5434c869706de1144085869c81c700e409b8cdf0ecd02fe01a86930ce61bfc37c86fd0e021bec37786f3024608b42b5837108a210d413c8bce806b02fc2b4854b006a07ac33340bf8d9202fc3a040358c5218ac2cb861109d21b1c39f803501c503be07780f30cee1c9c39187250e4210e40ef40f381e6096c1b785690a961c24315861109d21cbc228872881e719f433c86cb0cfd035602780d501e6091c33b8b7904a503ce08b80f3017e07840d38b7907462b3c4ad40f38cd61e2c3c38b790561035602780ef01aa04942a380f304ba1bda092c69d024a1c0206ac6230c56170430880d509d2077433940d58d360354092cb791b7503be37386e50ce21ba437586ed08a20d9c09280ee848f096c2be82610a96188c31585c10c22091c27480bf0d5d091e38f871b04f2091a12dc72d0e621cac399843703bd094e33886630cf619fc05f83ac83d702fc34486870d161a1422886d881ab1cf439a80d50dfd069e0d3827f006e1b2436286c70d8210d40efc45103bd0786336865f0cd2199c365866e834f069c36a86db0d361b4436686c70ad210d42a484510c4a0a420d3c37109ce183c30985c10bbe0ba435f86b10d26035613c825b048d034e03d80dd09b22baa03dc48f0a9a14245d1823b023e14ac238847b08ea252c2628cef04a601ec187845316820cea03dcba3091e1534284823b00fe131408f894b0a5614ec6778cf71562090427e852f00f60a1414d839903ea084c29480d3110602bc47740d387d6035406b80d30e06115405a88d081a7034c28a407b891e153403f84c5023e2ac44a8854d0a7633bc5f7848f0a122e8c08f894b048201fc14281a703c207ac0fa80d7011e084c03d88da850b153429d8ba300fe09ac2478509047609441514253866207ce1cc842480f701ec3de8103108d047e2a6848f174601fc13585090476047c151855f0a7635c46b240d38e32034c39d411f80fe07846b2407b810202fc03d41178ee61af444d410b87da03ba079c4350a8903be2b48435052503765d1807f04d6123c2a685090476122c15482a7054a0aac07780f301ba0f3c08581ed034e13141b48117193e14aa08bc47508f60cea085c23b054632941438cef0a4e14ac23a8cf081e714fc29d845d084a11d42ae852a81df045c1bd8c2281bb15345d1848f0a1208ec03f82ab055209ac06e8285054607b4262846b03e503762a68ba3091e142411d807f04d636f41b280dd021613140f682a3050e2f7c247854d0a1213f4079811f0cb218f405f863881bb153411d800b04a60d9455382ab00120a9400282a9091609ac558836919de098c1438155035207d4687804b01de03cc2cd80dc86d310f4212847306750d9612881ae852717143128544823f18fc329865b0cb2193c32e811f08ae15a41b44291824a0fbc361425384d6065c15182530a760624131c2910e9d07ce677843d08be109203fc07f0a9a07cc29d8bef19dd07ce149807f891e15342638ba300fe07d429d828d09da081a03fcba3091e1534284823b19a2131c26781f301e601fa0f9c2ab0a9a07cc131853b08a600240058093011607946b84263855210f4155845d084907ce004800b19de1acc2698263050e024c04581e5054503ce15582a706d60fec1f0851919dd01fe26782a705523344247854d098e0df403f836501e5045e20282f681e7133c1558009054a0a9c002800b05523344247854d098e0df418e8ba303fe1424106821302ea07f41288c3917be081c0f881e703e601d40238d1306760be421e80dd01e6159c08b859b0d720e2432b459b8c8e192c0a3864087130a9c35c83890ca9045e327864d07121942079c2a7054a0014004804705f21a7c07987150c6d03ce15388af0c65037615382a5000a002402382f912221a7c06b80dd0c6e18d431d863301e62de206ec2a7054a0be438a80390f2d01fe267848b091e15342848ba3047611c42b085270a5501ee06e807f0e2e01ec39b407f80fa01fc38540dd8d0e045c34040818bee19a433080810cc9035e348859b01ba035c34743ad886a0eb42f88544899f123c267848c8acf23f4487893512522b743bf44cf8a9a159c267853a8acf2e8c131848f0a9a1424263823b04a219d206ac3eb080a0352229c43d08b62ab206ac0d501ba035c35286a30d1e1b2c35340d58b361b5c22980d50d521ad435b86bb0ace1b661b387088daf1c3c38687110d9711441b385690e1118b644080af11d9115609080bf0d8a1b6436b86cb0ace151422a862c9b7b084c5d14703886e10d438144cf891e153426784c69b7700e43ce4db989520f7c16a4525991a088c25581568a0b07e41cc85050a4936de2ae8d329b6b11641f38475085131a66ad8a97952e31fa5cbc2e518d1081e103820d05452bbe0078a72819b084c0fd83bd15ee03345778441172d36ce21183149a970cac2488d4b07fe0b1a69cc05b005a323a682c2391a09068e15181a302da04ea473c0af11cd349612982a29a0f00b44054c4d804a014c04e8c2e940717442d585cb14b2221662e8bb502691c1601784ad02a9) (ReplayFast.packedGroup 6 0x11642138355094a0b641fc843f0626017469c81a7099a30ec5f284e51b1a055c1f141a7820208e405380cb019e001c6768459084e10ec2208355094a0b6416f805d055a04a469c82a9031609ac068848d097213845738d8d17ca2f140ad8b6315b20e941a98b190962140a080c0cf0196029c0038ced08b2109c21f843b06aa129416c83f90626017402b82a9091e131426684ed036207cc0d340cb814e032c647802906aa0c5c06784a5154632dc16a40cb814e251c2528355062e08e41568c8f00520c9c210832f057a0f6416a82df080e2e8418e80a7025234e43d3880910c2025c05682b311a2173406585890202018a210c47108b20bfc16a42bd86aa0c5c15482bd096e2a6a15ec0cf06aa12942708ae70a122b0a11cc0a70471090620e8240847308e40678355057a0c5c18a800719da1164341843b195e24a215ecd8b0473029c11c832b143108e605380cf06aa0c5c18a800719da1164341843b195e08e2053c0cf06aa129405382d919da0fe41ef83db065e0c5420b82bd08f90cbe196832e814f029c1aa800715320c5c20e8417064e320c23e40a786aa12945c980a7000e2a6418b8c89083a0cbe193847c814f0d5425282d919da0f6c1cb80a706290af61c08d82819f0cbc15e800717e2033c31682bd019e0cbc0038bf1083702b46ca888a865f0af40038bf1019e0cba1a3c4f909e2234a15ec355094a0b6467683f9155e108c210841b057a11f2197c0b11b2a02d443940cf86aa033c2528317000e0b6418a841b084233b41fc847d1b660af656f83e2819f0d545d080ce857302d44f74279816a02dc4754239816625e2116c22d123903b60b089b0819f12941aa80cf04f203b409482b9000e0af454c841b021903b611c80ec857309e40678355025233b415c8cb31a22043213cc0cf06aa04a42528029192a0b646768c5307f20dec15c8279094a11bc5938d6b08c6043427684bb0a7a08e46b840cf965a033a15cc4a505b20ae419742bd894a0d545c982bc819f04a41aa84a5019e2e4c1a382bd800e2fc415e8c890b420f221a3c4a50252033c1aa82d908920d1c15c8c068893129409480cf06aa33b416c832f1b660c54603842115be33f2197c4a505b22e4c62980a708860f6c2318cef079104a60018001191d033e1aa80cf01a2101c19781110252112418a450986aa01ec22e8ced000e2a62281c0b3131d13a60c785ab162d0f2e059894c80e7027403943bf80b60cac6a58c57058e2adc1df83ca89cf0adc56885cd03fe298c5aa44cf842607ea263c13715a216a41cf85e717020e6a0e6c4f1149d06f60de81cd0e9e35c4673447988ca3392235c0b71b31117e124845e88cf121c26f84e108ce159222fc26b0305116e05987d688af16bc2b744558fc202cc3e8443988721f5a148c2490521114e27984f7102d10e605987e2886b00746cf4125805e0492069c0d3099510965c1833b86e60cea204c4f7095e180a14bc1fb03fa186c1178297042d10165b783ff8366167a1fdc55118810fc6013852487df1ff405a87d287d7092402c83e597ae0a8a1f0c05d18f90f0e10c8ba683cb081c1424087800e000c0268047010e079457e43ad852e0a7c125826e82eb084c0ba42dd97ca0b721d1c4870546048c0e181551aea34821c4c0b30fb108de0e5822302a6312c0fc81fd046e001c1278bfe85bb30a416e437d815a1f621b8c7d901661f921b7c62f0aba2b141eb8c9d09d6107a1b5c18f0bf90d962d485b302910d8e2508cc886b7003c1494083831e025c2e181b90b4a16a42c6858b1abe020a187ca8f0b562212184cbb518b90bb666c80b319c10ba62438bca808708f40218a9c85b708c411b81f884b70a6c12d42d3866230d2036c05d16f630d41ae8c5503a22fbc0c2806d011d05a60b48b9e8563127c2d78b3885270aa45704291830617cc0fd4287849e342c1514157890e055a142cb2d03f20874151426f83fa14fc0fd826f045e0a8a13fcc51063209e6196847c84c70d6c23e426185da0f5416d425d86b211f212dc1ef185d094e24384e51ad6147c67e4247896212cc50b4077866201da120c41708f908ee285850f08022e6a116c0b312e1055e0178c8d0446055a114c161159907ce14e852d0ae1049621d8c37024907ae2818d1e83c332e401a41df87862caa0b1c23102c50776257847883b700b456d413983d204e20d3c48f0aa905662478158834b0a645284175878e3122095c343061104960178c028247129c691411f80562fa208bc3f10451044e27a8a568217004c65440f389222a02077c0210349038e252883c81bb0dd416940d788b6340a06ac0130255034e118874a817f0d8468340a787fe1aaa052c43f0a6d022e5458bcc81032b1c154800d0092015c5cc407f87ee35e2037c06f009101ee2308d6c806f022c1b1803680df11f41fe80a7014a07bc1f24039883e0e7201bc35108f900d65d1807f006a07b4247854d0a1208ec13582a304a215346b7403581a62e8c247854d0a1208ec03f807b04c6047c29583eb08e233dc4a58241098a037413584fd0a5e084c0ba848d00de02fc14381f504aa0d942f9811b1a1e129c02780ef022e00dc01a86930ce61bfc37c86fd0e021bec091837108a2042a01bc0370072020406b8780810300e43b381030f1d00de04781e1010200dc3b540bf8a9a123c262807f1746)) (q (ReplayFast.packedGroup 6 0x14543c7425980aa07243aa8cbb0545051e0a3813481830b94060410b8a1e262412c810b0556123427f8987132a12bc28f8449092e0dc44778b110eaa072414383c28a1f0964085895d0a1e26244c384050da625cc28c851f932a13cc1764519855611240a5849700a218141b88a5914c61e3c599851594d6210a287c4ff131114264c284f31305140e4c784f3131513fe1ef839d073232fc5ca8acb1b722e4c239802905fd09665948258896b12cc4b94449894226021bbcbb318e1096612c898886df00d45018af284b309644bd430f8aba18bc1b783cf07ae0cf454683770366359212cc10b12ba13fc4c38bb905562bac2ae862f079e0f5c1b7833d01ba0ddc6b281b3061e260412c860a86ef12d41bb841f0a710c3e4c88973130212cc25082d10bae176c2248a630bca2a3c187878f166631ac0ad8843064231c41b844ff821611661ef862e889312840b082e502960c3c6be85d10b52322c27f813487a3005430185ab054a2604446899107a235fc42143d194d629a43f2875312e50f0e056888c87730ee439c8b41057e116468042eb87722d0428082eb1b390e5610c8448867300540148baf05de305416c42af87861122085c23b021509a61348b4084770a9454f410b92f6264c11d810b15490786257849d07a2146c2f682ae8217078411d83870672261c08589951302127c25786070bd6103c1e882af94ca0e5415781dc898b0a0412b829d0449042e26281e104760e1c19c8987021612bc207849f090a179c18580b1188e29b415385090f1e00a428182df1616143c57587e715e2223a287c49f081215e4547850e8a07140c16c450f895e103c24285e7061625cc3f28b3315de210a284c49f0295140e19e89f2898b239411dc9930476259a25cc39b1b6a0e6211dc23b03c212e44c4440180aa100225cc2ab130e1314281849f00a229640a6c49706e22eac0d984b90299140e257899489df062c0c14401801e100211dc1e1130e08ec4b3448383fe342211dc4ef13120864155823b098a1014241423b855610142628219047513be4ae898912e610141558443098b2bac2204443893e180c2bc85ab00a2296415581f9166607fc24b8d55088512e610d88ee888313c427b8998880b12bc259897483c325ec594899312ce11044c381e1080a0954588837106422624220844f04aa2a5c02c849f130e260442183430c3623bc5d483d3081a29c224bc32116b510164b38219080a26244b984b308e2120e24f80510c2a296424289810ade35f42bb81b3067a0b2c591440592e612cc238823b893e014452c861512e60ac424f8843080a23ba0f0c54d15d6123c11d82ab03ea0782227cc69000e09545dc8ca30c36073c5d48c99083d112e0298ad68883264c4b38b29130e2574225844f1ab607e40fe81ff048625cc259849f088211c627889908883180c53085ab037204dc6aa8843031e1102227caeb08970aac4c4444983f207f40ff84828887210c220c7e514d61e3a202c361005a101221dc16116050ba6174848c827b34c40d4813c83cb2aa40f24439802e29ca103c20703f5109e3568b8e884306f40c443eb885a093c1f5414b82c201443008a5914fa052c5da8d54828300740a042c5879e0b7c5a7862707ce0e7c694426987be0f6c1ea849507720bac162847c84232dfc15141a5879a2e520b1c211092e2dc411d81a502c609a40fd440783f207ec1408225046208cc59b4401854e18721d8c3b106950bc6014847d06be0bc440543d9894615745f9840104690f2625088c486f720b448c8343123508d629082350a4d09d613a844a86e709a41408256869735dc20e839a862b0a24271425d862a0d2412e42c1892a0ee45a08af9057d09ce00f8bbd07762be416040f3892203cc62b82730991098e1a5826284e709cc6324355882e2d121a9c3b5048211f413d839c86330c5c18c8349048102ae2218d4480d707bc1bf806b007e02aa196c08f0627337408d42f7802a2ad217ac37b05ed0b6e5e082db0492093c5fd8c1e85d712544c6843f0a010b561518cab09de1382162c2eb058a0afc000837316750af614780ab17220a6c5c2427b88b2118418a426b86660bd400a8afa84b308646ad4253899206a4144828d09c5045625981b914b62ce46a0858f04b216cc13d85e7061a113c08a4125895a0e64092839c847312ac62f83df024a0e62116c49b03e72a3c6a841e7816a247a076c79d01da274a0d3c38709f6156a0abc4fb016a24c2094c2a915d5042e05a88f2819f033c59480ca819f02dc065c355094a0aa411c82ad014e032c54c8315000e0b6467683f9019e110c57583c8819f0d5406585ff014e08b415484a5173a033c1aa84a501962a6400382d919da0fe418a837b05be0c7402b85ff0472029c15681291a720bfc196832f1ad601ec0f38d8d03b2044414c817119ae03ac06881ff16c62b3c080c18f0871033e1aa84a501962a6400382d919da0fe418a837b05be0c7402b8239014e0ab406782ff0202124c0854101856610e40ab80b3131e04044ad4157929a23f4080c4b115fd032e0538355094a032c00382d919da11641fc83e30202124c69e41018202029c065800719da116402e815719da033c1aa82a9094a0b641fc8cfd091a07cc5f281a715cd07ce0fe81f91b6e32d429141a7843e33e41294157819e032c053800719da) (ReplayFast.packedGroup 6 0x21e277830d0a8e31fc6ad822f043207fc6348055000e000c12a84a1159a056c6968087187a060a078c0f10dc203d43894549815e232a2a3c4ef0a8a03ee1a180fb0a15151604085378166250228dc17119ad13be23880af061a02cc44183ad05e300a469a8ca318f60f6c17843b9816621fa07fc3b909dd03f66558ce3054503ee0dc80ff0b1a021407d80fd152103fe25985b90bc603fc54a430d816e2d7a078c0fb01e21bd215fc491057d03fe07f830c8a2706e428d44ef8966108213ac21903fe2b3207bc40d01fe03f407b85410a7e30c413a86de832f09540cb81bf03050206277808112b90ed621183b489df0204065c0b311fd02060658daf0101032e0658c73010302042778988819713bc04080cb0a2626221dac39d07360ed419583f704b9144e211839d07360fdc4bd83b506560972065c08109de14dc065898910861f940c7842307360e7c1ce83cf03721284289833d1b660c7456882b703fe172c0fc8a5904322ce2065c0cb130114de04084ef0a6e361c4b94537981625c2294c1f30c0514960c78161168634da277c0b509de23ba28dc44303fe368a277c38709dd14561728bd489df020405b861e884316cc2de8b32810302dc04080b318e6251a128c25103f902060408d890102016c21082a91b5e02dc6c984b714321e9c250816108e70b945ea83098b5216cc1848d54858b06cc0464081810202dc05780b3128e108c310888281030204041c0b3125502066058081084202dc041876b058a2182041c421010202dc20382c51402020c404440781661e02162cc1117b60f3c1cf8ad48103302c21080b70a1602045af8423073a35cc05983cf07ae1f6441b818f0372144c19784ee8103108405b8b5f0846051463e839d073602bc0598003000e0fdc164895111060b141f3840708e60202289c4a10c160b4410c85d30ae607e2285c0b3123d14066a18395166913be19e8db2884302dc21040819a0a0202149c0170525136624f8a36877f016c55983be896f00945764445884636cc12e84d90889108621084a508e302cc49b444382c22a4a21dc32f04b910860678a310846319c6088bdb07ee02bc4608b5704ba01ee19784b700f50f4625289848773179c1864287894a25fa0d6c4a712c9053608a8b29131104ae44784f3112104560d7814d0956259c254812b12f6261c08a8995095e257424d83b9035a14a20a6c1af0a0206bc2528115132a264c27b8487025625ec6b38987095e257424d82eb07a214a2095c987022a2654257895d035e126c24584a3094e264c4b384f708122a3c095814d12e504ae4ca899309ee259c2578443043210ec1588420806b0ef401a4115930e06bc08a812b12f6121c143412b8a0212944c0895d04aa31a46ad8c7f18aa015410c81ff10861f941a1832102560f3c1cc839d073e103466382b68843210c3c78a6b092e1f9208ac1af094606bc243811512f60a1e6b3822d911a02b4477411592ba06bc4c38115093625cc23884b3092e1f94280849b0c06122c0a5822d050d04564ae84ef035e261c297849b090e264c4b984b30842153401a8d63073e36c4446850b03fe139c3f281150a03129c4b3411589161b8c08a828689cf12cc0c7832109cd0456259849b068608b405685db022a144c16844ef930212e625281ae88e311c44c944218c0229f42a68035073e36c4584850b063a07fc6218cd087d701641f5842103f5119e6b18af70bf6154c6ce412b8686182c09581b309de04da202cc0d08cd0f1e220899709e6266a1e1c5bb0bce169a1d1c491054a2a6a0d7c23b035d0b2e0718dab16d106be59482cb074606ba166cad30a020b321d1c3c7044614945fe81fd004e0e8c11b825687470a6414d828302f2054a165c1af03ee0f1a0d7c989132625ec4c381af074612e41cf8995095e0b2c15588ef130226541e9862709ee146c5bc84970b761f942fc851487470f1c0d782ab005e2f2c1e18291891a088410e802f0396324414883a287870f1c0178bcb130e06bc4ae84050442087409283d507b600bc155897311de265427b85370fca2a6c1d183c30a7b005c1058107076e0bc455041af835e264a1d6c41916ad06be1e381af18d2095463f8aa9000e072c0aa81f58be6060a0d7c97b130e06bc25a82ab15d611c40fa82cb893a26020fac49706e207d41e7839d073210341cf8a770b920b2c4c041f580a2175415589810bf207d45358c7683eb2de42428d7d130106be1e38987096a0aac575848d12ba00bc1748973035e0dc42388536835f0874554812507b600bc65181af066a0eb40e18285054607d42a8853f194e107a1d6c12507b60cd410e8aa9035e1c1464c8b69083e34341d68d75099514de190818f163605fc30484c68a5b0aac6b043b985ee0ee2295c48f0da5149e0038c688a03175c1cf85e516cd0f1e085896682eb0f1c0ba8429866e2b8a17bccfb0afe0bda1dcc495077214042938b40846b09a41ef8c5f07320ebc11a8b9487b30f7c1ec43dd89e6211211ac45d046906b64c3899513222604279805107a217541dd862107320f3c1ee82cf08520b7c5c181ac8a5326544c8878f09e6052a1ecc3d90731149e1ee83d705fa11dc2144521967e17e228fc4fb09ea2662085c23b0215146647984f311e1042e594810a8a1f13d424285cf0bda2c2c53b82cb1761042e085897a850f)))) (q (q (q (ReplayFast.packedGroup 6 0xb2e01682ca870b13dc1c2402f9a7e00ba204c0b3130d00be067802e880302bc46e43c5816625b2017c02f0a6e04521c2c4f114890d7e05988fa862b07f430d8be506290d36262834183f230ec10b829904ad00d601a83c4834b0e740d283988563127c4c9410b821621c4279886c84eb151c4744211815a02a2017cd3f005d0726108892e824b288c2798a26815313c4288402f805e02a403e8301024a02644154125815200bc03e8459024a0514252844f00fa0a9c0e4890311ea12cc0f9860309e22bac48041c986020262054c1c9015108d625984af13e9072618084a90469070e2578a06821713c42b240a998ee168405441098166240a054c4a5047612940178145060209d4054810b120502a60178275024a02a408484f10392180c0e181f311e9072625984af135d070e10d84f1056226aa084c301138e26b44df81f3081102a618082a7022a04e447b8905038629ec057831d064221d43e6801703422bc402a81c90eaa2f1c01481090aae0e14054427584ea25442528341005d09d60178275069a0d7c257895286bf13c424f860303e6247c24f84f11256052c24b87d908021e021a6c4a506830514180810b8166042a178c4f311c5084605688b881a7034c0e1c4f10a25049624f89c28247127c4a840e3815a22ea069c95909e62552017c4d91592136401784ad17960874110812507aa0a9c091848d01c608442b880d3053e092c5f5855104de1064178844481a700bc2568bcb043a088409283d50546085c64d84ed038607ec1a6835f02aa0d045c180d28ae312b4153848d005e2f2c10e8221024a0f545fc83ad05460d7c64d4211964a0842091c4d9095a048a222cc590889159627b886e8a7b0a8c0e181688a2713dc4ab451189ee2382281c0af114113fe48880b312cd136625282a7060201a426c42dd85ba244a237c3bd0bf60f5423744d9973a045223bc9690166244a237c48f1b4e084c3184235846a13fa233c46713d213dc4f5446789e613c44f64123854e2e74091444597762fdc1ea835e81c72ee40718c7b074e2da221fc12d11ce21da0f0c4f903c10d4e1d7835284a7124c12943df888a2f6a1e2c48f08cd03ce19580f284df2ea4137425b83c6096a11ec23d1a350d062378340877f12441df43b78a3e140a1d3c3af1b550a165548284834f069c45643958942136214ac32b1a9d073628881cc85230aac0064239891e358a03ec12f00f906062528b6e8243048414a412382460c040c08301055612b4017823917960a4428581ae852312b4148436f8166241a1a7c0b312290b7605688a4840302b4458412382460c040c0c911027302cc08a412d815a228a091c301022a032c1808115024a0f5415581ab02460cf41af8bc9160a06cc2f085e90e0a29f42bc815b15d2063c1b88135153607fc17683b7040204e2091c301022a0d3c2568125005e2f2c0d58245082a088410e823905ba0f6c1ea82ab05b2048c16f82a303020bbc0418a75153613941b882ed036614f45e885bd0166173c0968882869f12b45db41ab8166254a0c0c4ad005e2f2c10e822102460a8c16c8301022a33340d9823b05be04941ea84b306020bfc23b81ab07360e7c650820b03f6090c0c085bd0b9e0ad40414341887e34341cd431f831e0dc2187c4f1138d0b3605688da83b724ac05688b480d302cc4884041894a0a9c0ed8361017e01640e8802d09c202340c28381008201a41e242cb869e2cea0c6c7c714d61dca03ec07d01020266059814c80fb15c4165807d010205346ae82ab00f2250448f84b307be1f64535878102c2026449585bf19f6253c2898951061e311204cc16109661d343a484a106120b941ca85850b9e0b34159836f056a063401d8341067e0c7c4a783a701310f7e6ae891f07b202bc495847111050abe0c784a1055e159a165c5650ae201f449b8573096600b405f8b151a6a2d3c1ef82cb12a224ac1ec837105da2bbc28987808ae7357448f457186c6251a2b5c80714d61e922b4c7f314d61e6a2b3c6050c02298c53e836a86c702041b14565810225022afc49f147d0e4e3b880ad0efd0e460288a770baa0e44168438d871a0e4c537455b927e02b44644555816202d443f4553945202d44994547815e21e21cac1610729151618480fb8b76173c07d8b96861305841844347868e23520a3c21903fa07e412181ff028e29821cacba7072a052a289c49f0a250f662738b6507b113be1528a8687b312cc18585e10bd229f42bc836a86c702dc0a6430d893e02d44a8427585da34d203ec08100fa05320b9c0b5128104665188a190f4e129419c40fb879e2e2c6454087815e02cc40e407d995a021c1ec807d080e0584250827501f501f6040830d010e09cc1ec840702c212840598145023205cc13a847102c20b2417c89ff037234dc2d985bb124e0b941b1870700fa022a238c4911acd0f660598087061a0204203894108e205142528d35091e0f64227891f12a2127c277451389e2052a13acc7f04ea356a277c4b30a250c1e259818084e702bc09cc0b3110503de4618c61118903c605788bc810f151c1868c6900aa021c1d68bf9022231fc6ad822f000e000c12a811909de128416481450a8a0d0c05980f701e232ac0c181390fb230f41838d0512560e6c5558272860f0c845388307079e17841cc8a6d16b1152e05780b310f5) (ReplayFast.packedGroup 6 0x90416883b316a10b3e26e84b112a507d610e81c709ce0fec26381f507a602cc4c941f589ba129c29680b303ea264c24e84410c060b3c013835306e2107c1d342cf805a127422084850b760b44167833d16f22e844be841f06e107d62588994838f071c11b891f038e08dc1b684c6838f0874273802d03ea142c0e384450a22248c490837f06f6246c20a849d08d91446253802d039614446da8399197e2e5422e8c088a2300b41ce8d6b1831071e28581f5038e247a285c4c703ea071c059897283eb087426e8445016607d448f44e789ce0874274c02d126d0db611181fd17fa32345338db719fe07ac1b644e7843a00b426fc0b31301071e25382db038e32c226ec285005a108c60c8d2b0ac2327226cc02d1249135e016893a89a302cc4b744c9929a069c58344c781661112202cb1f128d087658f8b60838f072c02e8c0f038e129c10e82a3080a299a262c4f3129112b65328c8489532aa45fc8bcb043a14f2237c935016625fa230c0b512a5116e05887ca83eb31a400381f484f309e450c41f59552072c12a8cf303ea31fa22cc50b12e5113e59e8a0c8873127450f43ff893a204a1fecc81059b0b3463e433186560cc21fdc4a704750d1e1a18b04814b135c24780a4862b0c843674285894e2ee20f2ca2b093a28fa08fc11f024e0ff450083fd14620c540fb8a4b062a129c0fb8c1704322c740f2822103ae0f2c2ac89c10056330c0ad849d128e0f4c142853d17f22cb40ff81350b4a18541a38516850b0c5425381d7128e27040158ccd09da138419e8619050a174a1a3c0ad068d0a1653e8b1d02b604cc015813503fe0a1412d805306e10f2e26f83fb1ae907960f2848f0a9a13b42ce4315824e05141fe806b035a366c0a283fd00d606b422c802b07fe075c60b8b1d02b6330c110844f079610e418a845a88b305141fe806b0c3e06b2227c053002e313412d82a304163682222c4a7035d10e603589fc883f12c42b3441b816a24f21ffc14500d60ff46c981ad835a06ba1fec06b094e0f9605b81ae87b7106c4a343bb816202d444343b1816a2512023c09d001e011a1d3c4e90fd10e0e1d380b507050e9e43e80b112690e0e05688be8703292c27b8a4c86c31eac27b87a8839b073452784f314a5023640684f7101d01ae2ca84a700b60d740eb8c3500560234035815486b7124c0d484c8837706ec1cd4353804e0d6a162c2e505890d360f980ff0bb614821a0c2e51b01078620781e086271284294409380060004660831301250cd602b8ab315790cc61dd8ae2862f001c5f842c1865615fc1aa82c085e70d040fe40a5814a2c4210ac4030766081410a42f199560f92163c32f063103ce26880f2802b0cac248801504d60d4c16342dd91f226da052cba106622eac2f781a1014a324a16cc057190231f41d88240859b09041d9834a85830b045f142cb891e34f2162cbd509090a5e04a82c484c7016c131832f062d032e065895c850f02b44a3426986422cc2037c02d05920a1c0d74029802a0bbc014802d175e0b642308d2f08f601ba0bfc18f02fd01be1fe847500dd098603e89c080e70cd4039404583722f42020c9e1149500be0598948805b00bc0168d91005e01040224123815e0982022c045024612640108b01094a00bc01682cb074e363a091c2f3094a048a130c76d029621d20c0c07d16b9048e0918045005e00b4130826905960a5c6d6841f0699048e2388045805e01040c08045086a048a022c181008a048e1668950821302b4053c2f111bd01160538181147e00bc21c81810b420d84022810902460452022c181008a111416e404586c206040178439008a0e02084c07d02120532091c383096602cc09189550fb625642798496870702cc4904381934a273c3f783d9019e277a1b0c181143d0c561228574848f10d421f420199420e6a0e2c41f1751060669f802f008208040a282a7030212940e28aeb048d0bfe27b8a2485af1df4056876e838b08040c0807d05ae2d7408a4181840205140c0802f06c202fc2528b15169e0bfc1c1838107b6071418a8479011e2b0c26e430f8b46052c3af41c5805e02fc5a782ff07020d8421c8bf915ce30842b181c50c3606c429a8c58851f13dc18740e381c624c2100c0cf0401091e1a6829684030264222891083030a3c12380a7040226ac0c084f1027216844804181814e060418dc4b3137906060c088fe8403029c0178aef00fa08041ff831b09ee13c4227818f1482139c190839f098e0e6c0ff840d03f6090c53a444f8fba206423780ad0f950ffe03e83d5896212cc520431b814e127c0c08371092e25020c0c181005d080603e831b09ee13c44918a0908de080218dc07d014e00bc01982a703860c6a1bfcc1312350c6e24f8569092e27fa123c28f0636091c4f84181805a0602123c247005e288427b837e848f033c123437f805a24ac0c0c36103010c6e14782d700fa04e447b428f805e0c6c02d828e86370bcc18d89dc86af02bc08a431b85e60c6c1ab837f07b2268a1bfc2f313990d5e4e5899d09662d242b384f10b42275218dc02f15de0dc2179c11f005d006600c8bec851f00bc0168357051d060624f821b0c0e180c3068a8f07fe06020e1c1c313fd0b5e017805b06ae108c54c416d82da2a22147c31b062e1074147837f04820f5416b82f317420af2222c045005d)) (q (ReplayFast.packedGroup 6 0x426116811502120982129c49b0475048e12983848213042400c822d033207dc11680b3024509863c08019015a1dca11ec23d04c1042608480d30296127c6b44109803204240a580ad079111863ae841f0f090c661de8213091e033425b850c810714ac04142bb845a032a041c08305760c6402d82ab096e076a18cc0830632114e02d8c35064e0b3218cc083057608b4040831908a50aee02d82ba87f31f2427987ca86730ce4056832886330c6416b83f90295114e1168b6a8107128c11d822d010606ba1f4c22d13610e962508936825304a42118cef0a3a3042167c41d059d0d6e5f084e284ef1df41d282b68497014c667416f854613b41ad416d892605bc0b681a9049608242a882768407080c1f481f8851b0a346ad444588d60f6a220c0b1085103ae23d80ea885313d427d88e0884f127c2508a10877713ec1dd43c9893e0f22207c2c507250fe62508a0e87530ea4056894887c716c4406416f840605ba1eac8d709e6234a1e8c0ad00510f0e2d88954878302c441343bf89420f0c210416d892605b21d1c8c7015a24f21c2c45310310c3627e830c86c702b4498425389e613c440d425184a60942116c363086a08b21b1c43504e505b615181a902d90d6628480b3127a13cc49c427584ea02b4059888886a70cdc053412b866e021c09542fd85fa285a1a3c3370a1202cc43e4319863202b449684f312610ce63bb84f30ee90cde05680af0a310ca63c284f30f050c6645d84f3116d06ee62d81ba834b0c640168db503490c661cd83cd06990c36278812485fb13cc50a42ef805a349a158c46309c509863da84f70f6508f627884f30f6d0856056893683cf2dcc37841dd80062fc2051c0570652028a0d1c93d095e24ca0cdc8f3095e261a073c0e7021b11d4086413b926212c448b411d805a1b4c49d401d803a083c08e81fb03f20924223823303b904760cd80550eaa04ec5ec818503f208c40d1811c83bb111c6758aa082eb215c53587a0829315ac42f4119805a24ca089c32106e100662388019084e0d8c130401988e20062020c80309e6200200fcd6b07cd006600f8019008104060598028808b00c4572401f8082007c02e8ab2805313144a6401f803e00a4017c409127d00a60b9801f82ea044c08080450052010400f84f3005e262a00fc2a5003e29a425784a10c0a179443083471311044e0658045020200a402082ad054a046408984f319b616c208cc4af0942180c30285e509421e9c4c48149068e01644304101949a011601480410196118402282a5003e29a425089f3068631ba022c04509f612bc08c8318805305d401483a3146100a60808041054a12442d88b21054a007c53484a5175a015401441498b562a3c0a4410187a6011408080b709721e32080c0cb020212bc08cc0b70562052a080c0b707a206ba022c4a307c9010621380411402079c020c0cb008205d42488301054a16c410a8045096202fe2308a4c808b007c1df8335163e0402020c04502ea032c24882a5028a16c408980bf13fa01043018579149a20240c78ae9131104060808384817f05d424882a50b62044c02280cb02320f5424882a50b620c340ba8491054a16c4089801f00a218142ea85e5017e02d40ee82df16ea25420eecafb063a254c11e8940817f05d424882a50b62044c30185791642124415285b1094a2c5405f83f907c635ac0d981af02fa2f440c7881482330f5424882a50b62124400f81450232212c02885d505de215c0ee831d15f60b7c5ba886883bb217c0ee886a85df051442584a5067232f42d18b030f7a086c3dc4119861a2cd405a818f0fb1011621483c116960b7c19b81750922007c15285b119ea13ac207804507aa044c08c886106a628ea08cc4ad14ca0d4c51f404586b2007c1528b4b08520f040ba8337092233d4275840f0b62044c156814505de01043018579008a00cc08c404585fa01bc526804510c1103e5398a6b05f90bbe0ba8429066e124467a84eb07822d2c20782ef1641103e1b682fc87e3125469e43d3816e147a1c2c385074f29242798a4c870b2cd4430437b90c613cc433436d894a0f921acc4b113fa12cc1d8423d881e15b2111c4a1146106660a2849f044626ea00cc499003e083c6198019047a066412781fa86a712845be42158abe033c1ca4211853a08520b1c16702c502a61c28210814f02a405341ad822a06b21a6c02d183107360168d2a8227044c0e64047804a011a192c11f1341071e09781c6823f047c0ea4319816a1e0207fc40f01fd0b461a18a7685770aac251848d05760d2c23d832506310aee1d782bb06310b3e1ac85fe840f153429d8563040d09666858258821b0ecc086428f895e35fa11bc4b306860d32111c4a1093a26920fbc28f139213cc4e241d5838e23fc0e380b312b9054e1118c3b03fa08dc0fb84ab04ae0a6414d81d50d1a054a0f5c1f7046e087411181fd191a12ac5fe85051a66148c0f586d2847f216427b885a838f071c63b41f589ee107a0e3c1f5044607f40e3817b07e207dc5fe84a71b6e095c291829b03aa08fc0a9424189622902108ca4309e6291a084c211021107d60e3821d09ce07d4120852d059e3614168894f09e22542168cd7f12810b3e2598940848323bc6c284dd0a5a034c1678605090a18040578a630b7629f4441836b06e232045d085ef067a) (ReplayFast.packedGroup 6 0x1ce03e840900e500a60028555000a006c15d8029010a1284300807d147a232420f880501821e8c294885d028e03b2042c4a10a520d04155807d0107052420f8a408053001415d855b005214ac03e8a3f09ee2902014c07d005202b4039c94309e62512014c8cf09e62332002c01b057612840bd80bb017200a46d28da7099e086412180830366001407a8073016e02d441484a1016a369c10c814b00fa1f64076808d0f5e07843d84073894200a40028da7043202e46d280f5029601cc082886080e7036440480ed0f4d00160148da70432133c1218083036612846d2807d02f6001427d808500e631b4046881480e713e427d8a54800b00a42508da5000a00d44204005891e369c10c84cf0486020c0d98281042601f40bd8035000a005c029810b03be02341b08025013a29e4044825708d201ca046c48f0426005c0ef84cf1b4e0a0405340059b4e08642678243042601f40028115002220240c7817f062a16da002c07d02c2042c2ba800518c2023208ac76506c2063c0bf8c610b6e001418a410b82c20b946848d5281bf058417284831aa900a601480df020a12842948c86820b12841168237027220da06fc02901b2037a07ac4a10c0229f43028a63090a179c2c5818f0b46297c190806500ce0c2c0bf85c3026e057419f809b01ea10c412f857b0209037e250805114b202e403e814b028e31742b7815f02ba06dc06f80ed0f4e0e4408587ac81bf037c13483911022042e1d0850f06062c2206fc60114fa181453184850bce162c404818f0642107c033830b02fe04dc3ad80f50862097c09040d9894208b415583d90682036453581390f0103661168389022900a6014807d07a50216190838c805301f425080df02160dec0dc834303e610842ed85910bf2021406c8028821701f42508237021621ac27982ed0da5037e03e83a707b20dc4155844b14d601f411681990f62058417280df0ba616b45cb8c5d01b6254a0ccc2ab09e613dc1768139078502ee00d82bb094206640e4860303e6051c05d88d1016a2094250814b00fa0914076876c817712843008a7d0c0607cc242858b033202c405680bb10c21f5c2508147029603b41c941478942180453e81468393006c15d819900fa072446884fb11b9072600d82bb01620a1c0ccc54507b2128411b82ab033206344124199833202b42508237106d06660e482ab033229ac05687808393058417280c11406174c15a8b8d172d06661ec837c8177063c1908067017604da0c0c42907a9055e05883d081ff29ac3e340a79a16313412b8a9d17b9021e057818c81072974183401b8082006c227897709b1006e0418041105e0c4c041801b008220bc043822d019601f40ab8a18810f076c11680cb094201f46d281090a02063c1b8805707f9010600d80830032010404383830626128400c82a9045a032c6d181ff066a12440fa84f709f60602043c019010e027e10a88c0810f08b406584a11b460d5400c807d02f608b41608d1905e608646a1818b0529010642b8041014e021c250822d0196107c19a87ba810f006411680cb00fa066411680cb00fa13ec27b837b07e22192020c4a1003208b4065807d02f60104160801505e632f463c4041845a032c03e82c109221b4c085401b8106006c0208a0b10a2128411680cb00fa249c05688b31b4a0bf42944041845a032c4298a0f00fa12841a182370082287405888bb1b4a286c1c84041894208dc07f8a188037020c00d809f010e010412985288083006411680cb00fa12046d181ff008236a41a3404183721204221807d150a063c3b082f70081021e00c88208037020c043801a814f006411680cb00fa066200dc01b0626029a07fc4a1068603fa053c01916ed006e00c822d019601f405381f5003606640e480b1147a12441df41c98032235c21481c9119d07d6250822d019601f40cc8da303fe2a140c7845b101d06661e08866814f08b4065807d09f613cc0cc801b014e07d40568cdb077e24fa0fac01911920f540e4c495077d066627984f709f61284152822d0196029c6d181ff19b60606542818f07c5029e00c84fb1045021e0538313003208b40438114814f029c250822d019601f40c082371481060611680cb00fa21aa053c491054a13dc25085b110d208dc51f40838106029c13c40ed8942014458185d514b2056c2b78c7103660b7c36e40a78106029c00c846a814f00641ed409f80320e0a041c0a7010603b404f805b01c6076a092c05b04c6105c13f40e385560c6204fc2ab01c629ac01a809f0575038e01a82bb00fa109c3e081c903ea038a04fc07d084e22d404f836309ee060204fc0ad125d00de012847d013e00da076c2bb058201f417540a781060aac11680a7010203b42138109057604945358198824b0b4c11680810212109c09282ba81db3624053c083014e0aac0768a6b07d201f40848427033301f43fa841f144103b61f4842700fa0424116814501da052c581879f04361df20c0c14b05ad0496116814501da0c3a084c125061a0bfa053c083055608b400c8115021229ac0c0822d022a00640cc8019014e094c05787c7083e2372122c7bf083e221a053c0af014d06661168115033207dc11680af0c0a17643018579113a22641228a7b15d2105418e818b0a62225c2a14109845a020c08a8109003201f4057822d1135))) (q (q (ReplayFast.packedGroup 6 0x3154293808718ea065c13781710a362ae40518bf9018a0a8c655828d030614ec1bc84c1098612f40258d351a3a0dd427140a398d209540cb826f00162ae41038c7503fa07ec117821715ea067c22f85511882136c26a823b0996325c1b44067802a021c0a680b30ef1005600a806708b201ee25881ab1329005603d80150146029e03581d4814701ec69d8014813703a461e80eb05f501ee00a807b0136019401384b3094e12a413a409b89661e243bd407b802a01ec3d24093892634c40d48ac080f701942538027095215244c34015939a005425989dc802b259c05b89cd096201ec10e801506622e1a00ac0930f3200544ec4093876a140a03dc051139a01ec258834e80f70ab4154831717b607746398daf17e2304421183f70136121c03d8db304ba0d2406e854f0a7214fc26984cb05f609946a681e90125026e5dc83df0622033c1568bb907be0bd421181dd062e0c9c19785610a8214e425d84e305062c4c0ec81e30127012c3cb408d819e02cc4854087824e0752040c0e5088d01de4438019126100061168899112a12cc000407380fa032a037c249049e0bc2033c22d00fa020418d89aa80cb070c25982410385015e11689b900fa28e2012c1d118aa01b41ae8b7b004a2c32028c90f0166259201bc187031207ec0e7874e805f2f04124805d1976128c68582cd06920b5200dc77d00321db2002c0050036033c116836c803700140678005045a01bc0168b5e800b001422480b307490016000802f0036001401b82a900c900de03e87ff083e28e200dc001003628aa00bc281002d006e0008b210035005e00b805101a1006e00d8001000a00bc03b803700ae088c24d8bb680af01cc51840378036000401780570ffa00dc2c585cf0bce019a03bc087093601dc11683e50445021e03b8087146602dc4c1408780ee021c24285cf146202dc58583a105be2c2418e86030b5614a40a587a106ee20fa043c07707de00dc2c585cf0bce154c033c18f0e8630945978321056e31ac033838b07e610bc1b3844d017a1d642e285f50b32177407c82e702c22a0a03bc22d027224da039c2ab00cb052c294817480af0f641b84051820e095a017c001005308b44dc400580020014014807d005e106c51a402f89f611ba014c22d05b9001600082bb00fa0014014802f0902014416c823f1b4a027a028c07d000a00d402b82ab000a00d427e8051015a03da028c051000900be02980e300fa00bc02bc4f7074500be01780ad00a3123c08e402f89fa0aac07b4029800a021404f400580fa0d62000c01b000a0aec014802f000212842948c7680030b4c02d82a9096e08b404084a10296014402d8b6d055212dc250835d186a114c18e8b09073e0e641f3847b08060af4000810c80a3014405a846080a31d9420f87aa805f00a402b805100360aec0148005005e1284154814b00e6017c53582a900ca1e9a039c4a1029612142c5822d010230d418e8b0900e6063c20f8067017a2372039c2a910120196058818c805f0b4c250802f09090146014805100af12842948b5280a3006c15d8029000a0b4c02884a100ae009402d860514c612142c5835d186a0c745848073031e019414b817c80e733543e2405780a2016c25084850b9e0ab461a82c5063a09dc05a840e80a30b4c250805114b208b40bd808105e608642b781b300b62db402b8ac716f60d740494057845a02041ae8057065a309c1ad405786ba128c1968be109c100a615d822d000a020400d817b0052015c6d384cf0502095c14e8da7099e0a04154814518c2089202bc057045a02041db80b70201015e116808102f6015c6d384cf06e608e202bc07300ee08b404084a100ae10840434057845a020402b80d301660f1a02bc5cf00e601dc00b829300ae08b404084a1028a00c40438da303fe2a140c580a306960e7c0638bc280ef015c1168081055212dc071808d061201da046c0fb00ed01ce039808d010b369c04280cd0bf60044418408d845a020404384a11b4607fc18f8a84810f021c059883909e620ea03bc32901661e44279879280e708b4040805b01c601cc01b8453024501ce02d80e3055212dc116808101f6114c11e402980360aec002802900e608b404083bb045a02041c082cb045a02040c0822d0102055a039c4a100e615141698b531b4607fc1068a850376062c13980570f1e003c03b408787ba2122039c22d010201cc041c401132901ce27988d9015e2642014c01b05760014014822d01020aa46308073015e237427b88da80e7265427b8992806f16f42d4836a805f151402d84fd0552128461a8bd5063a0b8c17085cf056e0e1c2c58079005e063c157806500ce057404d80bd086e0eac2c9402f810e1f92014c029045a0204250817b05e60864017818f1a8604aa017c33707f100a6014822d010211041ae8b7b158e08b4040817b005e16cc17982190ade06cc049402f986a0c745bd843d00b605ec2e782b7073e00bc5b6839905e62f9c01b83d706a500be1d48180805308b4040833902c2016c25085150b5204cc1b8400580360aec0028029094200bc3008a7d090a01cc00b80df094214a40a387a501da217a039c073016a1284017807d0faa107c4a24073805e128403e85290296020c1558809083e28f2017c07d005e13ec1d8402f80e600d40174085899e084c11c83bd1855) (ReplayFast.packedGroup 6 0x6bc1558009054e002c00781f903f6086410f82330462011c02680cb00e60b7c2158257034206140d9805100ca10442da838f00a9019632486430262191202ac0070942115a028c007054e01cc15582a9016602fc41a81a7126a24fc20a84a105a1011e02882330462011a028c281001e2aec1518265049500f6154848b035e0aac01e80688097002400582890516022201ec4890916035408f403b96e208840b1813c803334c40b3802700322b04107809a8067108c0518c9e8033059c674400d921602cc4b14007801a001c259891f000e003405984b4801b00cc00c8087001a2442019c019000e0c0400680b3016a06b2018c03b048d00766b3843e800f0034025801d014e185c025801d014e033c006808d003a012c053800d00a2001c025803108fe2f6c608839f079e00cc1728b0f191500ce0258031076a0074053800d13a500c6025801d014e00c401980b3007900ce025801d014e00c400680548063012c605804b019e001c019801d010e01b401880a500ba0054572806507c20b3c16380cd082e08440114065803a021c0068051001a185a00ec0650033007400c800d087d019603380650926012c00681410ea2129c45384b1113d019e0258493086a019c10e40658172111403280b90096124c033c3b5084607745ed8c1117521c741018ca1079a0fdc68681a9065e1332032c493009600340568a6700ab245425889068097261c05789870772003421a804b00aa07540a98bf9023e0aac015844b075a04440038033005a11c417c8aa9094e0a1460b8b1d03ae330c0ac83cb02f2158464d825b069a0d4455f800315720ecc03f840a80ab0194006801d010e012e204890c803b001c019801c807b00344b584b112bd00ee0438019833a124c0258003028603140438c0103263294625400d801a00ec00c8079007a102443f403d801a00ec15682bb00fa12bc01e8076807700ec01ec0b300f208b40a6403b807612bc15d807d12a500ee03c82bb00fa00ec03d81a3005a05cc49f403b807601e401e8409124d00f603c80070576058403e82e500f62514258837f00aa01643ea8833012e01ba01dc081007a00ec03c8007057601f40338a1700fa15140454067807a00ec15d807d000e11fc03383650b76173c059897d000e0b941824067807a00ec03c82bb00fa001c11a8545010500f601d8081057601f401e8066811702d451e4083816a27f2040c4af007601ee03c8408807701e415d807d00f600ec0d1802d007a12bc49f80b7033500f601682bb00fa02fa01dc2bb00fa001c01d8545017d00ee00382e500f20aec0b0800d08fe12bc258891b0e8e0d942dd85850b9e33245cb803b007a322c159845107ea053c2cb80e1022e08ac114407b80f20aec03e800d124e12bc03b4079800e0aec23f807900ba0d9403d8515010224ac00680810032220a040c00d0166020400c888c810301e415d800708fe01741b2807b0a2a25ea03dc0cf126e033c26f4079857601f403d8079019e0034041881f1156016c1ae808117c622a2041c0cf13f6006448f8079000e0aec041884d016a15144274083803227c4040c0070576058423f805b08e501e606782bb00fa00340a28007006601e401880810826020c3ab88790526001c15d807d001a21e400c813b05ca1d140b0847f0f9e025c6ac808b007609f40da85830b0216942e585d30b86355464582b319922e5c0c8822707da10cc19183450b8d020e0a280070066033c03c8031057601f400684b10a4a221c14987dc810305140038033019e01e401882bb00fa02f425881b9016a020c05d82930032063c060880f0a8a020205ec275028a001c01980cf00f200c41498019019e0aec03e80d101a602d405e40d381a60ae400380970576058423f82e51aae00ec06d85810ba62e5a069c0b50fe1034606784d100320f1400385450575003615d800d01721112006c00d018f08b41ab400d80fa02e4063805d019a017401682ab045a0514003803300da0294018802300190336155849117c60b04079848c818f01f405c8083017212c413a40c58396318a060c0070962215450985250ff102360468962817b27e42588a348177001c23f8a7e80e708b4039406f807616141844037845a14dc0a6401580de00da003c015045a053400384af002a14da003c015045a053400381aa8103200c016880e809728140434015802a08b4040804b0176101405980bb016a262205dc0a5009f017416782c708f62f4c16d8b4f0806013a058c32b075e0afa040c4070f1d019e05989848097012c01280148097005404081d1016202ec03380bd00961f0a05ec007002a12bc02587ca8177001c00a80bb095e2eac3b440bb802a2eac3b140b181621e9400384af0f6102c600a805f0102001c02588dd095e232a025c01107d60a74025408186ae0872033cc55049e0744626404b840a0202003c00718160052003c007009600540ce84931836000c6344007800e012c00a8067017602c40ce849318c6000c09f81bf02ed02ee009819d0926318c0a182091955019e12a8014800f012c00a8193000e02ec0338c2c817734c40254007802a012c00380bb02ca33ca05dc0150096064c0338c6303960052033c24d1a49012e03980150096019a058cc0505e20a6c07e40a384020e6c1ce83cd1a19012e12a8c6903fa07ec117800b0006)) (q (ReplayFast.packedGroup 6 0x6200ecba503a9006e005801c801f006c007800b08aa003c00ec00d000a001c5c4401b801e002c00e801a801f003400283fb001d006e001800d000a00844eb849d003500860e381d5199605040ed401d801601ac006800500b631f401a8b4f016201c400dc00d000a000400a89e7001e258420f80af005e10d445040179a8e0752005c00b002e00b40038044802f000c24e849b001a00b41558b9d008a0ffc4e180a707b20072005c01b002e006c005800d000a000c4f189e50fda011c5d085bb067a1864488401b801a0014000801b13ce107c12380ca80370084005c00d000a000c000801b13ba290400587a50046017c20f80131379008e006800513ba001c403401b801a0014001800100aa006c4f387ed00160a3c02787968037015400bc00706e1004e24980930026059c01381d302a1003600a84588007000c002802d002a27ea004c001002a133c1098da7077a005a001c00d0006001e1558d4703aa014c00d4003801a07ac0008015005a001c180800903f607e423c822104ae0a7c133802303aa00a42538b1d03ae006c03a80030022032400f8043197e023a014c3fb000e0c040f580310065008e0fd8001002a07e4110825704ca07ac249814100761a840194009801a001c18081eb0012083410583fb006500260068007060200c40f58001002a01bc0158aa70012075468781b10052070414d81ed0046345404780d7039900260168008805700b40038301001200aa019c001034900ae253802b03aa00040378bcb187e00a41108037042e35d4151802308e2132c0f78425011d00a601581d502aa30fc01b4007800e261c010cd49014d001e01680070042071c0144021805a000451787fb198a28b427b801d004200a64da8493028203c2010c02d002a107c4fb401d805a0792003c007005a00a2004c4930282027a003c12f014d000600484911ace001c1c383b5029a0ab400a802d0066007400089a9008201b2000c0af000100760048491006601f400e40018002224a003c009168e12446b38021160200fc1d7800702da09ac0e24007801200841018b7f09222c041d7800700720ccc27582c302de0dd41284007801200cc010820316fe12445808397175206a40b782a30de20ccc055800717ea078c158403387f6002611680330012005400289aa801300cc00489a2806701440248009006601f401e805700b100f6025802d084630445ed83f7073e0f9c231827b19de0c7401e89e280b301f44b3403380a2012403e800900b2108c6088129006635cc1eb83ad087501660a6805793ba00541ec836e80a3002403e8b8880930124065404b805a011201ec03d09e211da024c00900fa01240a68c730fbd012603e80690013075466281d51b5e05340158aa900ae158429684a7163a075c028801b069a056c0b58009095205a41b88003081a34b41778b2d169e07fc02480950a9601641af8113009617842c380630206226a02cc015026a16a42f3804b04ea162c0c7806102060ee202bc4a703aa075c155802b05d22aa41e5815480a32aa42538b1d03ae305c1e58bb9189e15842ae8051014e07541a6801b163a075c20c853300a601d464d81e903e20cec265405180a200b402289e313ca00b44ed89d309e2002c3cb4051805a0114297801500fa014400289ac80a326c4016805713861e54278800a808b0e54033403f821e09c413640378382074c1514035883a0492018c031006a00142968911000a04b2018c035002a09d2017c99d000a269a012c02d1b6a0732011c4650235006600c843e803700ac2538c17163a075c148822104b630bc01f8074803300540028274802b006400a8301018d006600d8019129e006400a8301006a220a00dc015006208b4180814d0576008c00c802f0556009401b805100ca31dc02c80af003613bc25b887a806f13cc0128015006208b4180814d00320aec03e80af00ed00960188019057601f401284f312a500960188023057600541168301029a0064017805100ca02bc63b878100b200540178055055612dc07f402389d2006600a83010089005601b82cf00ba029400a82c7169e01cc0588031045a00940a2802d0032008a027c00918ed00be0178301006208b40168099074900be03c8031094200b4027802f013d013e02780310942127c26b4079809e00c42508118809f02cc01884a1005a2602022c22d0131008e0118044806300c404384fe801b00b40064019804a013a009c01300310006164800080eb00ac66640118022039a039c475042101c666980cf13a101be2838c65073501b6192802d133d00ae01581d480cf2d344f240078042124407784bf03ce050a002c00700090106003804080cb001c6bf4055800e125a028c0070295013600385a28097001c1854047800e35ea01ec0071611003e198843e8017001c1a0400994d608b400382ab0012002c154848b035e00f40028047001e013404e804b185e01440de842d03f50136154848b035e013405982ab054e365a026c2a9091606bc02680b3000e128403982ab055202dc41a893f0686132412c8d94809b02cc003800505560132007c007008e00f400282a9091606bc155800f00a302cc026c0b71239003e0fe8c3b03f20024005800f049e0a8c050819500ea01c40c280c31a2d011e023820505561112023c29d05420a6401e82a90916) (q (ReplayFast.packedGroup 3 0x400680050006119c155800707f6005c6a3810900d60dc405483d903ed000e00680030002002c00d801d00420054009800f144e1fdc4d98439083d003e00a80210036004c0ea800f000200b40128011094e305c0eb8023003e13941ce845d184d0096001849d003a006c010801500260754005800d163a056c1b8804d16d5005600d800b001a00740028003000200544f389d70fd6127420f802f09260504450800d000a2422010c00f0016003400e800500020054155802100462e2400b84a71a8e2c740eb817903e21382011c001004a32fa010c299053a095c60e401d87f6008200dc0010036024400e802188e2) (ReplayFast.packedGroup 0 0x87400080030a5a0062001c00100120212000c00103d6003400284fe8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17794 : (runProg 6 (evenMask 217) (s17794,get4 s17794 0) p17794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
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
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h75 h77 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s17794 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,(R (R Z7667 u52 52) u116 116),Z1327,Z1327⟩,(R u112 Z2280 112),Z3765⟩,⟨⟨Z320,(R Z7181 u75 75),Z320,Z320⟩,(R u96 Z1599 96),(R u49 Z2496 49),Z4819⟩,⟨⟨Z671,(R Z7317 u75 75),Z671,Z671⟩,Z1871,Z2985,Z5155⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z7455 u52 52) u77 77) u116 116),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u112 Z2073 112),Z3351,(R (R (R Z6773 u52 52) u75 75) u116 116)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7044,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1397 89),(R (R Z7758 u52 52) u116 116),(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2335,Z3869⟩,⟨⟨Z391,Z7217,Z391,Z391⟩,(R u96 Z1652 96),(R u49 Z2591 49),Z4923⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7341 u75 75),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1931,(R Z3046 u121 121),Z5374⟩,⟨⟨(R u118 Z1131 118),Z7494,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2144,Z3467,(R (R Z6850 u52 52) u116 116)⟩⟩,⟨⟨⟨Z180,(R Z7075 u77 77),Z180,Z180⟩,⟨(R u96 Z1458 96),(R (R Z7807 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z4292⟩,⟨⟨Z475,(R (R Z7259 u52 52) u116 116),Z475,Z475⟩,Z1760,(R u118 Z2778 118),Z5013⟩,⟨⟨(R Z933 u81 81),(R (R (R Z7371 u52 52) u75 75) u116 116),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1988,(R (R Z3157 u117 117) u121 121),Z5772⟩,⟨⟨Z1180,(R (R Z7546 u52 52) u116 116),Z1180,Z1180⟩,Z2177,Z3589,Z6907⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z7152 u52 52) u116 116),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u32 Z1535 32),(R u112 Z2432 112),Z4734⟩,⟨⟨Z588,Z7291,Z588,Z588⟩,Z1819,(R u119 (R Z2836 u117 117) 119),Z5065⟩,⟨⟨Z992,(R Z7413 u77 77),Z992,Z992⟩,(R u119 Z2022 119),(R u119 Z3251 119),Z6722⟩,⟨⟨(R u96 Z1229 96),(R (R Z7612 u52 52) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R Z2237 u75 75),Z3661,(R Z6936 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7016 u52 52) u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u89 Z1338 89),Z7686,(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2287 112),Z3773⟩,⟨⟨Z347,(R Z7190 u77 77),Z347,Z347⟩,(R u96 Z1603 96),(R u113 Z2509 113),Z4883⟩,⟨⟨Z715,(R Z7322 u75 75),Z715,Z715⟩,(R (R Z1894 u5 5) u33 33),(R Z2993 u121 121),Z5202⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R (R Z7468 u52 52) u77 77) u116 116),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z2084,Z3375,(R Z6781 u77 77)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7053 u75 75) u77 77),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1419 32),Z7769,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R Z2345 u77 77),Z3876⟩,⟨⟨Z404,Z7228,Z404,Z404⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2615 113),Z4936⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7355 u75 75),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1954,Z3101,Z5393⟩,⟨⟨Z1138,Z7503,Z1138,Z1138⟩,Z2156,Z3495,Z6867⟩⟩,⟨⟨⟨Z189,(R Z7081 u77 77),Z189,Z189⟩,⟨(R u89 Z1497 89),(R (R Z7820 u52 52) u116 116),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2389 112),Z4452⟩,⟨⟨(R Z506 u73 73),Z7265,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1765,(R u118 (R Z2783 u117 117) 118),Z5019⟩,⟨⟨(R (R Z959 u3 3) u17 17),(R Z7380 u75 75),(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,(R u119 Z2006 119),(R Z3182 u54 54),(R (R (R Z6269 u52 52) u75 75) u116 116)⟩,⟨⟨Z1186,Z7566,Z1186,Z1186⟩,Z2183,Z3632,Z6914⟩⟩,⟨⟨⟨Z285,(R (R Z7161 u52 52) u116 116),Z285,Z285⟩,(R u96 Z1549 96),(R u112 Z2436 112),Z4743⟩,⟨⟨(R Z612 u75 75),(R (R Z7295 u75 75) u77 77),(R Z612 u75 75),(R Z612 u75 75)⟩,(R Z1844 u52 52),(R (R Z2866 u52 52) u54 54),Z5081⟩,⟨⟨Z1021,(R Z7421 u77 77),Z1021,Z1021⟩,(R u48 Z2041 48),(R u48 (R u32 Z3280 32) 48),Z6730⟩,⟨⟨(R u96 Z1238 96),Z7630,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2241 u75 75),Z3670,(R Z6945 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7024 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u89 Z1342 89),Z7739,(R u89 Z1342 89),(R u89 Z1342 89)⟩,Z2313,Z3829⟩,⟨⟨Z351,(R Z7201 u77 77),Z351,Z351⟩,(R u96 Z1607 96),(R u118 (R u113 Z2554 113) 118),Z4909⟩,⟨⟨(R Z721 u77 77),(R (R (R Z7326 u52 52) u75 75) u116 116),(R Z721 u77 77),(R Z721 u77 77)⟩,Z1901,Z2999,Z5256⟩,⟨⟨Z1112,(R (R (R Z7476 u52 52) u77 77) u116 116),Z1112,Z1112⟩,(R u9 Z2096 9),Z3388,(R Z6790 u77 77)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z7059 u75 75),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u96 Z1444 96),(R (R Z7776 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2352 48),Z3886⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z7237,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R (R Z1733 u33 33) u50 50),(R u49 Z2699 49),Z4969⟩,⟨⟨Z894,(R Z7361 u75 75),Z894,Z894⟩,(R u118 Z1960 118),Z3130,Z5406⟩,⟨⟨Z1142,(R (R Z7525 u52 52) u116 116),Z1142,Z1142⟩,Z2165,Z3501,(R (R Z6873 u52 52) u116 116)⟩⟩,⟨⟨⟨Z193,Z7129,Z193,Z193⟩,⟨(R u89 Z1505 89),Z7831,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2406 48),Z4572⟩,⟨⟨(R Z510 u73 73),(R (R Z7272 u52 52) u116 116),(R Z510 u73 73),(R Z510 u73 73)⟩,(R (R Z1791 u3 3) u33 33),(R u119 Z2819 119),Z5038⟩,⟨⟨(R Z983 u81 81),(R (R (R Z7386 u52 52) u75 75) u116 116),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u119 Z2013 119),(R u118 Z3193 118),(R (R (R Z6326 u52 52) u77 77) u116 116)⟩,⟨⟨(R u119 Z1190 119),Z7588,(R u119 Z1190 119),(R u119 Z1190 119)⟩,Z2203,Z3641,(R Z6922 u75 75)⟩⟩,⟨⟨⟨Z294,Z7172,Z294,Z294⟩,(R u96 Z1559 96),(R u112 Z2473 112),Z4752⟩,⟨⟨(R u9 Z619 9),(R (R Z7304 u75 75) u77 77),(R u9 Z619 9),(R u9 Z619 9)⟩,Z1851,(R u49 Z2895 49),Z5132⟩,⟨⟨(R Z1037 u116 116),(R Z7427 u77 77),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u48 Z2050 48),(R u112 (R u96 Z3309 96) 112),Z6757⟩,⟨⟨(R u96 Z1245 96),(R (R Z7646 u52 52) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2249 48),Z3710,Z6975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7035,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,(R (R Z7748 u52 52) u116 116),Z1360,Z1360⟩,Z2327,Z3855⟩,⟨⟨Z377,Z7207,Z377,Z377⟩,(R u96 Z1644 96),(R u113 Z2558 113),Z4915⟩,⟨⟨(R (R Z771 u75 75) u77 77),(R Z7334 u75 75),(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,(R Z1922 u117 117),Z3031,Z5292⟩,⟨⟨Z1126,(R Z7487 u77 77),Z1126,Z1126⟩,(R (R Z2133 u73 73) u121 121),Z3452,Z6817⟩⟩,⟨⟨⟨Z161,(R Z7065 u75 75),Z161,Z161⟩,⟨(R u96 Z1451 96),(R (R Z7786 u52 52) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2364 48),Z4100⟩,⟨⟨Z459,Z7255,Z459,Z459⟩,Z1749,(R u118 Z2773 118),Z4995⟩,⟨⟨Z920,(R Z7367 u75 75),Z920,Z920⟩,(R u118 Z1970 118),(R (R Z3152 u117 117) u121 121),Z5666⟩,⟨⟨Z1160,(R (R Z7533 u52 52) u116 116),Z1160,Z1160⟩,Z2170,Z3519,(R Z6885 u75 75)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7143,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1521 32),(R u112 Z2428 112),Z4652⟩,⟨⟨(R u9 Z525 9),(R (R Z7280 u52 52) u116 116),(R u9 Z525 9),(R u9 Z525 9)⟩,Z1814,(R u119 Z2830 119),Z5046⟩,⟨⟨(R Z988 u81 81),(R Z7397 u75 75),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u119 Z2017 119),Z3211,Z6575⟩,⟨⟨Z1195,Z7596,Z1195,Z1195⟩,Z2223,Z3649,(R (R (R Z6926 u52 52) u75 75) u116 116)⟩⟩,⟨⟨⟨Z300,(R Z7176 u75 75),Z300,Z300⟩,(R u32 Z1574 32),(R u112 Z2480 112),Z4791⟩,⟨⟨Z628,(R Z7311 u75 75),Z628,Z628⟩,(R Z1867 u116 116),(R u49 Z2907 49),Z5149⟩,⟨⟨(R Z1041 u116 116),(R Z7446 u77 77),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u112 Z2065 112),Z3328,(R Z6766 u75 75)⟩,⟨⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7653,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2273 112),Z3761,Z7000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u89 Z1335 89),Z7670,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2281 112),Z3767⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R Z7182 u52 52) u75 75) u116 116),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u96 Z1600 96),(R u49 Z2499 49),Z4842⟩,⟨⟨Z676,(R Z7318 u75 75),Z676,Z676⟩,Z1873,Z2987,Z5181⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z7458 u77 77),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,(R u112 Z2074 112),Z3352,(R Z6776 u75 75)⟩⟩,⟨⟨⟨Z87,Z7046,Z87,Z87⟩,⟨(R u89 Z1401 89),Z7766,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2338,Z3873⟩,⟨⟨Z392,(R (R Z7221 u52 52) u116 116),Z392,Z392⟩,(R u96 Z1658 96),(R u119 (R u113 Z2612 113) 119),Z4927⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7342 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1937,(R Z3047 u121 121),Z5376⟩,⟨⟨Z1133,(R (R Z7495 u52 52) u116 116),Z1133,Z1133⟩,Z2145,Z3488,Z6856⟩⟩,⟨⟨⟨Z184,(R (R (R Z7076 u52 52) u77 77) u116 116),Z184,Z184⟩,⟨Z1466,Z7815,Z1466,Z1466⟩,(R u112 Z2385 112),Z4296⟩,⟨⟨Z497,Z7262,Z497,Z497⟩,Z1761,(R u118 Z2780 118),Z5014⟩,⟨⟨(R Z934 u81 81),(R Z7374 u75 75),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1990,Z3158,(R (R Z6005 u52 52) u116 116)⟩,⟨⟨(R u119 Z1181 119),(R (R Z7555 u52 52) u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2178,Z3595,Z6909⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z7155,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R u96 Z1546 96),(R u112 Z2433 112),Z4735⟩,⟨⟨Z591,Z7292,Z591,Z591⟩,Z1820,(R u119 (R Z2837 u117 117) 119),Z5067⟩,⟨⟨Z1016,(R Z7414 u77 77),Z1016,Z1016⟩,(R u119 Z2023 119),(R u119 Z3252 119),Z6723⟩,⟨⟨(R u96 Z1232 96),(R (R Z7620 u52 52) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2238 u75 75),Z3663,(R Z6939 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7019,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 Z1339 89),Z7733,(R u89 Z1339 89),(R u89 Z1339 89)⟩,Z2292,Z3774⟩,⟨⟨Z348,(R Z7195 u77 77),Z348,Z348⟩,(R u96 Z1604 96),(R u113 Z2513 113),Z4887⟩,⟨⟨(R Z718 u77 77),(R Z7323 u75 75),(R Z718 u77 77),(R Z718 u77 77)⟩,(R (R Z1896 u5 5) u33 33),(R Z2994 u121 121),Z5228⟩,⟨⟨Z1095,(R Z7471 u77 77),Z1095,Z1095⟩,(R u9 Z2090 9),Z3378,(R Z6783 u77 77)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7054 u75 75),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1425 32),(R (R Z7770 u52 52) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2346 u77 77),Z3877⟩,⟨⟨Z405,Z7229,Z405,Z405⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2616 113),Z4940⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z7356 u52 52) u75 75) u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u118 Z1956 118),(R Z3103 u116 116),Z5395⟩,⟨⟨(R u118 Z1139 118),(R (R Z7506 u52 52) u116 116),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2159,Z3496,Z6868⟩⟩,⟨⟨⟨Z190,(R (R Z7101 u52 52) u116 116),Z190,Z190⟩,⟨(R u89 Z1499 89),(R (R Z7821 u52 52) u116 116),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2390 112),Z4492⟩,⟨⟨(R Z507 u73 73),(R (R Z7266 u52 52) u116 116),(R Z507 u73 73),(R Z507 u73 73)⟩,Z1770,(R u118 (R Z2784 u117 117) 118),Z5030⟩,⟨⟨(R (R Z960 u3 3) u17 17),(R Z7381 u75 75),(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,Z2007,(R Z3184 u54 54),(R (R (R Z6270 u52 52) u75 75) u116 116)⟩,⟨⟨(R u119 Z1187 119),Z7568,(R u119 Z1187 119),(R u119 Z1187 119)⟩,Z2185,Z3633,Z6916⟩⟩,⟨⟨⟨Z286,(R (R Z7162 u52 52) u116 116),Z286,Z286⟩,(R u96 Z1556 96),(R u112 Z2437 112),Z4744⟩,⟨⟨(R Z614 u75 75),(R (R Z7297 u75 75) u77 77),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1845,(R u119 (R u118 Z2869 118) 119),Z5082⟩,⟨⟨Z1023,(R Z7422 u77 77),Z1023,Z1023⟩,(R u48 Z2045 48),(R u48 (R u32 Z3284 32) 48),(R (R Z6742 u52 52) u116 116)⟩,⟨⟨(R u96 Z1241 96),Z7631,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2242,Z3703,Z6961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7025 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u89 Z1343 89),Z7740,(R u89 Z1343 89),(R u89 Z1343 89)⟩,Z2314,Z3831⟩,⟨⟨Z352,Z7202,Z352,Z352⟩,(R u96 Z1608 96),(R u118 (R u113 Z2555 113) 118),Z4911⟩,⟨⟨Z723,(R Z7330 u75 75),Z723,Z723⟩,Z1906,Z3015,Z5260⟩,⟨⟨Z1122,(R (R (R Z7477 u52 52) u77 77) u116 116),Z1122,Z1122⟩,(R u9 Z2102 9),Z3393,(R Z6792 u77 77)⟩⟩,⟨⟨⟨Z141,(R Z7060 u75 75),Z141,Z141⟩,⟨(R u96 Z1445 96),Z7779,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2359 48),Z3976⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z7249,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u49 Z2700 49),Z4971⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7362 u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u118 Z1962 118),Z3134,Z5413⟩,⟨⟨Z1148,Z7529,Z1148,Z1148⟩,Z2166,Z3505,Z6881⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7131 u52 52) u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1507,Z7832,Z1507,Z1507⟩,(R u48 Z2408 48),Z4600⟩,⟨⟨Z518,Z7275,Z518,Z518⟩,Z1796,(R u119 Z2821 119),Z5041⟩,⟨⟨(R Z984 u81 81),(R (R (R Z7387 u52 52) u75 75) u116 116),(R Z984 u81 81),(R Z984 u81 81)⟩,Z2014,(R u118 Z3201 118),(R (R (R Z6328 u52 52) u77 77) u116 116)⟩,⟨⟨Z1191,(R (R Z7591 u52 52) u116 116),Z1191,Z1191⟩,Z2209,Z3642,(R Z6923 u75 75)⟩⟩,⟨⟨⟨Z295,(R (R Z7173 u75 75) u77 77),Z295,Z295⟩,(R u96 Z1560 96),(R u112 Z2474 112),Z4758⟩,⟨⟨Z622,(R (R Z7306 u75 75) u77 77),Z622,Z622⟩,Z1853,(R u49 Z2898 49),Z5138⟩,⟨⟨(R Z1038 u116 116),(R (R (R Z7428 u52 52) u77 77) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u112 Z2058 112),Z3318,(R (R Z6758 u52 52) u116 116)⟩,⟨⟨(R u96 Z1247 96),Z7649,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2253 48),Z3756,(R (R Z6976 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z7751,Z1380,Z1380⟩,Z2329,Z3861⟩,⟨⟨Z378,(R (R Z7209 u52 52) u116 116),Z378,Z378⟩,(R u96 Z1645 96),Z2575,Z4917⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z7335 u75 75),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R Z1923 u117 117),Z3035,Z5333⟩,⟨⟨Z1127,(R Z7488 u77 77),Z1127,Z1127⟩,(R (R Z2134 u73 73) u121 121),Z3455,(R (R Z6823 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7067 u75 75),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1452 96),(R (R Z7797 u52 52) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2375 112),Z4104⟩,⟨⟨(R u9 Z465 9),Z7256,(R u9 Z465 9),(R u9 Z465 9)⟩,Z1755,(R u118 Z2774 118),Z5000⟩,⟨⟨(R Z930 u81 81),(R Z7368 u75 75),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1972,(R (R Z3153 u117 117) u121 121),Z5687⟩,⟨⟨Z1175,Z7537,Z1175,Z1175⟩,Z2171,Z3521,(R (R Z6895 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7144,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1522 32),(R u112 Z2429 112),Z4688⟩,⟨⟨(R u9 Z528 9),(R (R Z7281 u52 52) u116 116),(R u9 Z528 9),(R u9 Z528 9)⟩,Z1815,(R u119 Z2831 119),Z5052⟩,⟨⟨Z989,(R Z7404 u77 77),Z989,Z989⟩,Z2018,(R Z3236 u55 55),Z6651⟩,⟨⟨Z1201,(R (R Z7599 u52 52) u116 116),Z1201,Z1201⟩,Z2226,Z3651,(R Z6930 u75 75)⟩⟩,⟨⟨⟨Z308,(R Z7178 u75 75),Z308,Z308⟩,(R u32 Z1575 32),(R u112 Z2481 112),Z4792⟩,⟨⟨(R u9 Z630 9),(R Z7312 u75 75),(R u9 Z630 9),(R u9 Z630 9)⟩,(R Z1868 u116 116),(R u49 Z2910 49),Z5150⟩,⟨⟨Z1042,(R (R (R Z7447 u52 52) u77 77) u116 116),Z1042,Z1042⟩,(R u112 Z2067 112),Z3335,(R Z6767 u75 75)⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R Z7654 u52 52) u116 116),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2274 112),Z3762,Z7001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7009,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u89 Z1336 89),Z7672,(R u89 Z1336 89),(R u89 Z1336 89)⟩,(R u112 Z2285 112),Z3769⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z7185 u75 75),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u96 Z1601 96),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z4861⟩,⟨⟨Z694,(R Z7319 u75 75),Z694,Z694⟩,Z1874,Z2988,Z5196⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z7460 u77 77),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,(R u112 Z2076 112),Z3357,(R Z6778 u75 75)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7047 u52 52) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1411 u75 75),Z7767,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R Z2343 u77 77),Z3874⟩,⟨⟨Z401,Z7225,Z401,Z401⟩,(R u113 (R u65 Z1695 65) 113),(R u119 (R u113 Z2613 113) 119),Z4929⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7353 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1951,(R Z3049 u121 121),Z5378⟩,⟨⟨(R u118 Z1134 118),Z7499,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2146,Z3489,(R (R Z6857 u52 52) u116 116)⟩⟩,⟨⟨⟨Z186,(R Z7079 u77 77),Z186,Z186⟩,⟨Z1486,Z7816,Z1486,Z1486⟩,(R u112 Z2386 112),Z4352⟩,⟨⟨Z501,Z7263,Z501,Z501⟩,Z1762,(R u118 (R Z2781 u117 117) 118),Z5015⟩,⟨⟨Z936,(R Z7376 u75 75),Z936,Z936⟩,Z1995,(R Z3179 u54 54),(R Z6247 u75 75)⟩,⟨⟨(R u119 Z1184 119),Z7564,(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2179,Z3618,Z6910⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z7156,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1547 96),(R u112 Z2434 112),Z4737⟩,⟨⟨Z605,(R (R Z7293 u75 75) u77 77),Z605,Z605⟩,Z1822,(R u119 (R Z2839 u117 117) 119),Z5078⟩,⟨⟨Z1017,(R Z7416 u77 77),Z1017,Z1017⟩,Z2025,Z3260,Z6724⟩,⟨⟨(R u96 Z1235 96),(R (R Z7621 u52 52) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2239 u75 75),Z3665,(R (R (R Z6940 u52 52) u77 77) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z7020,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u89 Z1340 89),Z7734,(R u89 Z1340 89),(R u89 Z1340 89)⟩,Z2295,Z3823⟩,⟨⟨Z349,(R (R (R Z7196 u52 52) u77 77) u116 116),Z349,Z349⟩,(R u96 Z1605 96),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z4888⟩,⟨⟨(R Z719 u77 77),(R Z7324 u75 75),(R Z719 u77 77),(R Z719 u77 77)⟩,(R (R Z1897 u5 5) u33 33),(R Z2996 u121 121),Z5248⟩,⟨⟨Z1096,(R Z7472 u77 77),Z1096,Z1096⟩,(R u9 Z2093 9),Z3384,(R Z6784 u77 77)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7056 u75 75),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1430 32),Z7774,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2347 u77 77),Z3878⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z7231,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1712,(R u113 Z2617 113),Z4946⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7359 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u118 Z1958 118),(R Z3104 u116 116),Z5401⟩,⟨⟨(R u118 Z1140 118),Z7509,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2162,Z3498,(R (R Z6871 u52 52) u116 116)⟩⟩,⟨⟨⟨Z191,Z7108,Z191,Z191⟩,⟨Z1501,(R (R Z7822 u52 52) u116 116),Z1501,Z1501⟩,(R u48 Z2403 48),Z4564⟩,⟨⟨(R Z508 u73 73),Z7269,(R Z508 u73 73),(R Z508 u73 73)⟩,(R (R Z1788 u3 3) u33 33),(R u118 (R Z2785 u117 117) 118),Z5032⟩,⟨⟨(R (R Z962 u3 3) u17 17),(R Z7382 u75 75),(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,(R u119 Z2009 119),(R u118 Z3189 118),(R (R (R Z6271 u52 52) u75 75) u116 116)⟩,⟨⟨Z1188,(R (R Z7572 u52 52) u116 116),Z1188,Z1188⟩,Z2188,Z3635,(R Z6918 u75 75)⟩⟩,⟨⟨⟨Z289,Z7170,Z289,Z289⟩,(R u96 Z1557 96),(R u48 Z2471 48),Z4745⟩,⟨⟨(R Z616 u75 75),(R (R Z7300 u75 75) u77 77),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1846,(R u119 (R u118 Z2870 118) 119),Z5086⟩,⟨⟨Z1027,(R Z7424 u77 77),Z1027,Z1027⟩,(R u48 Z2047 48),(R u112 (R u96 Z3300 96) 112),(R Z6748 u75 75)⟩,⟨⟨(R u96 Z1242 96),Z7632,(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2243 48),Z3704,(R (R Z6965 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7026 u52 52) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1350,Z7745,Z1350,Z1350⟩,Z2315,Z3852⟩,⟨⟨Z353,Z7203,Z353,Z353⟩,(R u32 Z1642 32),(R u113 Z2556 113),Z4913⟩,⟨⟨Z747,(R Z7331 u75 75),Z747,Z747⟩,(R Z1918 u117 117),Z3018,Z5271⟩,⟨⟨Z1124,(R (R (R Z7478 u52 52) u77 77) u116 116),Z1124,Z1124⟩,(R Z2104 u33 33),Z3395,(R (R Z6800 u52 52) u116 116)⟩⟩,⟨⟨⟨Z158,(R Z7061 u75 75),Z158,Z158⟩,⟨(R u96 Z1446 96),Z7781,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2360 48),Z4056⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R (R Z7251 u52 52) u116 116),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u118 Z2771 118),Z4992⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7363 u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u118 Z1966 118),Z3135,Z5547⟩,⟨⟨Z1154,Z7531,Z1154,Z1154⟩,Z2167,Z3506,Z6882⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7136,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1510 89),(R (R Z7842 u52 52) u116 116),(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u48 Z2409 48),Z4624⟩,⟨⟨Z519,Z7276,Z519,Z519⟩,Z1812,(R u119 Z2822 119),Z5043⟩,⟨⟨(R Z985 u81 81),(R Z7395 u75 75),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u119 Z2015 119),(R u118 Z3202 118),(R (R Z6425 u52 52) u116 116)⟩,⟨⟨(R u119 Z1192 119),Z7594,(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2217,Z3644,(R Z6924 u75 75)⟩⟩,⟨⟨⟨Z296,(R Z7174 u75 75),Z296,Z296⟩,(R u96 Z1561 96),(R u112 Z2477 112),Z4777⟩,⟨⟨(R u9 Z624 9),(R Z7308 u75 75),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1857,(R u49 Z2901 49),Z5140⟩,⟨⟨(R Z1039 u116 116),(R Z7433 u77 77),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u112 Z2061 112),Z3322,Z6761⟩,⟨⟨(R u89 Z1281 89),Z7651,(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u48 Z2255 48),Z3759,(R (R Z6995 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7037 u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u89 Z1388 89),Z7753,(R u89 Z1388 89),(R u89 Z1388 89)⟩,Z2332,Z3866⟩,⟨⟨Z380,Z7214,Z380,Z380⟩,(R u96 Z1648 96),(R u49 Z2589 49),Z4919⟩,⟨⟨(R Z774 u77 77),(R Z7336 u75 75),(R Z774 u77 77),(R Z774 u77 77)⟩,Z1924,Z3042,Z5357⟩,⟨⟨(R u118 Z1128 118),Z7491,(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R (R Z2135 u73 73) u121 121),Z3456,(R (R Z6842 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7072 u77 77),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1456 96),Z7802,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z4168⟩,⟨⟨(R u9 Z466 9),Z7257,(R u9 Z466 9),(R u9 Z466 9)⟩,Z1756,(R u118 Z2775 118),Z5001⟩,⟨⟨(R Z931 u81 81),(R Z7369 u75 75),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1977,(R Z3154 u121 121),Z5713⟩,⟨⟨Z1177,(R (R Z7540 u52 52) u116 116),Z1177,Z1177⟩,Z2172,Z3524,Z6899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7145,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1523 32),(R u112 Z2430 112),Z4692⟩,⟨⟨Z531,(R (R Z7282 u52 52) u116 116),Z531,Z531⟩,Z1817,(R u119 (R Z2834 u117 117) 119),Z5061⟩,⟨⟨Z990,(R (R (R Z7405 u52 52) u77 77) u116 116),Z990,Z990⟩,(R u119 Z2019 119),(R u119 Z3248 119),(R Z6715 u75 75)⟩,⟨⟨(R u32 Z1219 32),(R (R Z7606 u52 52) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2227,Z3654,(R Z6931 u75 75)⟩⟩,⟨⟨⟨Z309,(R Z7179 u75 75),Z309,Z309⟩,(R u32 Z1577 32),(R u112 Z2487 112),Z4793⟩,⟨⟨(R u9 Z631 9),(R Z7313 u75 75),(R u9 Z631 9),(R u9 Z631 9)⟩,(R Z1869 u116 116),Z2946,Z5151⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z7452 u77 77),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u112 Z2070 112),Z3337,(R Z6769 u75 75)⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7660,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,(R u112 Z2275 112),Z3763,Z7002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7010 u52 52) u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u89 Z1337 89),(R (R Z7677 u52 52) u116 116),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2286 112),Z3771⟩,⟨⟨Z329,(R Z7187 u75 75),Z329,Z329⟩,(R u96 Z1602 96),(R u113 Z2506 113),Z4876⟩,⟨⟨Z714,(R Z7320 u75 75),Z714,Z714⟩,(R (R Z1893 u5 5) u33 33),Z2991,Z5198⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R (R Z7462 u52 52) u77 77) u116 116),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z2083,Z3372,(R Z6779 u77 77)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1414 32),Z7768,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2344 u77 77),Z3875⟩,⟨⟨Z403,Z7226,Z403,Z403⟩,(R u113 (R u65 Z1701 65) 113),(R u119 (R u113 Z2614 113) 119),Z4935⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7354 u75 75),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u118 Z1953 118),(R Z3051 u121 121),Z5380⟩,⟨⟨(R u118 Z1137 118),Z7502,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2150,Z3491,(R (R Z6863 u52 52) u116 116)⟩⟩,⟨⟨⟨Z188,(R Z7080 u77 77),Z188,Z188⟩,⟨(R Z1489 u25 25),Z7817,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2387 112),Z4400⟩,⟨⟨Z504,Z7264,Z504,Z504⟩,Z1763,(R u118 (R Z2782 u117 117) 118),Z5017⟩,⟨⟨Z941,(R (R (R Z7377 u52 52) u75 75) u116 116),Z941,Z941⟩,Z2004,(R Z3180 u54 54),(R Z6263 u75 75)⟩,⟨⟨Z1185,Z7565,Z1185,Z1185⟩,Z2182,Z3619,(R (R Z6911 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7157,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1548 96),(R u112 Z2435 112),Z4741⟩,⟨⟨Z606,(R (R Z7294 u75 75) u77 77),Z606,Z606⟩,(R Z1843 u52 52),(R (R Z2865 u52 52) u55 55),Z5080⟩,⟨⟨Z1018,(R (R (R Z7417 u52 52) u77 77) u116 116),Z1018,Z1018⟩,(R u48 Z2035 48),(R u48 (R u32 Z3274 32) 48),(R (R Z6725 u52 52) u116 116)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7622 u52 52) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2240 u75 75),Z3668,(R Z6943 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z7021,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u89 Z1341 89),(R (R Z7735 u52 52) u116 116),(R u89 Z1341 89),(R u89 Z1341 89)⟩,Z2312,Z3826⟩,⟨⟨Z350,(R Z7199 u77 77),Z350,Z350⟩,(R u96 Z1606 96),(R u118 (R u113 Z2553 113) 118),Z4904⟩,⟨⟨(R Z720 u77 77),(R Z7325 u75 75),(R Z720 u77 77),(R Z720 u77 77)⟩,Z1899,(R Z2997 u121 121),Z5250⟩,⟨⟨Z1101,(R Z7473 u77 77),Z1101,Z1101⟩,Z2095,Z3385,(R (R (R Z6787 u52 52) u77 77) u116 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7058 u75 75),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1440 96),Z7775,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2349 48),Z3881⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z7235,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1723,(R u49 Z2698 49),Z4948⟩,⟨⟨Z883,(R Z7360 u75 75),Z883,Z883⟩,Z1959,Z3105,Z5404⟩,⟨⟨(R u118 Z1141 118),Z7511,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2164,Z3500,(R (R Z6872 u52 52) u116 116)⟩⟩,⟨⟨⟨Z192,Z7111,Z192,Z192⟩,⟨(R u89 Z1503 89),Z7830,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u48 Z2405 48),Z4568⟩,⟨⟨(R Z509 u73 73),Z7271,(R Z509 u73 73),(R Z509 u73 73)⟩,(R (R Z1789 u3 3) u33 33),(R u119 Z2818 119),Z5036⟩,⟨⟨Z967,(R (R (R Z7385 u52 52) u75 75) u116 116),Z967,Z967⟩,Z2010,(R u118 Z3192 118),(R (R (R Z6272 u52 52) u75 75) u116 116)⟩,⟨⟨(R u119 Z1189 119),Z7576,(R u119 Z1189 119),(R u119 Z1189 119)⟩,Z2189,Z3639,(R Z6920 u75 75)⟩⟩,⟨⟨⟨Z293,Z7171,Z293,Z293⟩,(R u96 Z1558 96),(R u112 Z2472 112),Z4749⟩,⟨⟨Z617,(R (R (R (R Z7301 u52 52) u75 75) u77 77) u116 116),Z617,Z617⟩,Z1848,(R u119 Z2876 119),Z5105⟩,⟨⟨Z1029,(R Z7425 u77 77),Z1029,Z1029⟩,(R u48 Z2048 48),(R u112 (R u96 Z3306 96) 112),Z6754⟩,⟨⟨(R u96 Z1244 96),Z7645,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2247 48),Z3708,Z6969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,Z7747,Z1359,Z1359⟩,Z2326,Z3854⟩,⟨⟨Z354,Z7205,Z354,Z354⟩,(R u96 Z1643 96),(R u113 Z2557 113),Z4914⟩,⟨⟨Z749,(R Z7333 u75 75),Z749,Z749⟩,(R Z1920 u117 117),Z3025,Z5285⟩,⟨⟨(R u118 Z1125 118),(R Z7486 u77 77),(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2110,Z3434,(R (R Z6812 u52 52) u116 116)⟩⟩,⟨⟨⟨Z160,(R (R (R Z7062 u52 52) u75 75) u116 116),Z160,Z160⟩,⟨(R u96 Z1450 96),(R (R Z7785 u52 52) u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2361 48),Z4084⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z7254,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u118 Z2772 118),Z4994⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7364 u52 52) u75 75) u116 116),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u118 Z1969 118),Z3141,Z5559⟩,⟨⟨Z1159,Z7532,Z1159,Z1159⟩,Z2169,Z3517,Z6883⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7139 u52 52) u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1516 u77 77),Z7852,(R Z1516 u77 77),(R Z1516 u77 77)⟩,(R u48 Z2411 48),Z4632⟩,⟨⟨Z522,Z7277,Z522,Z522⟩,Z1813,(R u119 Z2823 119),Z5045⟩,⟨⟨(R Z986 u81 81),(R Z7396 u75 75),(R Z986 u81 81),(R Z986 u81 81)⟩,Z2016,Z3207,(R (R Z6469 u52 52) u116 116)⟩,⟨⟨(R u119 Z1193 119),Z7595,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2218,Z3645,(R Z6925 u75 75)⟩⟩,⟨⟨⟨Z298,(R Z7175 u75 75),Z298,Z298⟩,Z1570,(R u112 Z2478 112),Z4789⟩,⟨⟨(R u9 Z625 9),(R Z7310 u75 75),(R u9 Z625 9),(R u9 Z625 9)⟩,(R Z1865 u116 116),(R u49 Z2904 49),Z5141⟩,⟨⟨(R Z1040 u116 116),(R Z7444 u77 77),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2064 112),Z3326,Z6763⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7652,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u112 Z2269 112),Z3760,Z6999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z7041,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u89 Z1390 89),(R (R Z7757 u52 52) u116 116),(R u89 Z1390 89),(R u89 Z1390 89)⟩,Z2333,Z3868⟩,⟨⟨Z386,Z7215,Z386,Z386⟩,(R u96 Z1649 96),(R u49 Z2590 49),Z4921⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7337 u52 52) u75 75) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1929,Z3044,Z5366⟩,⟨⟨(R u118 Z1130 118),Z7492,(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2136,Z3465,Z6846⟩⟩,⟨⟨⟨Z179,(R Z7073 u77 77),Z179,Z179⟩,⟨(R u96 Z1457 96),(R (R Z7806 u52 52) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z4232⟩,⟨⟨Z472,Z7258,Z472,Z472⟩,Z1759,(R u118 Z2776 118),Z5002⟩,⟨⟨(R Z932 u81 81),(R Z7370 u75 75),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1978,(R (R Z3156 u117 117) u121 121),Z5770⟩,⟨⟨(R u119 Z1178 119),Z7543,(R u119 Z1178 119),(R u119 Z1178 119)⟩,Z2176,Z3525,(R Z6901 u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z7146 u52 52) u116 116),Z247,Z247⟩,(R u32 Z1531 32),(R u112 Z2431 112),Z4733⟩,⟨⟨Z565,Z7290,Z565,Z565⟩,Z1818,(R u119 (R Z2835 u117 117) 119),Z5062⟩,⟨⟨Z991,(R Z7411 u77 77),Z991,Z991⟩,(R u119 Z2020 119),Z3250,Z6721⟩,⟨⟨(R u32 Z1221 32),Z7610,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2229,Z3658,(R Z6933 u77 77)⟩⟩,⟨⟨⟨Z310,(R Z7180 u75 75),Z310,Z310⟩,(R u32 Z1581 32),(R u49 Z2495 49),Z4797⟩,⟨⟨(R u9 Z637 9),(R (R (R Z7314 u52 52) u75 75) u116 116),(R u9 Z637 9),(R u9 Z637 9)⟩,(R Z1870 u116 116),Z2956,Z5153⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7454 u77 77),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u112 Z2071 112),Z3339,(R Z6772 u75 75)⟩,⟨⟨Z1307,(R (R Z7661 u52 52) u116 116),Z1307,Z1307⟩,(R u112 Z2279 112),Z3764,(R (R Z7003 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17794 ok17794)
