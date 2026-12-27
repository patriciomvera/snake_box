import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31666 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 3318163) (lf 91262820859940) (lf 1122313)) (node (lf 16174686353) (lf 9371927866530652176424) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 141296774479886) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 693631311784656908) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82209907429036952849072136) (lf 7822131135164449013776) (lf 7305793449980110340134) (lf 82209907429036952849072136)) (node (lf 138001528610971) (lf 9150422825756193669166) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164807) (lf 17247830052) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 5682263785514463297550) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 9372080980121890029592) (lf 1062957271447273522) (lf 102815008792731)) (node (lf 2105521) (lf 9150566947541339553850) (lf 2105521) (lf 2105521)) (node (lf 8389369933) (lf 1157540566109143108) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747966) (lf 9002704743684521541652) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 57727112224777) (lf 9297942726354516951070) (lf 8781596043866528170054) (lf 57727112224777)) (node (lf 42336231399437) (lf 9372081028500401651824) (lf 42336231399437) (lf 42336231399437)) (node (lf 860231) (lf 693629112761401352) (lf 860231) (lf 860231)) (node (lf 3309861) (lf 9224480003735157653524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1269901) (lf 3457393) (lf 130849266090020) (lf 1269901)) (node (lf 134153036562613) (lf 9297969755648862617644) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605092925651) (lf 945837291111456788) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818464107209818288) (lf 7305658327697637818380) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 679987) (lf 8043555114444149587984) (lf 8781596026274342125606) (lf 679987)) (node (lf 8389107741) (lf 9298140893534214635566) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 945847192018108454) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 78072305238030) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 7822194192156302082076) (lf 115455700910130) (lf 85837127663781805736280076)) (node (lf 125358554316997) (lf 9371909869724328706120) (lf 125358554316997) (lf 125358554316997)) (node (lf 6376087583) (lf 1157559257941311558) (lf 6376087583) (lf 6376087583)) (node (lf 2105593) (lf 747678908983590932) (lf 2105593) (lf 2105593))) (node (node (lf 26941055131685) (lf 9297996769550045495326) (lf 8781596046065551425610) (lf 26941055131685)) (node (lf 130306960629957) (lf 88519813251080) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129453998121) (lf 945830694041829384) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227955) (lf 8781397861293667696666) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11611119757) (lf 3187075) (lf 1062960569982205988) (lf 11611119757)) (node (lf 3825655833) (lf 9371864818334892130348) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 141297579278362) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768820) (lf 1107962482066341900) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 116560313417877) (lf 9371846788543219826704) (lf 135247849472042) (lf 116560313417877)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 17247830058) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578857179) (lf 882783599270068238) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10551960966121102983182) (lf 9371783744745506291740) (lf 7453376426261984362564) (lf 10551960966121102983182)) (node (lf 99135164195684672269221896) (lf 9298140910026889052236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 778333) (lf 1098993765584617505) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 81370840186900) (lf 3195149) (lf 3195149))) (node (node (lf 1433647) (lf 8043744273325080887326) (lf 1108000964973756498) (lf 1433647)) (node (lf 52232104534031) (lf 1157509776025010188) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507057873069) (lf 8707809033486695284744) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227973) (lf 1107970178647736346) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10671497359) (lf 5829855753602429288464) (lf 91262820892710) (lf 10671497359)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 8117540287063797563540) (lf 1157555956453589018) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298276040563618382004) (lf 9076707888363561631756) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12416393365) (lf 8043492068447412797464) (lf 111057654333482) (lf 12416393365)) (node (lf 499745) (lf 9372062982216054931510) (lf 499745) (lf 499745)) (node (lf 138003676356763) (lf 141301337702450) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792889672658419772) (lf 1071934784022577166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1315079681447624741) (lf 8043537107742221467678) (lf 9224317900536851087428) (lf 1315079681447624741)) (node (lf 181424653697099) (lf 9372026969911710318676) (lf 181424653697099) (lf 181424653697099)) (node (lf 1777873) (lf 1108016358136594465) (lf 1777873) (lf 1777873)) (node (lf 3522841) (lf 7748542319452104507412) (lf 3522841) (lf 3522841))) (node (node (lf 3288719377) (lf 9371765736944066543656) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 1157555955514064908) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523751535) (lf 8781289767206029213708) (lf 8523751535) (lf 8523751535)) (node (lf 3293515) (lf 8707809043382299934746) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1188989885655154697) (lf 3473761) (lf 1071947978161569828) (lf 1188989885655154697)) (node (lf 1378133375436881971) (lf 9372062974519473537064) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948559) (lf 1157560353694859278) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788145326) (lf 8707556834106585333772) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 114908697043081) (lf 9150296708473952649232) (lf 9076680881059448520742) (lf 114908697043081)) (node (lf 1126004373065261210) (lf 8855337970971087274030) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038151) (lf 141303753916452) (lf 14967038151) (lf 14967038151)) (node (lf 1144050661371822262) (lf 7305604285601620901902) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120409073885339) (lf 7822131141761518780444) (lf 945864778902454322) (lf 120409073885339)) (node (lf 46734412161093) (lf 9298239979323086733370) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 1157555959272161348) (lf 14832853197) (lf 14832853197)) (node (lf 140204578824415) (lf 909808493555646484) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 101716168335497) (lf 8043591150937750011934) (lf 1062958370959196230) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 141298384551969) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909351) (lf 909801896485879816) (lf 909351) (lf 909351)) (node (lf 3457321) (lf 945840589646364698) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1663131) (lf 3178869) (lf 1098986069003108388) (lf 1663131)) (node (lf 1098981675520925844) (lf 7600896322462261133356) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 133055538430163) (lf 141297177133076) (lf 133055538430163) (lf 133055538430163)) (node (lf 16846332147) (lf 76969169731596) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004497941) (lf 7379481334988652527632) (lf 1071947978162110502) (lf 29139004497941)) (node (lf 16980091061) (lf 9372062977818008420398) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1157554857747251238) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 882783596854001678) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121506572230805) (lf 6862972507520915324956) (lf 1108000964973576242) (lf 121506572230805)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 6375989279) (lf 1157562556476244038) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 882786895388819476) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964941) (lf 8043681222930297585694) (lf 1062960569982451786) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 1157533965012746248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1098953083654127624) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 945840589646413850) (lf 3506487) (lf 3506487)))) (node (node (node (lf 112710479126669) (lf 3309947) (lf 115455700910116) (lf 112710479126669)) (node (lf 8120639541) (lf 9371873825534146887724) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 1157532866709061658) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576181) (lf 9076680866765797359628) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429905055) (lf 9150539902853831098384) (lf 107759119401002) (lf 14429905055)) (node (lf 12819325087) (lf 9372062981116543303732) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 141303753916458) (lf 67626072694811) (lf 67626072694811)) (node (lf 138004481663163) (lf 7748524301755060109326) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 10671579279) (lf 8855355975473992138780) (lf 8781541999571487998020) (lf 10671579279)) (node (lf 119310502125765) (lf 9372026965513663807564) (lf 119310502125765) (lf 119310502125765)) (node (lf 761937) (lf 1157562557281550418) (lf 761937) (lf 761937)) (node (lf 3211535) (lf 7748515297854340235284) (lf 3211535) (lf 3211535))) (node (node (lf 34637770743823) (lf 9371927861033094037534) (lf 9076861049233799479378) (lf 34637770743823)) (node (lf 61029271330831) (lf 141296639754252) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104396091597) (lf 9224317867551502254088) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162439) (lf 9076680874462378754074) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11745353871) (lf 6346382602065745772560) (lf 91266444771366) (lf 11745353871)) (node (lf 67624059232283) (lf 9372080991117006307372) (lf 67624059232283) (lf 67624059232283)) (node (lf 9003002018649834291348) (lf 1157560354500165658) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 9002956940865608237068) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 7527046284777389129752) (lf 1062964968028782634) (lf 1269787)) (node (lf 1564857) (lf 9371846811632964010042) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 141303082745906) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 9076870019049658892302) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1368103) (lf 8043555122140730982430) (lf 9076861041537218084932) (lf 1368103)) (node (lf 129206509478091) (lf 9372026971011221946454) (lf 129206509478091) (lf 129206509478091)) (node (lf 1712289) (lf 1157560360539963508) (lf 1712289) (lf 1712289)) (node (lf 3473693) (lf 945837292588253204) (lf 3473693) (lf 3473693))) (node (node (lf 7583703085) (lf 7527172394363048755240) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 725164211931660302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 666609713483513868) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162451) (lf 9224317877447106904090) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 110511187435657) (lf 3178861) (lf 115454224187428) (lf 110511187435657)) (node (lf 29140480991253) (lf 8855220876281263800364) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 141297176576020) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 891789696731217932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7674638256168252850316) (lf 7822176171160722800656) (lf 8781541983078813581350) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 8043708253324154880046) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 91268122558502) (lf 5973401685) (lf 5973401685)) (node (lf 66528440393833) (lf 1062927584633061390) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983952629915) (lf 9297870667660967264284) (lf 1098987168514752562) (lf 981886983952629915)) (node (lf 117111747322053) (lf 9372080998813587701818) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 1157562556342026308) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 1071938082556903444) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 828759099802173576) (lf 8855256897381701435422) (lf 1126008766681907270) (lf 828759099802173576)) (node (lf 121509793849541) (lf 141303619682337) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121098345) (lf 7305658325498614562824) (lf 8121098345) (lf 8121098345)) (node (lf 3244331) (lf 1098962979258662938) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42333143965709) (lf 3252619) (lf 108858631045156) (lf 42333143965709)) (node (lf 12416639143) (lf 9371783753541599313964) (lf 12416639143) (lf 12416639143)) (node (lf 46734814781461) (lf 1157559254585868308) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 76972793610252) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516339658901) (lf 7527109330774125920272) (lf 9076870032243798425638) (lf 99516339658901)) (node (lf 4228341815) (lf 8043618184630142189620) (lf 4228341815) (lf 4228341815)) (node (lf 16711885001) (lf 1157562554328760358) (lf 16711885001) (lf 16711885001)) (node (lf 1702429936701104218) (lf 78072305303566) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 8117414157133615939732) (lf 8043591149838238384156) (lf 134148204068914) (lf 8117414157133615939732)) (node (lf 14362984647) (lf 9372062992111659581512) (lf 14362984647) (lf 14362984647)) (node (lf 17114587355) (lf 1157555959674814538) (lf 17114587355) (lf 17114587355)) (node (lf 3514795) (lf 81370840121364) (lf 3514795) (lf 3514795))) (node (node (lf 130304007577741) (lf 9371864810638310735902) (lf 1126010965705162826) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 1157554855733985288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7453376393276635529224) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 1107970178647670810) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171471) (lf 3441021) (lf 1108000964973576228) (lf 1171471)) (node (lf 12416639157) (lf 8043744281021662281772) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319253) (lf 1157536165243994138) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205941) (lf 8707754992490189996044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14362787992) (lf 5829873772398985314328) (lf 945864778902454314) (lf 14362787992)) (node (lf 17114325175) (lf 9371783759039157452854) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 141300398063666) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034554964132026) (lf 9224263827654508593166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 270367) (lf 8855419025868775440412) (lf 7748542345840383574084) (lf 270367)) (node (lf 114912455598217) (lf 9298140911126400680014) (lf 114912455598217) (lf 114912455598217)) (node (lf 1827033) (lf 141303619682408) (lf 1827033) (lf 1827033)) (node (lf 3440913) (lf 9224254823753788719124) (lf 3440913) (lf 3440913))) (node (node (lf 131403384938639) (lf 9298275992726942973982) (lf 9076897078030818508882) (lf 131403384938639)) (node (lf 114912858267791) (lf 1157533965281181708) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 9076870015751124008968) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424585) (lf 8707755000186771390490) (lf 3424585) (lf 3424585)))) (node (node (node (lf 927837191354318991) (lf 8043483056850111528976) (lf 909818389160411174) (lf 927837191354318991)) (node (lf 67624193450011) (lf 7600878309163263246382) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 10804936740) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1071933684510949388) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 9297996766251510611992) (lf 129749620686890) (lf 3959660571)) (node (lf 1548473) (lf 9371864826031473524794) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029609626) (lf 135250735710258) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 693635708891643924) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100067236446375) (lf 9371720695450234617886) (lf 7748542346939895201862) (lf 100067236446375)) (node (lf 15772262603) (lf 9150666044325327929434) (lf 15772262603) (lf 15772262603)) (node (lf 1990891) (lf 7305541231908302716936) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 9076743921558627172372) (lf 3408159) (lf 3408159))) (node (node (lf 11879702701) (lf 7822338313941447966760) (lf 11879702701) (lf 11879702701)) (node (lf 5436465229) (lf 88520215904270) (lf 5436465229) (lf 5436465229)) (node (lf 69826438094895) (lf 7453151215494289850380) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391829) (lf 1107970178648178714) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 109961364504713) (lf 3285391) (lf 111055640870948) (lf 109961364504713)) (node (lf 64324987297813) (lf 7527082324569524437036) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 882786895388745748) (lf 1728595) (lf 1728595)) (node (lf 132507192107217) (lf 1062926485121433612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 417813) (lf 6862963493724590800912) (lf 7748542329347709157414) (lf 417813)) (node (lf 4094074909) (lf 9371900848231422787630) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 891803994342080550) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 747675610448707598) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 9371702679952213475356) (lf 111057654333490) (lf 51129237069837)) (node (lf 1026937276964864197) (lf 9371864833728054919240) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16980353181) (lf 108862456528966) (lf 16980353181) (lf 16980353181)) (node (lf 1056889) (lf 747678905359712276) (lf 1056889) (lf 1056889))) (node (node (lf 163830319906859) (lf 7600896314765679738910) (lf 9076897071433748742214) (lf 163830319906859)) (node (lf 130305886871693) (lf 1157506477221642248) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121032745) (lf 74773770354696) (lf 8121032745) (lf 8121032745)) (node (lf 3391789) (lf 7305658335394219212826) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1207006484530069517) (lf 3449251) (lf 1107994367903711268) (lf 1207006484530069517)) (node (lf 16577388711) (lf 8043699245025388494892) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 88521021095962) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 945832893065084940) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 98966516727957) (lf 9297996761853464100880) (lf 115454224252970) (lf 98966516727957)) (node (lf 4228309039) (lf 8855337974269622157364) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978123) (lf 141300532297770) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204713140467) (lf 1107963581577969678) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870927) (lf 8043618171436002656284) (lf 1108015258624950322) (lf 34636696870927)) (node (lf 57729259986953) (lf 9371873843126332932172) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 115459526295634) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 882786895388885012) (lf 3227913) (lf 3227913))) (node (node (lf 129754184654988) (lf 9298086841542593069086) (lf 9224480033421971603530) (lf 129754184654988)) (node (lf 44535523139599) (lf 725157614727577612) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792233005) (lf 9224263824355973709832) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 945840589646479386) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863667727) (lf 3383707) (lf 135247849914404) (lf 43433863667727)) (node (lf 12416622761) (lf 8855419034664868462636) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 141297579786266) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664330421) (lf 9224263826554996965388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10330573028833030774804) (lf 9371648634557661675544) (lf 1098987168514752554) (lf 10330573028833030774804)) (node (lf 516157) (lf 9371900852629469298742) (lf 516157) (lf 516157)) (node (lf 122610245066955) (lf 141300532297778) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732084845) (lf 945833994053369870) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319071) (lf 9150666010240467468316) (lf 8707809066472044118084) (lf 1319071)) (node (lf 972891882211803272) (lf 9372026966613175435342) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1810649) (lf 1157559260491448428) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 8707754996888236507156) (lf 3408153) (lf 3408153))) (node (node (lf 1071961176731410574) (lf 9297942731852075089960) (lf 1126035154961088616) (lf 1071961176731410574)) (node (lf 131406606491851) (lf 1157540562351046668) (lf 131406606491851) (lf 131406606491851)) (node (lf 9298240007368015970476) (lf 639588116256112652) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3162443) (lf 7748542322750639390746) (lf 3162443) (lf 3162443)))) (node (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 1071947978161668134) (lf 44531361898509)) (node (lf 67623924883483) (lf 9371765740242601426990) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384967) (lf 141300532297764) (lf 14564384967) (lf 14564384967)) (node (lf 69826975031351) (lf 9076861010750892507148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6107160603) (lf 9371864807339775852568) (lf 891820483057057842) (lf 6107160603)) (node (lf 1515697) (lf 9371873833230728282170) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 891820489163980868) (lf 8389369947) (lf 8389369947)) (node (lf 69827243729007) (lf 7305604288900155785236) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1384489) (lf 7600842271570151194654) (lf 9076707920249398837318) (lf 1384489)) (node (lf 1679437) (lf 9372063002007264231514) (lf 1679437) (lf 1679437)) (node (lf 16443547845) (lf 666607514460258312) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 1107966880113295380) (lf 3178789) (lf 3178789))) (node (node (lf 11879686313) (lf 9150512894450206359592) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 1157533965415399438) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 9002677717688710758412) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539285) (lf 9076870025646728658970) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 22541666230281) (lf 3375457) (lf 891803990382395428) (lf 22541666230281)) (node (lf 8855234388183685070992) (lf 9150666016837537234984) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 1157554856136638478) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788374734) (lf 7305604284502109274124) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 82209907429036952849055752) (lf 7895918111459421437968) (lf 7453367402570055188518) (lf 82209907429036952849055752)) (node (lf 104466222637210) (lf 9297996778346138517550) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430134471) (lf 141303082745892) (lf 14430134471) (lf 14430134471)) (node (lf 135805995245751) (lf 666610813532012558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120407194837147) (lf 6346391615862070296604) (lf 1071964470836232242) (lf 120407194837147)) (node (lf 2105505) (lf 9298140900131284402234) (lf 2105505) (lf 2105505)) (node (lf 6241755165) (lf 107762944901188) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 9076491719979493965844) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678582280) (lf 6862999530218191224862) (lf 9002956972751445442630) (lf 89464347826477860678582280)) (node (lf 59929625469003) (lf 9372081032898448162936) (lf 59929625469003) (lf 59929625469003)) (node (lf 860199) (lf 7305604282303086018568) (lf 860199) (lf 860199)) (node (lf 3326245) (lf 84665214205978) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1663117) (lf 3482023) (lf 135247849472036) (lf 1663117)) (node (lf 1098981675520925844) (lf 9371756731943835041836) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1089990970954121427) (lf 945844442366623764) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1153054011731607728) (lf 7748380185467472363532) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1220629) (lf 8855211853688846254096) (lf 9002956955159259398182) (lf 1220629)) (node (lf 12685107381) (lf 9371927869829187059758) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 1157540564095877158) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315055288) (lf 1062927584633110542) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736230924) (lf 8855211860285916020764) (lf 1062964968028782642) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9150566955237920948296) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 1107994367903711265) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 9002758786880050085908) (lf 2105585) (lf 2105585))) (node (node (lf 33538124898341) (lf 9371783745845017919518) (lf 9002956974950468698186) (lf 33538124898341)) (node (lf 121509793800333) (lf 882794046778015752) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500509225) (lf 74773770420232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277107) (lf 9076545766473557393434) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13758603405) (lf 3219847) (lf 1071967769371164708) (lf 13758603405)) (node (lf 8120639543) (lf 8043708252224643252268) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 88521021210650) (lf 134704738771155) (lf 134704738771155)) (node (lf 1675405039931916340) (lf 1125976880844259340) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12282224793) (lf 7822338300747308433424) (lf 137447141163050) (lf 12282224793)) (node (lf 8523341855) (lf 8855401024664405458996) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 141303082745898) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578857147) (lf 8781532962685419290638) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 10551960982613844549658) (lf 9371846795140289593372) (lf 7748524331441874059332) (lf 10551960982613844549658)) (node (lf 99135754527527676485877768) (lf 9371927886321861476428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 778329) (lf 1157559258746617938) (lf 778329) (lf 778329)) (node (lf 3244301) (lf 1062930883168059412) (lf 3244301) (lf 3244301))) (node (node (lf 26941189349391) (lf 8855419026968287068190) (lf 1126015363751673938) (lf 26941189349391)) (node (lf 61028197556239) (lf 88520081571852) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 8781596009781667708936) (lf 130307900154029) (lf 130307900154029)) (node (lf 3260741) (lf 7748515301152875118618) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11745239183) (lf 6346364587667236257808) (lf 882796790993469478) (lf 11745239183)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406036) (lf 1098966830100152346) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9150688575524852891828) (lf 945832894541742092) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14563877013) (lf 8855148807692109463576) (lf 1071967769371164714) (lf 14563877013)) (node (lf 466993) (lf 9372080996614564446262) (lf 466993) (lf 466993)) (node (lf 138003407855819) (lf 10805379122) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 1107963581578412046) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 160531650773029) (lf 6862963501421172195358) (lf 1071964470836527172) (lf 160531650773029)) (node (lf 181425459003467) (lf 9372062998708729348180) (lf 181425459003467) (lf 181425459003467)) (node (lf 2105561) (lf 1108016358874857582) (lf 2105561) (lf 2105561)) (node (lf 3375389) (lf 909808495569223700) (lf 3375389) (lf 3375389))) (node (node (lf 7583703087) (lf 8043618178033072422952) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 1157559254048997388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 9076437672385918910476) (lf 7584211023) (lf 7584211023)) (node (lf 3342667) (lf 8781596019677272358938) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1188989886728896521) (lf 3490145) (lf 3355787300) (lf 1188989886728896521)) (node (lf 1482805) (lf 9372080988917983051816) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 1157562552718147598) (lf 14027448465) (lf 14027448465)) (node (lf 1144045712696787118) (lf 8781343810401557757964) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114910844559497) (lf 9297870661063897497616) (lf 7453376409769309945894) (lf 114910844559497)) (node (lf 137451571470490) (lf 9371846805035894243374) (lf 137451571470490) (lf 137451571470490)) (node (lf 16577716439) (lf 137449758998564) (lf 16577716439) (lf 16577716439)) (node (lf 1117028513516011702) (lf 78068144439310) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12550660251) (lf 8043492070646436053020) (lf 108858631045170) (lf 12550660251)) (node (lf 178125984563269) (lf 9372026955618059157562) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 1098986069003108385) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824383) (lf 945837291111481364) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101166882300070) (lf 8855247890182446678046) (lf 1071965570348154950) (lf 101166882300070)) (node (lf 100344827939109294114897932) (lf 141301337702433) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974919) (lf 945830694041714696) (lf 974919) (lf 974919)) (node (lf 3522857) (lf 84669374955546) (lf 3522857) (lf 3522857)))) (node (node (node (lf 111061010333836) (lf 3277173) (lf 1107993268392067108) (lf 111061010333836)) (node (lf 1499191) (lf 8043618180232095678508) (lf 1499191) (lf 1499191)) (node (lf 133055538446547) (lf 1157554856539291668) (lf 133055538446547) (lf 133055538446547)) (node (lf 16443662547) (lf 891789696731267084) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 9371729694952907980816) (lf 1098969576328986662) (lf 46731190542357)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 14564368585) (lf 1157555957258895398) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 891790796242960398) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 103914386137229) (lf 9371729701549977747484) (lf 1126015363751493682) (lf 103914386137229)) (node (lf 117661570236615) (lf 9298239987019668127816) (lf 117661570236615) (lf 117661570236615)) (node (lf 8523603999) (lf 1157540566511796298) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 891794094777778196) (lf 3416479) (lf 3416479))) (node (node (lf 59926403915789) (lf 8043699237328807100446) (lf 1071967769371410506) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 1157536164036034568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 1107960283043086344) (lf 16846282987) (lf 16846282987)) (node (lf 3359035) (lf 84669375004698) (lf 3359035) (lf 3359035)))) (node (node (node (lf 112711552868493) (lf 3375485) (lf 1062964968028782628) (lf 112711552868493)) (node (lf 3825541145) (lf 9150539918246993887276) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785941) (lf 891801247240732698) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028053) (lf 7453376395475658784780) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12215107736) (lf 9372026932528314974224) (lf 1098986069003108394) (lf 12215107736)) (node (lf 17114325179) (lf 9372080995515052818484) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 137449758998570) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372081034555501134042) (lf 891790798524825614) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14966579355) (lf 9298077833243826683932) (lf 9002902928456405270596) (lf 14966579355)) (node (lf 110514274869385) (lf 9298276018015710412876) (lf 110514274869385) (lf 110514274869385)) (node (lf 729169) (lf 141303082745960) (lf 729169) (lf 729169)) (node (lf 3293455) (lf 882786897804951572) (lf 3293455) (lf 3293455))) (node (node (lf 61026049810447) (lf 9150666011339979096094) (lf 9003083080138081812562) (lf 61026049810447)) (node (lf 114912858300615) (lf 88520081686540) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091565) (lf 1071931485487693832) (lf 139104396091565) (lf 139104396091565)) (node (lf 3211591) (lf 7453376403172240179226) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13892837519) (lf 6862891436130552741904) (lf 1107976775717437478) (lf 13892837519)) (node (lf 67624193450035) (lf 8855247898978539700270) (lf 67624193450035) (lf 67624193450035)) (node (lf 1761367) (lf 1125988427864424474) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 9076743917160580661260) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080612379) (lf 6862972505321892069400) (lf 1071972167417741354) (lf 2080612379)) (node (lf 1564849) (lf 8043699252721969889338) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 141303216980018) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 9224443971639603740686) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154452519) (lf 8855211861385427648542) (lf 9076870048736472842308) (lf 3154452519)) (node (lf 13893214411) (lf 9298276023513268551766) (lf 13893214411) (lf 13893214411)) (node (lf 9445732885817342951584) (lf 1157562559563251828) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490077) (lf 8707809040083765051412) (lf 3490077) (lf 3490077))) (node (node (lf 3288670225) (lf 7600959370658021179432) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 1157509776159227918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856700463) (lf 666609714020384780) (lf 62129856700463) (lf 62129856700463)) (node (lf 3227987) (lf 1062934181703385114) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 110512261177481) (lf 3244397) (lf 6979665956) (lf 110512261177481)) (node (lf 64324987412517) (lf 9297942734051098345516) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 88520618491924) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 909804095509135372) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7674638256168252850312) (lf 9371702673355143708688) (lf 9002902911963730853926) (lf 7674638256168252850312)) (node (lf 4094124077) (lf 8855364992568851546158) (lf 4094124077) (lf 4094124077)) (node (lf 8120901719) (lf 141298384650278) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943320) (lf 747675606824828942) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 9371657643955939688476) (lf 1107994367903711282) (lf 1286173)) (node (lf 125907840344261) (lf 7600977402648716738632) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 1157536168196784198) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 1098959680723779604) (lf 2105473) (lf 2105473))) (node (node (lf 101166882300040) (lf 9297978755151535980574) (lf 9076861042636729712710) (lf 101166882300040)) (node (lf 130305886871749) (lf 1157502079175065608) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161865) (lf 7748380183268449107976) (lf 7584161865) (lf 7584161865)) (node (lf 3260715) (lf 1107970178647621658) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42334217707533) (lf 3277175) (lf 1062958370958917668) (lf 42334217707533)) (node (lf 16577405111) (lf 7600977387255553949740) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158293) (lf 1107974028952256532) (lf 64327135158293) (lf 64327135158293)) (node (lf 1126035163149394130) (lf 882782497342373900) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 117108525703317) (lf 7822257235954015617040) (lf 107756703334442) (lf 117108525703317)) (node (lf 4228341807) (lf 8855274923874838855732) (lf 4228341807) (lf 4228341807)) (node (lf 14564270233) (lf 10804936746) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936701104186) (lf 1062927584633176078) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 8117414157133615939724) (lf 9371765730346996776988) (lf 135247849914418) (lf 8117414157133615939724)) (node (lf 1646665) (lf 9372081006510169096264) (lf 1646665) (lf 1646665)) (node (lf 14967070879) (lf 1157559258209747018) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 1062930883167993876) (lf 3547567) (lf 3547567))) (node (node (lf 130304812884109) (lf 8043708244528061857822) (lf 9076861044835752968266) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 1157559253780561928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 7748524298456525225992) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 882790193923768346) (lf 3440961) (lf 3440961)))) (node (node (node (lf 25840603766799) (lf 3506557) (lf 1126015363751493668) (lf 25840603766799)) (node (lf 12416639145) (lf 8855401020266358947884) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771141) (lf 945844442769276954) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905641074869) (lf 8781541968785162420236) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14362787998) (lf 6862891440528599253016) (lf 108858631045162) (lf 14362787998)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 108856349179937) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 7748542316153569624078) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270365) (lf 9150566931048665137180) (lf 8781560013969997512772) (lf 270365)) (node (lf 972891882211819716) (lf 9371927887421373104206) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1827025) (lf 141303753916520) (lf 1827025) (lf 1827025)) (node (lf 3457297) (lf 7453376399873705295892) (lf 3457297) (lf 3457297))) (node (node (lf 855780697969049742) (lf 9372062969021915398174) (lf 1108015258624950376) (lf 855780697969049742)) (node (lf 122609439695047) (lf 909815644810723340) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368016167116) (lf 9076897037348888281096) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3457353) (lf 8781541976481743814682) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1187857) (lf 9371648630159615164432) (lf 945847186716246054) (lf 1187857)) (node (lf 32439015923739) (lf 7896026214343152943150) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748167) (lf 17247387684) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 1098955282677825548) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 9371783742546483036184) (lf 130849266532394) (lf 6107144219)) (node (lf 1548465) (lf 8043708259921224646714) (lf 1548465) (lf 1548465)) (node (lf 9224362949183415074970) (lf 141303753916466) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513899808129212) (lf 693635709294297108) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11678318759) (lf 6641611579735509680158) (lf 909835983359918150) (lf 11678318759)) (node (lf 14698537163) (lf 9298239996915272777818) (lf 14698537163) (lf 14698537163)) (node (lf 16242262244) (lf 7748263089678137262088) (lf 16242262244) (lf 16242262244)) (node (lf 3440927) (lf 1062930883168501780) (lf 3440927) (lf 3440927))) (node (node (lf 11879702697) (lf 8855355982071061905448) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 882794047180668942) (lf 5436465225) (lf 5436465225)) (node (lf 132507192090831) (lf 7748299120674179547148) (lf 132507192090831) (lf 132507192090831)) (node (lf 3424597) (lf 1125984577426096154) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 109962438246537) (lf 3375473) (lf 115454224252964) (lf 109962438246537)) (node (lf 93091568025198314593222676) (lf 7822230229749414133804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033618231379) (lf 882794047583322132) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107185) (lf 1107962482066227212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 679957) (lf 7379472327789397770256) (lf 909818391173873702) (lf 679957)) (node (lf 8389107765) (lf 9150548926545760272430) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 1157533967026012198) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 8781397854696597929998) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85835946946058649289785356) (lf 6862963500321660567580) (lf 1062960569982206002) (lf 85835946946058649289785356)) (node (lf 116561924391109) (lf 8855365006862502707272) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087639) (lf 141300532576326) (lf 6376087639) (lf 6376087639)) (node (lf 1056881) (lf 7305658332095684329492) (lf 1056881) (lf 1056881))) (node (node (lf 163831125213227) (lf 8043618172535514284062) (lf 9224480031222948347974) (lf 163831125213227)) (node (lf 130306155323589) (lf 725164211529007112) (lf 130306155323589) (lf 130306155323589)) (node (lf 7047028777) (lf 882780298319118344) (lf 7047028777) (lf 7047028777)) (node (lf 3457325) (lf 7453232287984164061210) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1207006484530167821) (lf 3473785) (lf 1126008766681628708) (lf 1207006484530167821)) (node (lf 1107989974287311014) (lf 8855355984270085161004) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762089264516544363790356) (lf 141297579229210) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 76972793675788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 116558702772373) (lf 9371783738148436525072) (lf 6979731498) (lf 116558702772373)) (node (lf 4228309023) (lf 9150485879449511854132) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 141300800765994) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 1125977980355887118) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52228882915343) (lf 8855274910680699322396) (lf 1108016358136594482) (lf 52228882915343)) (node (lf 44535120437257) (lf 9371900864724097204300) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587343) (lf 141301337882706) (lf 17114587343) (lf 17114587343)) (node (lf 3293449) (lf 891794094777843732) (lf 3293449) (lf 3293449))) (node (node (lf 1062952877965025420) (lf 9371873817837565493278) (lf 1062964968028962898) (lf 1062952877965025420)) (node (lf 52232104534087) (lf 1157503178955145228) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639371844329504812) (lf 7748542312855034740744) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3547567) (lf 84669375070234) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014782356914191) (lf 3441023) (lf 137447141605412) (lf 1216014782356914191)) (node (lf 12416622745) (lf 9298140892434703007788) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 1062938033081122842) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 7748542315054057996300) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028833030774792) (lf 6420178589958019465240) (lf 1107994367903711274) (lf 10330573028833030774792)) (node (lf 516153) (lf 9371927874227233570870) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 111061479538738) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084797) (lf 8707809036785230168078) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319069) (lf 9372026939125384740892) (lf 8781596042767016542276) (lf 1319069)) (node (lf 1663051) (lf 9298276019115222040654) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 1157560360003092588) (lf 1810641) (lf 1810641)) (node (lf 3424537) (lf 8781541973183208931348) (lf 3424537) (lf 3424537))) (node (node (lf 1071961176664227982) (lf 9371729708147047514152) (lf 9076870070726705397868) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 88520082128908) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298226494919463764140) (lf 7305550241306580729868) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3195211) (lf 909811794104107034) (lf 3195211) (lf 3195211)))) (node (node (node (lf 26939175854089) (lf 6862900443329807499280) (lf 1098969576328544294) (lf 26939175854089)) (node (lf 94905178124558541550665754) (lf 7600896323561772761134) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577667287) (lf 141300800765988) (lf 16577667287) (lf 16577667287)) (node (lf 13798732086666477617206) (lf 9076870017950147264524) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 50031738740763) (lf 9371900836136794882072) (lf 909834881834975282) (lf 50031738740763)) (node (lf 1515681) (lf 8043735281518988918842) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 1157533969039278148) (lf 6241869853) (lf 6241869853)) (node (lf 69827243728991) (lf 7748326146669990330388) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 22542605918217) (lf 8043564129339985739806) (lf 9224281872839343685702) (lf 22542605918217)) (node (lf 59928820162635) (lf 9372081016405773746266) (lf 59928820162635) (lf 59928820162635)) (node (lf 134156258156740) (lf 666607514997129224) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195173) (lf 9076861015148939018260) (lf 3195173) (lf 3195173))) (node (node (lf 16174686381) (lf 8855392010868080934952) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 909815644944941070) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 9076464693983683182604) (lf 140203773485263) (lf 140203773485263)) (node (lf 3359067) (lf 9224443978236673507354) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 40133852274697) (lf 3408225) (lf 945847186716147748) (lf 40133852274697)) (node (lf 3691421747) (lf 9298239969427482083368) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 1157555955648282638) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788374702) (lf 7748326142271943819276) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 79724190736521) (lf 8043492064049366286352) (lf 7748515307749944885286) (lf 79724190736521)) (node (lf 137451705696443) (lf 9371783754641110941742) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577650899) (lf 141303216980004) (lf 16577650899) (lf 16577650899)) (node (lf 140204310192311) (lf 666610817155891214) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12550643867) (lf 6641539521041959993372) (lf 1107993268392067122) (lf 12550643867)) (node (lf 9445588753034933305504) (lf 9371927876426256826426) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369885) (lf 141300398358596) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 882786895388770324) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 89464347826477860678565896) (lf 7527082316872943042590) (lf 9076743949046417866822) (lf 89464347826477860678565896)) (node (lf 59928551710733) (lf 88520082333708) (lf 59928551710733) (lf 59928551710733)) (node (lf 974959) (lf 7748326140072920563720) (lf 974959) (lf 974959)) (node (lf 3211559) (lf 84665751076890) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1269903) (lf 3506545) (lf 945863679390810148) (lf 1269903)) (node (lf 134152768102548) (lf 9371765739143089799212) (lf 134152768102548) (lf 134152768102548)) (node (lf 119861130461395) (lf 1157540562887917588) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153054011597390000) (lf 747674510937079820) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1946361877) (lf 9297933711458680799248) (lf 9076743931454231822374) (lf 1946361877)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 91270270484518) (lf 14564384969) (lf 14564384969)) (node (lf 1153058410180837560) (lf 1071934784022069262) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 86322065875085) (lf 9297933718055750565916) (lf 1071972167417741362) (lf 86322065875085)) (node (lf 5302198343) (lf 9298140907827865796680) (lf 5302198343) (lf 5302198343)) (node (lf 6376054815) (lf 1107994370789785670) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 9076545763175022510100) (lf 3187075) (lf 3187075))) (node (node (lf 24741897609229) (lf 7527172388865490616350) (lf 9076743951245441122378) (lf 24741897609229)) (node (lf 130305886822541) (lf 1157532865501102088) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 1062924286098292744) (lf 16040960235) (lf 16040960235)) (node (lf 3424565) (lf 84665751126042) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13758734477) (lf 3244411) (lf 1107996566926999588) (lf 13758734477)) (node (lf 3825639465) (lf 8855364991469339918380) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530389) (lf 141297579343898) (lf 119311307530389) (lf 119311307530389)) (node (lf 1675407238955171892) (lf 7305793435686459179020) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14429708441) (lf 9371864802941729341456) (lf 891820483057057834) (lf 14429708441)) (node (lf 12819325111) (lf 9150666023434607001652) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 141303216980010) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 9076680867865308987406) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550798350) (lf 7822338307344378200092) (lf 891820485338775620) (lf 86441664369572614550798350)) (node (lf 99135754527527676485861384) (lf 9150666036628746534988) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778321) (lf 1108000967859552338) (lf 778321) (lf 778321)) (node (lf 3293453) (lf 1107966880112853012) (lf 3293453) (lf 3293453))) (node (node (lf 25841409253391) (lf 9150566932148176764958) (lf 8781713144053909782610) (lf 25841409253391)) (node (lf 52232104501263) (lf 141296639705100) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057823949) (lf 9002956938666584981512) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293509) (lf 882790196339834906) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13892722831) (lf 6862873421732043227152) (lf 891803990382428198) (lf 13892722831)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 1157559254988521498) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 8707809035685718540300) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 101715094446217) (lf 9297870665461944008728) (lf 1107996566926999594) (lf 101715094446217)) (node (lf 96718788214909369626001440) (lf 8043681238323460374586) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 17247830066) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 8781713106670514438158) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 160532187643941) (lf 7527046288075924013086) (lf 1107993268392362052) (lf 160532187643941)) (node (lf 181425459019851) (lf 9372081013107238862932) (lf 181425459019851) (lf 181425459019851)) (node (lf 1777825) (lf 1157560360137310318) (lf 1777825) (lf 1777825)) (node (lf 3391773) (lf 9002920916466635718676) (lf 3391773) (lf 3391773))) (node (node (lf 3288703017) (lf 9297996775047603634216) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 1157560353560641548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 5682263784414951669772) (lf 7584210991) (lf 7584210991)) (node (lf 3457357) (lf 9002956948562189631514) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1188989886728962057) (lf 3514795) (lf 108856349114404) (lf 1188989886728962057)) (node (lf 33538661834789) (lf 7527055302971760164908) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 725164212334313492) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 9076491715581447454732) (lf 1974385) (lf 1974385))) (node (node (lf 6493974569610265067656) (lf 6641584550441164013584) (lf 7748524314949199642662) (lf 6493974569610265067656)) (node (lf 137451705688218) (lf 8855355985369596788782) (lf 137451705688218) (lf 137451705688218)) (node (lf 16577650887) (lf 141304022384676) (lf 16577650887) (lf 16577650887)) (node (lf 1144050661371592886) (lf 945833992576598030) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14698143899) (lf 8855148809891132719132) (lf 1062958370958917682) (lf 14698143899)) (node (lf 178126521434181) (lf 9298276008120105762874) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 1157559257807093828) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099733975230) (lf 81370840072212) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96768366002312) (lf 9297969747952281223198) (lf 1098987168515031110) (lf 96768366002312)) (node (lf 114912724082885) (lf 17247830049) (lf 114912724082885) (lf 114912724082885)) (node (lf 974887) (lf 1098953083654012936) (lf 974887) (lf 974887)) (node (lf 3162411) (lf 1062934181702828058) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155085) (lf 3309941) (lf 909835981346619428) (lf 1155085)) (node (lf 65424633258023) (lf 8855274919476792344620) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1098959680723755028) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 909804095509184524) (lf 16846348531) (lf 16846348531))) (node (node (lf 46732801155093) (lf 6862999522521609830416) (lf 1107976775717945382) (lf 46732801155093)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 16711885013) (lf 1157559255793827878) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 909805195020877838) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 121508719730837) (lf 6862999529118679597084) (lf 129749620686898) (lf 121508719730837)) (node (lf 13826064583) (lf 9372026963314640552008) (lf 13826064583) (lf 13826064583)) (node (lf 14967070935) (lf 141300801011786) (lf 14967070935) (lf 14967070935)) (node (lf 3449251) (lf 909808493555695636) (lf 3449251) (lf 3449251))) (node (node (lf 90673421238059478307651596) (lf 8855355976573503766558) (lf 1098989367538286666) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 88519813693448) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 7748515291257270468616) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 1062934181702877210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552966797) (lf 3391869) (lf 1071972167417741348) (lf 112711552966797)) (node (lf 8120639529) (lf 9298113870836938735660) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 1157533966220705818) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 7748524300655548481548) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14362591384) (lf 9372062961325334003728) (lf 1107993268392067114) (lf 14362591384)) (node (lf 12819292335) (lf 8043618185729653817398) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961242) (lf 141304022384682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501134010) (lf 9002902898769591320590) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8191210140627843104910) (lf 9371864809538799108124) (lf 9076689904751377694788) (lf 8191210140627843104910)) (node (lf 114912455614601) (lf 9372062994310682837068) (lf 114912455614601) (lf 114912455614601)) (node (lf 106390194915959185433296928) (lf 130852689133672) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375377) (lf 9002893894868871446548) (lf 3375377) (lf 3375377))) (node (node (lf 131403519221927) (lf 9298239963929923944478) (lf 9076870056433054236754) (lf 131403519221927)) (node (lf 131405666967755) (lf 882794047046451212) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057627309) (lf 1107960283043528712) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375433) (lf 7748524308352129875994) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13892968591) (lf 7379400270195359711248) (lf 882796790993535014) (lf 13892968591)) (node (lf 34638576050203) (lf 9371756733043346669614) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470535) (lf 1157562553523453978) (lf 52232641470535) (lf 52232641470535)) (node (lf 69827109511255) (lf 9224317869750525509644) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 9371765728147973521432) (lf 1098993765584617514) (lf 32437673631771)) (node (lf 1564833) (lf 8855355991966666555450) (lf 1564833) (lf 1564833)) (node (lf 8191345281055680184474) (lf 134151224066098) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 9076897040647423164430) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1324087980348211239) (lf 9150359766565317345310) (lf 9076897070334237114436) (lf 1324087980348211239)) (node (lf 129207314784459) (lf 9372062999808240975958) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925349) (lf 1157562559697469558) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 8781596016378737475604) (lf 3522845) (lf 3522845))) (node (node (lf 7583703081) (lf 9150485872852442087464) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 1157516373229092878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 7231790286609372577804) (lf 8523735119) (lf 8523735119)) (node (lf 3277139) (lf 1071941381092343834) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 110512261243017) (lf 3309933) (lf 135247849406500) (lf 110512261243017)) (node (lf 64324987412501) (lf 9371729710346070769708) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 141297176625172) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 945832893064970252) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252833928) (lf 6420241635954756255760) (lf 9076689888258703278118) (lf 7674638256168252833928)) (node (lf 4094124061) (lf 9298086850338686091310) (lf 4094124061) (lf 4094124061)) (node (lf 5973401625) (lf 1157532867514368038) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943288) (lf 7305658328797149446158) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944730714125) (lf 6641584557038233780252) (lf 1126008766681628722) (lf 15944730714125)) (node (lf 125908377215173) (lf 8855355999663247949896) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353229) (lf 945864784204152902) (lf 16980353229) (lf 16980353229)) (node (lf 1056895) (lf 1107966880112738324) (lf 1056895) (lf 1056895))) (node (node (lf 32438747504683) (lf 9371765731446508404766) (lf 9003083073541012045894) (lf 32438747504683)) (node (lf 112713566560397) (lf 725157614459142152) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161833) (lf 74770146476040) (lf 7584161833) (lf 7584161833)) (node (lf 3309867) (lf 1125984577425539098) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217805837) (lf 3408249) (lf 1071965570347876388) (lf 42334217805837)) (node (lf 12819292327) (lf 7822338316140471222316) (lf 12819292327) (lf 12819292327)) (node (lf 64327403610181) (lf 1157560354097512468) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 891789696731332620) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 8043618164838932889616) (lf 108856349179946) (lf 117110136316053)) (node (lf 4228341791) (lf 9150422829054728552500) (lf 4228341791) (lf 4228341791)) (node (lf 16711884953) (lf 17247387690) (lf 16711884953) (lf 16711884953)) (node (lf 1702428837122097210) (lf 1071934784022134798) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 8117414157133615890572) (lf 7527109337371195686940) (lf 137447141605426) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 8855365009061525962828) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038159) (lf 1157560357721391178) (lf 14967038159) (lf 14967038159)) (node (lf 3383707) (lf 1098959680723828756) (lf 3383707) (lf 3383707))) (node (node (lf 103365905588364) (lf 8855364983772758523934) (lf 9076870052035007725642) (lf 103365905588364)) (node (lf 1695823) (lf 1107974028146950152) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 891787499989942280) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 891797393312727066) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43432789811215) (lf 3539325) (lf 129749620686884) (lf 43432789811215)) (node (lf 12416639129) (lf 9298122878036193493036) (lf 12416639129) (lf 12416639129)) (node (lf 119311307415701) (lf 1157540563290570778) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 9002902897670079692812) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 7822122132363240767512) (lf 1062958370958917674) (lf 1253401)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439131) (lf 108862456250418) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372076526007534436538) (lf 909805197034340366) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270361) (lf 9298140883638609985564) (lf 9076707919149887209540) (lf 270361)) (node (lf 7969930299079227113608) (lf 9150666037728258162766) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105567) (lf 141304022384744) (lf 2105567) (lf 2105567)) (node (lf 3490065) (lf 7748524305053594992660) (lf 3490065) (lf 3490065))) (node (node (lf 1071961176731410598) (lf 9372080983420424912926) (lf 1099009158747635816) (lf 1071961176731410598)) (node (lf 131405532717255) (lf 1157536164304470028) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 639588115316588556) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490121) (lf 9076689881661633511450) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 91266444836902) (lf 9346855575561)) (node (lf 67623924949035) (lf 8855256906177794457646) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384979) (lf 107762944606244) (lf 14564384979) (lf 14564384979)) (node (lf 66528440148023) (lf 1107962482066784268) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738724379) (lf 7527172385566955733016) (lf 134148204068906) (lf 50031738724379)) (node (lf 1548449) (lf 8855364999165921312826) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 137449758998578) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 693635709831168020) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12215189671) (lf 6862972508620426952734) (lf 8781560015069509140550) (lf 12215189671)) (node (lf 15772278987) (lf 9372026973210245202010) (lf 15772278987) (lf 15772278987)) (node (lf 16443613413) (lf 639585917232857096) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1071938082557460500) (lf 3490079) (lf 3490079))) (node (node (lf 11879702673) (lf 9371864816135868874792) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 891790796242821134) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 666609717644263436) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473749) (lf 8781713113267584204826) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 109962438312073) (lf 3408241) (lf 6979731492) (lf 109962438312073)) (node (lf 134702859460757) (lf 7896017206044386557996) (lf 134702859460757) (lf 134702859460757)) (node (lf 1522266157846528083) (lf 1157533965818052628) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507191877809) (lf 747674506776330252) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 417819) (lf 7527046280379342618640) (lf 945847188192903206) (lf 417819)) (node (lf 4094009373) (lf 9371909855430677545006) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1157536166049300518) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 891790796242894862) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127537679366701088780) (lf 7379472334386467536924) (lf 1071967769371164722) (lf 85837127537679366701088780)) (node (lf 125358017413317) (lf 9150512912042392404040) (lf 125358017413317) (lf 125358017413317)) (node (lf 6376087631) (lf 1157554859894734918) (lf 6376087631) (lf 6376087631)) (node (lf 2105599) (lf 7453232284685629177876) (lf 2105599) (lf 2105599))) (node (node (lf 163831125229611) (lf 8855274911780210950174) (lf 945866979402203210) (lf 163831125229611)) (node (lf 114912724033677) (lf 1157509775756574728) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 891787497708077064) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506477) (lf 7748380193164053757978) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11611021453) (lf 3506553) (lf 945866977925742628) (lf 11611021453)) (node (lf 3825655861) (lf 9150503889449974857772) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 747686059164614682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1062926485121548300) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519273109) (lf 7527172381168909221904) (lf 129749620244522) (lf 954862087519273109)) (node (lf 8523341879) (lf 8855355988668131672116) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905995) (lf 141301337702442) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204713140443) (lf 7305793436785970806798) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52231030431771) (lf 9150422815860589019164) (lf 1108019656671526962) (lf 52231030431771)) (node (lf 57729259970569) (lf 8855419052257054507084) (lf 57729259970569) (lf 57729259970569)) (node (lf 14966972575) (lf 1157554860700041298) (lf 14966972575) (lf 14966972575)) (node (lf 3326217) (lf 909808493555761172) (lf 3326217) (lf 3326217))) (node (node (lf 129754989961356) (lf 8043735266125826129950) (lf 1071972167417921618) (lf 129754989961356)) (node (lf 61028197556295) (lf 1157506477490077708) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441399271468) (lf 9076707886164538376200) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3178821) (lf 1062934181702942746) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1216014783430656015) (lf 3506559) (lf 1108015258624950308) (lf 1216014783430656015)) (node (lf 16711622837) (lf 9371927868729675431980) (lf 16711622837) (lf 16711622837)) (node (lf 134704470204565) (lf 1157554856941944858) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 8707773006888699510796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84628054252200188107194376) (lf 6862900447727854010392) (lf 1126008766681628714) (lf 84628054252200188107194376)) (node (lf 516145) (lf 9150666024534118629430) (lf 516145) (lf 516145)) (node (lf 122610245066907) (lf 141300800766002) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732019293) (lf 8781596013080202592270) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319065) (lf 9372062967922403770396) (lf 9002956971651933814852) (lf 1319065)) (node (lf 50033081294923) (lf 9372062995410194464846) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 1157562559026380908) (lf 2105565) (lf 2105565)) (node (lf 3473689) (lf 9002902902068126203924) (lf 3473689) (lf 3473689))) (node (node (lf 3288719405) (lf 7379508369780556333096) (lf 9076897093423981297774) (lf 3288719405)) (node (lf 131406606491847) (lf 141296640262156) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007367613317292) (lf 7748272099076415275020) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3244363) (lf 9076707896060143026202) (lf 3244363) (lf 3244363)))) (node (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 1107976775717503014) (lf 44531361898505)) (node (lf 94905178124558541550600218) (lf 8043618181331607306286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976631495) (lf 141301337702436) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672215) (lf 9076897039547911536652) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6107389979) (lf 9372026936926361485336) (lf 945863679390810162) (lf 6107389979)) (node (lf 2105529) (lf 9150548933142830039098) (lf 2105529) (lf 2105529)) (node (lf 8389369941) (lf 1157536168062566468) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663455) (lf 693635713455046676) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 57727112241189) (lf 8855220868584682405918) (lf 945864780378947654) (lf 57727112241189)) (node (lf 51132458688581) (lf 9298276037806919712880) (lf 51132458688581) (lf 51132458688581)) (node (lf 909417) (lf 9002677715489687502856) (lf 909417) (lf 909417)) (node (lf 3227941) (lf 9076870022348193775636) (lf 3227941) (lf 3227941))) (node (node (lf 11879653521) (lf 9371900844932887904296) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1157536164438687758) (lf 5436448785) (lf 5436448785)) (node (lf 140203773485231) (lf 693631310845132812) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391835) (lf 9076897047244492931098) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 40134926016521) (lf 3440993) (lf 91266444738596) (lf 40134926016521)) (node (lf 3959857203) (lf 9372026945722454507560) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 1157559254183215118) (lf 14027448521) (lf 14027448521)) (node (lf 1080995317913600174) (lf 693631315408535564) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 97316510998665) (lf 8855148803294062952464) (lf 882796793409601574) (lf 97316510998665)) (node (lf 1126004373065261210) (lf 7600959373956556062766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068487) (lf 141303619682340) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371822294) (lf 9002677718788222386190) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 14698127515) (lf 6862900449926877265948) (lf 909835981346619442) (lf 14698127515)) (node (lf 1613893) (lf 9150666026733141884986) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 1157554859760517188) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889967) (lf 891794094777729044) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 97318121824393) (lf 7600869293167915466782) (lf 9224317901636362715206) (lf 97318121824393)) (node (lf 59928551661581) (lf 88521021857818) (lf 59928551661581) (lf 59928551661581)) (node (lf 909383) (lf 74770146426888) (lf 909383) (lf 909383)) (node (lf 3424553) (lf 891797393312612378) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1663119) (lf 3539313) (lf 107759119400996) (lf 1663119)) (node (lf 134153036538004) (lf 7527109346167288709164) (lf 134153036538004) (lf 134153036538004)) (node (lf 133055269994707) (lf 88520618999828) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577896691) (lf 9076545758776975998988) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 9371720687753653223440) (lf 9224317884044176670758) (lf 5704687637)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 141298385092646) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1107963581577904142) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 9371720694350722990108) (lf 1098993765584617522) (lf 103914386186389)) (node (lf 1468220762757857351) (lf 9371927884122838220872) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 1157560357452955718) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 81367216242708) (lf 3252619) (lf 3252619))) (node (node (lf 59926403964965) (lf 7600959365160463040542) (lf 9224317903835385970762) (lf 59926403964965)) (node (lf 130306960629901) (lf 891801246032773128) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846266603) (lf 1071931485487251464) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 891797393312661530) (lf 3424567) (lf 3424567)))) (node (node (node (lf 95118293082253) (lf 3277179) (lf 1126010965704917028) (lf 95118293082253)) (node (lf 3825639449) (lf 9298086849239174463532) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 882794047985975322) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 7748515293456293724172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429905049) (lf 8855391997673941401616) (lf 945863679390810154) (lf 14429905049)) (node (lf 12819325103) (lf 9372026952319524274228) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 141303619682346) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578660539) (lf 7453376396575170412558) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551960982613844549646) (lf 8043699236229295472668) (lf 8707755023276515573828) (lf 10551960982613844549646)) (node (lf 114912455614661) (lf 9298239989218691383372) (lf 114912455614661) (lf 114912455614661)) (node (lf 761945) (lf 1157560358258262098) (lf 761945) (lf 761945)) (node (lf 3326221) (lf 7305793440084505690132) (lf 3326221) (lf 3326221))) (node (node (lf 61026049810471) (lf 9298140884738121613342) (lf 9003074072938827055186) (lf 61026049810471)) (node (lf 61028197523471) (lf 88520081621004) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 9076743914961557405704) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342661) (lf 8781532969282489057306) (lf 3342661) (lf 3342661)))) (node (node (node (lf 113811198713999) (lf 9371630615761105649680) (lf 945847186716180518) (lf 113811198713999)) (node (lf 67624059232299) (lf 9372062976718496792620) (lf 67624059232299) (lf 67624059232299)) (node (lf 9003002017000365523092) (lf 1107974029354909722) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040562678857908) (lf 8781596011980690964492) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7969822190145161560200) (lf 9371702677753190219800) (lf 115455700910122) (lf 7969822190145161560200)) (node (lf 1564861) (lf 9298059835337991585850) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 129753177489458) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 9076861011850404134926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 160532187676709) (lf 7600833264370896437278) (lf 1126007667170279492) (lf 160532187676709)) (node (lf 120410416455883) (lf 9298239994716249522262) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105553) (lf 1157562559160598638) (lf 2105553) (lf 2105553)) (node (lf 3440925) (lf 9076707892761608142868) (lf 3440925) (lf 3440925))) (node (node (lf 3288702993) (lf 9371783751342576058408) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 1157562552583929868) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 69826572574799) (lf 666609713080860684) (lf 69826572574799) (lf 69826572574799)) (node (lf 3490125) (lf 9076743924857162055706) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 92919001391241) (lf 3539297) (lf 111055640805412) (lf 92919001391241)) (node (lf 64325524299827) (lf 7600842279266732589100) (lf 64325524299827) (lf 64325524299827)) (node (lf 16174948557) (lf 88520618442772) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 747674506507878412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7674566190327676371080) (lf 7527028265980833103888) (lf 891803992664358950) (lf 7674566190327676371080)) (node (lf 1548349) (lf 9371864819434403758126) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 91262820859937) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 78072305188878) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 120409073901723) (lf 9150296715071022415900) (lf 1071965570347876402) (lf 120409073901723)) (node (lf 178126521466949) (lf 9372062984415078187066) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 1157560357318737988) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 1062930883167944724) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101166412513416) (lf 8043600158137004769310) (lf 1107994367903989830) (lf 101166412513416)) (node (lf 130306155323595) (lf 141303082745889) (lf 130306155323595) (lf 130306155323595)) (node (lf 581671) (lf 1107960283042971656) (lf 581671) (lf 581671)) (node (lf 3195179) (lf 1071941381091786778) (lf 3195179) (lf 3195179)))) (node (node (node (lf 24740957921293) (lf 3342709) (lf 945864778902454308) (lf 24740957921293)) (node (lf 11437512784544570728486) (lf 9297996777246626889772) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135158341) (lf 1098966829697499156) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 945832893065019404) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 9371765723749927010320) (lf 1125991174495862822) (lf 46732801187861)) (node (lf 9298010295745849426076) (lf 7527109350565335220276) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564368537) (lf 1157560355305472038) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 945833992576712718) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117288054694580748428) (lf 7822230220953321111580) (lf 130849266532402) (lf 8117288054694580748428)) (node (lf 14362935495) (lf 9298276015816687157320) (lf 14362935495) (lf 14362935495)) (node (lf 14967070927) (lf 1157554860163170378) (lf 14967070927) (lf 14967070927)) (node (lf 3482023) (lf 945837291111530516) (lf 3482023) (lf 3482023))) (node (node (lf 90673421238059478307602444) (lf 9298077834343338311710) (lf 1107996566927245386) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 141296371826696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250187) (lf 882780300735184904) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 1071941381091835930) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 1098993765584617508) (lf 918828892453732493)) (node (lf 8120639513) (lf 9371900847131911159852) (lf 8120639513) (lf 8120639513)) (node (lf 117112149942421) (lf 909815645750247450) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641205973) (lf 891789699013197836) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117659959279768) (lf 9372080975723843518480) (lf 909835981346619434) (lf 117659959279768)) (node (lf 12819292319) (lf 9297996782744185028662) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 107762944606258) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501002938) (lf 9076689875064563744782) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1318945) (lf 9371873816738053865500) (lf 9224263857341322543172) (lf 1318945)) (node (lf 119310502125705) (lf 9372081008709192351820) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827037) (lf 141303216980072) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 9076680871163843870740) (lf 3408145) (lf 3408145))) (node (node (lf 131404458746023) (lf 9372026940224896368670) (lf 9224444009022999085138) (lf 131404458746023)) (node (lf 131405666967751) (lf 1157532865769537548) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590605) (lf 1125974681821446152) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408201) (lf 891797395594592282) (lf 3408201) (lf 3408201)))) (node (node (node (lf 113811198828687) (lf 7822122127965194256400) (lf 891803990382493734) (lf 113811198828687)) (node (lf 67624193450027) (lf 7379517380278345973806) (lf 67624193450027) (lf 67624193450027)) (node (lf 65427317907539) (lf 17247322148) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 1062926485121990668) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 8043618169236979400728) (lf 1108000964973576234) (lf 50029859676187)) (node (lf 2105535) (lf 9298077849736501100602) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675162) (lf 141303619682354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 9224480000436622770190) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100617059377319) (lf 9297933719155262193694) (lf 9224480030123436720196) (lf 100617059377319)) (node (lf 14698520779) (lf 9372081014206750490710) (lf 14698520779) (lf 14698520779)) (node (lf 1990885) (lf 630578717978099720) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 9002956945263654748180) (lf 3359007) (lf 3359007))) (node (node (lf 7583703057) (lf 9371846801737359360040) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 141296773971982) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7305577262904345001996) (lf 8523735087) (lf 8523735087)) (node (lf 3293523) (lf 1098962979259219994) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 92369178460297) (lf 3342701) (lf 108856349179940) (lf 92369178460297)) (node (lf 64325524299813) (lf 6862999537914772619308) (lf 64325524299813) (lf 64325524299813)) (node (lf 8855378520966094717072) (lf 141297176690708) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279994892218925104) (lf 76972793561100) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 221205) (lf 6641602564839673528336) (lf 9224263840848648126502) (lf 221205)) (node (lf 8389107771) (lf 9371873826633658515502) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 891803990382395425) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 7748380186566983991310) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069845) (lf 7822176177757792567324) (lf 945866977925742642) (lf 51129237069845)) (node (lf 125908377247941) (lf 9298077857433082495048) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832738461) (lf 1157540566243360838) (lf 14832738461) (lf 14832738461)) (node (lf 1056893) (lf 747678904822841364) (lf 1056893) (lf 1056893))) (node (node (lf 1342104577880981547) (lf 7527109338470707314718) (lf 9076870049835984470086) (lf 1342104577880981547)) (node (lf 130306960629963) (lf 725160912994074632) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121032777) (lf 945830694041763848) (lf 8121032777) (lf 8121032777)) (node (lf 3326251) (lf 747682203894595610) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1206988891270283277) (lf 3424633) (lf 1098987168514752548) (lf 1206988891270283277)) (node (lf 16577454263) (lf 7896125292435443646508) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045637) (lf 1157562553120800788) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 909804095509250060) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117110136348821) (lf 8855274904083629555728) (lf 111055640870954) (lf 117110136348821)) (node (lf 8523341883) (lf 9371783757939645825076) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 141300398063658) (lf 1794139) (lf 1794139)) (node (lf 1702429936633724986) (lf 1098956382189010958) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1302559) (lf 7600896313666168111132) (lf 1071986461069115442) (lf 1302559)) (node (lf 40136939708425) (lf 9298086866831360507980) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587351) (lf 1157562556744679498) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 1107966880112787476) (lf 3211529) (lf 3211529))) (node (node (lf 129754989985965) (lf 9150512888952648220702) (lf 9076897073632771997770) (lf 129754989985965)) (node (lf 44535523139655) (lf 1157560353292206088) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722466349) (lf 9076689871766028861448) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506497) (lf 909811792090644506) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863553039) (lf 3359103) (lf 130849266532388) (lf 43433863553039)) (node (lf 16711622839) (lf 9371909854331165917228) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771093) (lf 88521021653018) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 9076689873965052117004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48932092846101) (lf 8043483061248158040088) (lf 1071965570347876394) (lf 48932092846101)) (node (lf 17114325151) (lf 9371873831031705026614) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 108860308766770) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 8781559984283183562766) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 9371927859933582409756) (lf 945863680867319876) (lf 270353)) (node (lf 972891882211819656) (lf 9298239990318203011150) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1826977) (lf 1157555961956515948) (lf 1826977) (lf 1826977)) (node (lf 3522833) (lf 891794097059708948) (lf 3522833) (lf 3522833))) (node (node (lf 1071953480082833550) (lf 8043564134837543878696) (lf 1108016358136594536) (lf 1071953480082833550)) (node (lf 113813078204559) (lf 945844441829752844) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855504637150434525356) (lf 639588115719241740) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539273) (lf 9224263834251578359834) (lf 3539273) (lf 3539273)))) (node (node (node (lf 26939175854093) (lf 6420178585559972954128) (lf 1062940778772709414) (lf 26939175854093)) (node (lf 67623924949019) (lf 9150404811357684154414) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415303) (lf 141300398063652) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 1125976880844701708) (lf 8523800663) (lf 8523800663))) (node (node (lf 3959676955) (lf 7822338305145354944536) (lf 135247849914410) (lf 3959676955)) (node (lf 2105533) (lf 9298086856935755857978) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 141304022384690) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 7231817312605183361044) (lf 2089087) (lf 2089087))) (node (node (lf 12215238823) (lf 7379481342685233922078) (lf 9002920943954426413126) (lf 12215238823)) (node (lf 1053962173398221003) (lf 9298276025712291807322) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906676933) (lf 666607514057605128) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 1098959680724336660) (lf 3522847) (lf 3522847))) (node (node (lf 16174686383) (lf 8855364989270316662824) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 891790800202547214) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735727) (lf 8707529812508821061644) (lf 140203907735727) (lf 140203907735727)) (node (lf 3490133) (lf 9076861018447473901594) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1171597) (lf 3441009) (lf 129749620244516) (lf 1171597)) (node (lf 103366442524820) (lf 9150395803058917769260) (lf 103366442524820) (lf 103366442524820)) (node (lf 120410953392339) (lf 1157536164841340948) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837104) (lf 747674507313201164) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 679963) (lf 7822194185559232315408) (lf 8707809049979369701414) (lf 679963)) (node (lf 8389107757) (lf 8855419035764380090414) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 945847186716147745) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410315284696) (lf 945833992576647182) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 85837127663781805736280084) (lf 7527046286976412385308) (lf 1107996566926999602) (lf 85837127663781805736280084)) (node (lf 125358554284229) (lf 9371873840927309676616) (lf 125358554284229) (lf 125358554284229)) (node (lf 8523604059) (lf 1157555959406379078) (lf 8523604059) (lf 8523604059)) (node (lf 2105597) (lf 7748380189865518874644) (lf 2105597) (lf 2105597))) (node (node (lf 1417261) (lf 9150422816960100646942) (lf 8707809069770579001418) (lf 1417261)) (node (lf 130306155323533) (lf 88519813185544) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642281) (lf 909801896485994504) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 747682207518474266) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13758505101) (lf 3539321) (lf 111057654333476) (lf 13758505101)) (node (lf 3825655849) (lf 9298077842039919706156) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 88521021145114) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1675407239156768852) (lf 1071933684510507020) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 116560313385109) (lf 7600959357463881646096) (lf 130849266090026) (lf 116560313385109)) (node (lf 4228243487) (lf 9150503893848021368884) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195859) (lf 10805379114) (lf 67626341195859) (lf 67626341195859)) (node (lf 139105067163867) (lf 7748515294555805351950) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10551816850933027127310) (lf 9297996768450533867548) (lf 1126035154961088562) (lf 10551816850933027127310)) (node (lf 99135754527527676485877828) (lf 9150566957436944203852) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114587295) (lf 1157555960211685458) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 945837291111596052) (lf 3178765) (lf 3178765))) (node (node (lf 1062952877965025420) (lf 9298113863140357341214) (lf 1098993765584797778) (lf 1062952877965025420)) (node (lf 43435743043599) (lf 725164211797442572) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 945830695518486536) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195205) (lf 1071941381091901466) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1216014783430770703) (lf 3539327) (lf 1108016358136594468) (lf 1216014783430770703)) (node (lf 12416524441) (lf 9150666019036560490540) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 1071945232335880218) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618513076) (lf 8781559983183671934988) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268876937) (lf 7600770210677578252312) (lf 945866977925742634) (lf 10268876937)) (node (lf 1056831) (lf 9372026953419035902006) (lf 1056831) (lf 1056831)) (node (lf 138003676356811) (lf 115459526115378) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727732019261) (lf 9076743918260092289038) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 9372080982320913285148) (lf 9076743947946906239044) (lf 1319057)) (node (lf 1486237360290627659) (lf 9372081009808703979598) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1810593) (lf 1157559260625666158) (lf 1810593) (lf 1810593)) (node (lf 3490073) (lf 9076689878363098628116) (lf 3490073) (lf 3490073))) (node (node (lf 3288719401) (lf 7527082322370501181480) (lf 9224480056511715786868) (lf 3288719401)) (node (lf 122609439662223) (lf 1157554856002420748) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 8707502790911056789516) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 945840591123136538) (lf 3260747) (lf 3260747)))) (node (node (node (lf 82209907429036952849072140) (lf 7600770206279531741200) (lf 1125991174495420454) (lf 82209907429036952849072140)) (node (lf 138001394393243) (lf 8855274920576303972398) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967038163) (lf 10805379108) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672183) (lf 9224479999337111142412) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671595675) (lf 9372062965723380514840) (lf 107759119401010) (lf 10671595675)) (node (lf 1450145) (lf 8855419042361449857082) (lf 1450145) (lf 1450145)) (node (lf 6241820701) (lf 945863679390810145) (lf 6241820701) (lf 6241820701)) (node (lf 69827243663423) (lf 8707556838504631844884) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727112241161) (lf 9150368773764572102686) (lf 8707809067571555745862) (lf 57727112241161)) (node (lf 59928551710789) (lf 9372063014101892137072) (lf 59928551710789) (lf 59928551710789)) (node (lf 974953) (lf 9076464691784659927048) (lf 974953) (lf 974953)) (node (lf 3260709) (lf 9076897043945958047764) (lf 3260709) (lf 3260709))) (node (node (lf 16174686377) (lf 9298140890235679752232) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 88520216346638) (lf 7583965257) (lf 7583965257)) (node (lf 131407411798191) (lf 693631311247785996) (lf 131407411798191) (lf 131407411798191)) (node (lf 3539291) (lf 9224480007033692536858) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p31666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141415092ad0e561d94426811f0dca03a42768adb09924ac62658d2aa55b1c743908ae1049e05543ac80d8a5534a9c0518c870b621c743908ae10e462b7c38f8ae30e26159c1818301255224cc0a9850505424a9437382e3049a093c426885313c223b43958731103a1dac30b812307fe100c0168ad3115e005404a52a9a54e028c391871f14f2174c2ea8c870b621c743908ae115be1c4c954869b106a20dc41e872b0e5a1cc4426881f0ebe4ab4476815501ba000495088af255f07bc2018616a55b1c7c38e8ae30e2602cc0588ad9155a13f4955c29b0dcd4aa6127824911da02c455652a795a21c8c38f8a790ba6175438e855d06060bdc95392a91266013409a52a9990e16c438e872115c21c8c56f871f15c61c4c2b1830305fa141415086e7254a2134171824d049e1cac4f088ed103a039c30b801507fe2b4a953c71d0e422b8438f8ae30ac6157431a863708c62b62952c2a10a0a1a6c37388352547213c42652a18ace0c0c180804b01294a7e187929d8f8e48a40b3522f8f021f1640087c48f071e0c917830e95a31c8c38f8a790baa1c743908ae115c60bf417b82ef253a15cc318924f155a18e49478ad0a53b18ac2b9529b9072214294cc7330ec1321e38e872115c21c8c2c88ade94f31c743908ae10e462b7c18082fd05de16946438a790b3e27840c581772513007c0ec4a79990e16a42d28a791a9d321e2b687210ae21c7c2d39289190e19742d4871d15c21c8c56f85670aba155418082f7036a17741d5926d089a2b4c275859d15b64a4e6aa8d2d098a34ea946cce5198209d46aa4ad1850a2b42944c71d0e422b8438f8ae325124a6455686390ada15c432f86890b4a4a32944c5a90ae215b439187210e3e159c2ae830105ee06d42ee83ab2512117432e5289a5264a2294cc5a90b4a15c42b687210e3e4a6432e92931abe29e600f8a78a533169c2d4871f0e3a2b8c2ae855505ee0bbc05b893300420a242788ad115b64a5e07a92958d5a31b2949c71d0e422b8438f8ae305fa0bdc948c63904422ab2947cd6b198e09d46774c878e3a1c84570871f15c60bf417b8229155a18e46438c31042233ba946cd690b0a357a945ccc317be06946414a798e3a1c8c56f85670aaa0c0417785df03b20fa453c85eb15ad4a266638be30e3a0c0417b8c87036a069451252879a520ef46b352858e461c7c2d285d2a5071c8c38e85ab0c05484e1c09212a5030e040d28075113949fe2418330a4fb08640b3527b8e3a14ec2b542c98a1a041c099410b8592042c0a64293a4f60a5c1498924a4f7246c14f893e8a371c64249851b0a9949e692d8122a4bf155438e925ea4ef0bbc2aa814ca4eb15343828857100549ce4d384eca4e307c40dd526f8956118a934c4070a5e49a4930856b06ce2f3e25583208c4b1c8c2088624979b2f345e78304a4db0c4428783aaa4d71c8c31252698a0e1424190526786ce0f92932c7b105c9498620392610ad5269e21284270c6213c24bbc9a700ae01544bb49a7934e014c5435257a4ae0b92931c6270d1149861a483e4a4bf0f941f585ad0c094976399880ea4b715343b2884f1009124627a84908f33213c3cc44918a36124292cc15b0a2e013409944918922106c2a6843b100a213c3f8480b8e62202c2a647e7901a1f9a92bc7af10af216442b4c7789621a8a63acc7718ea0c1292ac55906b1494e24c843e97872f145e18304991707e415281b48f4b322c64683048437048c10d876710721e92928c62d0ae5493e1528220a49b0c441ac524b8b4e15ca924c7310f6d305665a8cb30609304e6098c150609483e1b0920f0335491e1df91428e931d2442187daa48b2004424523f854248fa921c7070d1d1eae42c87aaa48316ac2b947058e2a1c1291fc7170a0a0b9409187b1247b213c3b2523b8e36185491cc2e51042208c3da5237889e10a2422c831108948d62a687fb10b2200a919c78d102321044085231a41e0d8a90ec56706060c0402580908f2318bc90e47278e4e1e423cbc0df01751ca63948796a45f1ca43e3522d86ca4886907819ca3d347a4316921d244148ae4218748a3db120c06951e9a45647b42d5871f0e3a48b4365863123d148b6915922d09c647a2916c2ef23da16ac38f871d0aba155417b84ed0c620a0c366522b8b1a33ca3eec8310fb948869108c55013a3382910c0a1244147b68f6858918c2027c69f52298e521e0a90fc7230e3e487a913c1a7244b059c911c7790f191fa63de87e8a443027c62247ef90021fba3f6c8190fd9487e1c985d2a3d302848f451ed8c6247b290ec7210e3a47f23bcc8410ef1486e630809d19d54866420873ea42f1c8438f84510cb91e8e40c87a28cf319e455451ffa41a0d92509c7230e3e47fc509521586fe484e1b19211a4060c2a907c795241b20043f0520b990e05f46a852098b06353a8f6c5890b1e47b49008d1ea40f0dfc902c363061e480e3ec87bd90821ef2900c7210e3a120434351ff8e461c7c2db85b9154947f624286869427284c2d98a10a3f7045401d51f9834e32128fbc37f061d1f2e42187ca8f231e440cd51f590621e428f9cc611a62131c69f51f18ae247be241842aa3db16342c48d64a3d716dc2dc8b728f0b210c3c251e9813a3152651cd3f038e328a8f3c0a123cb08e465151e387fe07b42d08614a3c30c0417e816f0315) (ReplayFast.packedGroup 6 0x2d249564ba58e461c7c2ec89b1016a2b0401e801893df011c39187210e3e1c742b385630aba155418082fd25820d545d28b8f165a2cc45d485750ba6169c2d485710326485c4f784eb0b3e4a4c5934ba98ac6159c1aa8ba906020bf40c98bb0971f278419e8b8e98fb347469e84711ab52e9696085630ace0d5439187210e3a0c0417e8ba519f6341419c8b2d1662167c639c19313dd2ea6391871f0e3a2ccc2d98b2c96931c8c38f871d16922ea45c0416198fa31cc0b08cd098fb34040b080a118f934060508d0082c30584917830ca583011c2b3856306b24adc5568bb1257b1c7c38e92bd0b6616dc95fca2514d14af6391871f0e3a2e045128b489763159c2b183590e461c8438e8bb11a962dfc59692b98b46281a95bc7230e3e159c2aa830105ee17642ba85d3250a16a40da92b5865a007c1f44bb18ace158c1ac87210e3a352c6838bb1067a4a8459852b39ab64a9e687837f1a694a862cf89eea47f1c8438f80b301621982643c71f0e3a1c845c187231702159c2b18359166616740028bae975316dc5344b498e461c745a44b8f866e346a5a6c24f25492d262d985b914c524ce22e8932963329041854ad7861e2906917816493eb1ccc3ab45dd80062eba023c047144a011c38e8721169a1c7c5a7872316920c0417e8a410b6a352c2ce859f163227d40c9800100264a2c391871d1692231420180470e3e2d3c52085b5171e0a7c0f48713005a2b5c041802300421d3c2ee872b109a1b825a1c7210e3e158c2ae865f0cc218ac2304b3b804204c259cc56706060c04476804e8437054c10d4af1845a22ba570cd3b0142339256fcce5013a316256dc4930d352b662cf8d50808f011c5604ad380ea00946034ac18e3e1c8c547c5d914f30c0417b81b4929b0c2c47cd22f02c5011e38f87230b621c743908b4d169e2d24389855d06060bdc0168a7900022b5c0238ac1053609244d88cc71aa22e442ce859f163227d40098015118a23e40f784030942020c3a787510ea61cac396872f109a1d6c3da86e70dc203741728505014609bc4a68131020a2bc24d8c7230e421c7c2ba865f0ae2174a023c02d0e3e1c8c2ec8a7900022b5c2d8871d16921c4c2b3855506020bbc4d885750ba64a142d385a915a6253402388c502ae07bc2018083003e1d540ec83e90e622a3c59c88250bd6184a4d8c02d0e3e1c8c2ec8a7900022b5c38e8721169a2d3c5a4830305fa0bdc6a88b91045216742cf80a3163227d40098015118a23e4010801f008207bc127927718ca301c4a6923f027226c256bc7210e3a2d3438f8b4f05fa0bdc31a86390c6e2b0459d8229014602dc05a894d11f2054c28282a10246128412780dd15ab1d94427875894f31c8438e8b4d0e3e2d3c56a863914f22b0256ac71f0e461c8438e8b4d16920c0417e819313ea167c6a885750ba6169c2d48d5500421772569c71d0e3e2d3c389855d0aaa0bdc17781530a0a0a8437388530e621dac09080e9051213c457880f516852b46397882094f31c7c39185d9005a1c743908b4d169e0bf417b86350c6e08a459d80a3016e02d44a688f902a6141415081230942093c3b2872b0eb2037455689f5000600f446245dd8d4e1c7438f8b4f0aba155417b82ef051213c457886ad168517662ee856d0bb1289618082f7036d27865d48ba5066a2eba4cac69b068a20ec333c8230fa51986333856f0cc122be38e872315be1c7c5718a790e422b844578ad30b3a321c6a549338af20c82457c567126600042b188af06ad23b600f8092915f265438e88ed15aa24cc000856706060c0404a92b3115d265638e872315be1c7c57188ed15aa16cc499800114f2159c18183010042007c93b809318062654457805515ae0ca406948ed926600042b38563249a1c743918adf0e422b8456889e10b3e0934499800114f21c7c57187130ace158c2ae830305fa2b6431b849909fa1a6c41a872b0fe22b6c2da8a25254222bc00188ed01ce028c21f8307254d2b6e38e872115c21c8c56f8ad113c2167c56d52ad9a7a4a460508ce895a324cc0008aad86020bf40c949338e3a1c84570872315be0c0417e92910b3e27840c9871d0e462b7c3908ae12522167c4f08aad15a2005400988ed115e0554250840312662b5495692b38e3a1c8c56f871f15c616cc53c830105ee2f7c01992b492671c743918adf0e422b84948859f13c2004c457801511da2b445568a790ace157418182f725660ebc95b92b9144a00bc49992bb805204ca95cca7906020bdc0df52b78e3e1c745718a790e462b7c18082f717be16d495ac1bf14494ace38e872315be100c3908ae109420554956c02d2553020c3a8872d0eb6036a948d29115b54a9e1d4802307654a4638e872315be1c7c5718c878b662b542da8a2514f20c0417b8045037d2b6e53c8d4a8f930c343de87c895a3093412789e1002a23b2556c1ed03de278400988ae94f31c743908ae10e3e2b8c17e82f7190e29e42ba92911aa129e66438a790b621c743908ae10e462b7c38f8ae30e26158c2ae85d50ba62b4455685470a96126424e84a115b22b4c476831108be118431a80b312660a84373884d01be1cac950881d115e07bc30b4aad95a21c8c38f8a790ba616c438e872115c22b8c38985630aba155495380a3255218d431b863915b22ab422f80b5016e0e4c476893302aa)) (q (ReplayFast.packedGroup 6 0x2b22654c2fd05ee087a639c7210e3a498a626c7210e3e1134315865c981720e43ad4c0792b61414054830915aa03625f6c7b305c92fae18192c297231c8c38f871d06060c04177801f00422fac0e99277154e273c02988cb007e00f402385d91692330c5c88ca897d71c7c38e8723170215742aa82f705de007c010802317da47a414484f118162e7658586ad16e92e46391871d06020bbc02881c503a62a9a5c7c7230e3a159c92f860896db055406e80830fef1d6c41c87508e6b2d8405b8ac68e631cc43fb443f805a1c8c38e871f17021c845bf87130ace15741818735003e00840118b6d014649dc4ad89cf02a6141415083090ece1dac39687310fe6214c05a8beb173a1b9c45781610b62031c1d48b69060e1174249843f16c102d638f871d0e462e043908b7f0c6e18e45b080b5158d1cd601687230e3a0c0c17b82ef003e00840118b6d24ee256c4e78b8f17d622bc0638b690a4a2e4438f871d0e462e04150850502a61c4c17b82ef02421d8c3b587350e621dbc42981430dc60ad4353828916152fae38f871d0e462e04150850502a61c4c2ae855505762fac09087630ed61cd4398876f10a6050c37185210d4e13c45ba4beb8e3a1c8c17b82ef17212e7638e8723060649dc4e782f705de31945c8c0ed05062c2a5c7c71d0e461c7c5c0872116fe0bf417b86350c72088c5634b6d8e3e1c743918b810e422dfc2ae830305ee008402180410262011c2ec816114c602cc2dc8b610c6e35625aec5b91ab12c8692d812095b31c8c38e85670aba0c0c18082f707560dbc013802906d62dd4048813324ee2d64465895b139e01540778bea95931c4c2b3855d0eca213418486e7005a16c41d949ef907a2786406875e93a71c8c38e81d10c09200e2d286028fe3346c69683bd1a9d1cfe11c868886130a8409141018c724aaa058cb8f13c233ec19c8d04810b1c8438f871d0ace158c2aa842d020202c431b808506aa0c242ba865d0c4e18ac556848f0bba346c6828baf1aa634ec19b847116410c262b1856706aa1c8c38e830105fa2ecc6868d21066e2cb456c8c72810b02c431b8101061210b42b3856306a602146a887258b023482042c5670aba1ccc06f8019243a021439247338e461c8438f85750cba15c42ea45dd8e461c742ee859d25711776391871d25422cb2170c59f0bb902c608080b106120b8421685670aba1c961d584bf8aba0c0c17b92bb01750b861848043085a02ea058c0b10e421c74080830909fa028c2b3855d06060b844ae82a1097e274c06f872525860eaa25fc7210e3a159c2ae830306021ccc000873f075600a425f836b004e2fac5ae809100aa233239fc71d0e421c8c5bf802d008a00fc0918a67119a1da40f4840301061cbe39787528e671c74390872316fe1c4c2b385630aba15541aa8b31092e0ffc39283ab005a007c93c83e50a522d72392c7210e3a158c2b38355166200a425f8c49189a0cdc5ce45458e661ffa25fc0e90e421c74181836f004e2de493b80ef13a50b862b3855d06060bdc02192bb075502c6390871d02a605544ae88ff247e02c45c8863d15910406184842d0e421c742b38303060215dc1d2831f05c204040aa815711fe2334008809482031c7417087210202126c47f842d0aee0c7c2b3856301be0d5a1dbc8590edd0406390871d05c21c8c5bf830907260c1c27e87130ace15541db81010a8a12fc2a6454586120c1c1c982e1076e0e942ae830305ee151439f81330e491cfe390871d0ace155439f8b79021a274c2948b5d004a0f9239fc7210e3a159c2aa851d0a422d744e9806b07c91c9627e80a30e421c74389855d0aaa1c945bc84ed09e21064353843b0dca4a6c3f94725885a028c390871d0e2612442908b6d13a6031405d44bf87ea100c5ae88cd00ca0f92080c4fd01461c8438e87130aba15544018805100e1cd4395872d0ede1d943f8884d0eb610fc21d86e50c7a10643538ac909d62de435684c9098a12fc587811f18a2257408080b113a623fc0a182db01b10ede390871d05ee0a8414b829f12ba2c3c533810524b10b86216857706120e941c9830706f213f405187230e421c7c389830105ee18dc24c843f0fe21fcc395872d100a214437382e105420a7c1db865d0ae20eee0da85d4876f1c4c6908d3317c60edc1b087d90e4a1cfc01d43b7876e0eec2a64309885a2e94963871f0e4617640b080470e3a159c2b1855506020bdc1a989ef0c6e34846868309036a008c00f8d33180e0f941df8b1e93df159c2b183530e421c744f78b310b263412963c161008e10b439187210e3a159c2b18b7f0c6e2e94686830906a62cb25d2c577064127be390871d0ace158c183830906a62cc20b0cba50aea27bc6a58161256f160468e416193de2e942b78161256e4b16241842693df2e942ba89eea57b037456a8122a56f2e942ba92ac974b058438f87210e4619742b886270ba62e946ad857f1a952ea61818331019a01ac07f9276974b1c8c38f81610e4219742b885d313df4af4023416188a210b449989ef0e461c7c18082f7174a2ea42ec89b1256e067c10580b5036a0ccc01e801702f205825d4cba9008d485e390871d242d4b0e00f92c1804249da917c7210e3a0bf4177823b0c4e485e2468686974b24cc2b3856306a62e925d8c0df01a12e96023893313de2e945d4c451144a) (ReplayFast.packedGroup 6 0xebc22e808516c1050617b81dd0aba0c0c38e872300d2256c10d81330e3e2e0408280af05922c2c6ac8b750d5a35ac2d386d0816f086c0ee81410572077438e872300d2256c17b855d060604d438f8721016e198422e8ad8816f1c74391806912b60bdc0ee855d060604d491f82b90ace0c0405b84bf075e0d060da873285730bdc0ee855d06061c74391806912b604d40b0821b028305045f1421b85ee07742ae83030e3a1c8c034895b026a1c7c5c0872116fe18dc31c873482831c74391856706020c0c0ee80951196157417b806912b604cc5698bb2827f17645a48bde821731441c28bc08203054c06e8ad5023d031602a8c02816b090c15c82e480f70bdc17785af051101a638e872303ba0c0417b8ac90e3e1c743918b810a0a054c034872b0eca0bf4389872116fe213406285b102022b1c17b82a10dce18d411480a3061218dc5b080b503ba159c1818301033e00bc465809100f60c5c56c40c583ba1c8c38e830105fa0bdc17781bf14c603140858bc3034e2f22085c0c50e3a1c8c0ee82f7060206fc53181a9035631ba062c71d0e46077417b8301037e4a2c53140b583ba1c8c38e830105ee011c05a81bf14c62d2401a8bde816b1c7c39181dd151d02be2d885670aba0c0417b802903760ebc03ecb49008d01ee38f871d0e462e04150850503ba1c4c2b3855d0aaa0bdc1778025004e0ebc2d885d50dca169c2788289173901a638e872302a607743908b7f0ace0c0c180875900d223f4250824f01b6000404a88cb0006086a034c83503ba1c74390872316fe1c4c2b38303060203145b4849300d2232c04a85dd01be003c503824d17ba30a434c81150f9d01a638e87210e462dfc0628b69092601ec56388050ee21c7c5c0850502a6077438980af00d20b6c1268243140e22bc09f80c301be273c292854d028e01f403c8b9280d320d438e872300f62b1c3908b7f018a2da424980af100a1ec43b8871f17020a84282815303ba1c4c17b82ef05ca01a405a80df0d2e19d445780c3139e149415a854d16160a0c07487cf028201f45c940698f62054c38f871d0e462e041508713015e0b94402813f06060bf42b180e700e6006c38e87210e462dfc249871f170214140a981dd0e26159c2aa8069139e149415f854d154e0ff41fb804716b22b64036836b06960f92034c7230e3a155418180c3115e0ac415c8b0b154e01a4085413f86060bf42b180e700021c74390872316fe124c402874f0e3e2e0428281530e26005459684010a9a146c040852516ea01444e7810d24ed031638e87230f621c7c5c082a102a607743908b7f0e26159c1818301018a031c4e788af04860aec172813f01be025446581eb04372ab4503413f8e3a1c8c03d8ac70ee2054c0ee872116fe159c2b1830306020bf407380af119602442ee805118522f7408a813e815f0774391871d03d6079c5038c8b14c501ee3d887710eb21c7c38e872317020a840a981dd0e422dfc389856706060c04124843f11fa02bc2a1849316d2031406389cf115e0aec172814700a20244465807b0e461c7416e8077028e03144e7407b8e3a1c8c3908b7f015e1274596849316d2150c3ac843f11fa09243d887710e3e2e04150815303ba1c4c06280c7139e22bc15d82e5028e07ac03d8a07002a2e4a057c71d0e461c845bf8759087e23f4124871f170218e441a874f02a61c4c2b1830305fa1a6c10d80a3015e039c5b08001068217744658b9116ba020a5c8c1dd0e461c741fe8401008e2cb41888ad896bb0774391871d06020bdc0f38ac9836a298a2eec00f002217721a0c3030e3a1c8c3908b7f0eb210fc47e821b04921c7c5c086390e2620d434b87b10ee20a840a981dd0ace0c0408a87cf16d2031406389cf115e0aec09f82e500a201dc1a047cf900a1dc438f871d0e462e04282815303ba1c845bf87130ace0c0c1808675115e030c4e785250a9a0504028807906830244465421b8e3a1c843918b7f04921c7c5c086390e2620d434b869b0eb210fc47e820b04362b24618871f0e42198418182fd0ac6039c0008669100a1f3c38e8723170214140a98b7f0e2615545ae83070af211346128b9106222cb42ee800f119610042a6834108de0c8c2478b6897231c743918047063a00c400888ca96bb07745a18ad90aea011c5128b4918552b2610d871d0e421c8c5bf820b022607742b3830306020bf406f8095119600c40238ac903261772564c5670ac60d6418880c084371c74390872316fe092438f8b810c720a8428281dd06020bf45de821b01be2e4c0c98181140d10fe1248153094202a406c41dd8e3e1c743918b810e422dfc016843f11fa0554250824f03ba2b1c603855d06060bdc59d871f0e3a1c8c5c0872116fe077456386390082010c53185d9008e05845ae41e581de4a520eec1dd0e3a1c8c50382fd05ee079410f429782aa4af20f2c0a30e3a1c8c5f589cf0e422dfc21f88fd049e12840aa871f17021c4c17b82ef01b21d6c010872d05061ecc5858297056a0b940f581e5119600f453141dd8e3a1c8c5f589cf17221c845bf843f11fa093c25081550e3e2e0438982fd1952028c564924f14c60a7c06c80cb0eb605bc3968aa70f660afc0ee82e4959332a40b0863501461c74390872316fe10fc47e824f0942055438f8b8101b21d64021872b12b602ec28282a108ba))) (q (q (ReplayFast.packedGroup 6 0x13e60a986350e261a6c41e880d0ebe036a20dc34b00021f3c0a9829f0c6a1c7c38e8721170601a43898011002a233c50581ef0806167c69d8d1b06e2354c34a8627106e197441c83110ea22d3c018808286e31c7c38e85630aaa19a4238848f16dd092638f871d12be0a7c04286350e422e0c03487130606158c17e820b04922d0c330830706e22404073800109222ccc18889b1083512461ff859d093a265220dc29f010a2d0c18182fd0ac6039c38f87210cc21c744af831100222d3c4678031144a013c09f43718e421c7c042871d170601a4054859118510a7e38f871d0aea4afc14f80850606157417b8b3b053e15d42bc85670aba0b640cf871f0e3a1c845c18069169e2ce402785b71a9616742cf8b330026282a14fc579010a1c7c38e83030aba0bdc1b88835026a29a45a7813f006a257a0b0cc291a0a10c469d40858ace15740b0829f010a15b42b785790aea1cd416cc0230751021638f871d053e058416c8835004202143908b8300d2159c2b183531666167456f42d9853e02140b080a30e3e1c7403487210e26158c2ae8555060e1f3c22e8b650e661974314862705b2123c5bd8b6f083631f45c58d3b0c22124216cc36f09d50a7e53c804502c1046e0ab80550a5201fc3a6875310b2208c3b78769028a0b6408d41e980aa2752042c16100c600b438f871d0042008c5f58043007e07a45348085053e3304184c1a71901021638f871d13aa257c2ae855505ee0bbc14f8d4b18b21ccc37085a701da114414384ef01090a7e38f871d12be1c845c1816100d2159c2ae855506020bf417b82ef0b3e16745058b3303260d2c00a83a901761b842d38451050e13bc05a808483d318d403487210e3a1c4c18082fd06122574493887303d20a7c2da8157080613e4426872b0e9e207404192af0002167c0c9891886130584051863500d21c8438e87130ace15740a985050542048c18487670b6216d439683a914ce1fcc183845d24a6293a184c50506121dac37348678906033209fc7230e3e04fc023485386960c7241ac5670aba0eac1d985a90dc11f3e2bc8c4c8f63055412784a101b227bc34d476b90a61d96406876a8eb3189c2b947358ace157437085730af20eca2eec5790ae510fe21f8957128203ec489443f887e268c0778b0486e30c0417b8575037d0a4e5ee8c59022a30a20f2c62b23dd02d605a81e504ee09e465a41e5999a09cc67b406386020bdc0da8062816f03ec63640b5988231b413a8c44810b1c7458289a301de314462a84c518d9018e1b88027010a01442ae82f7060602dc09986350e461c8438f871d0ace155417780630ada15c432e85dd0b6217642d383ab24da13c41448c4d065a0cbc032806b00da077414981e5016a2f545e48bc117b206542638b04816b01a4390871f0e3a1c4c2b1830305fa02d4073802f119a233c46088670b3a12745a641e58e3e1c74534897114ba079451840b582a601a40f187210e3e1c7438980010032031c4578735080600bc0408a6914ce1d54150924901691cd603487210e3e1c7438988cd119e2304121859d093a4a922eec0270ace15741818301075e011c0a08b49012a01946978bdf065a0e041a58d0680c7009c042855d05ee0c0c099871d0ace1b841d7804702822d242ee806500c624ac034871d0572355c2f5894e8dc31c8c38f875886e3157417b8303016e04cc391871f0ace0c04177809114f200ac0a0836f06d60dc415c81d90e6a1b843acc5750ba91cd62ae82f7060604cc034871f0e3a1cd44af85b5124d1cd618192770ace0c0404880690e3e1c7439a85b5119e2aac5af802f00ae2eea39ac0690e3a292450a897114ba17ac0778c608dc30c0417781d90ace0c0c048871d19862f7c6018d57039622ac495802f14290506391871f008e17645a481408bbb31745ef811518550a4e03487210e3e1c74389830105fa25744af8873124e2504489829302ae100c0f785b5056a146c48c84f9109a1cac3d8881d05ca185c127859d11b2064c00a894289f31c7c38e895f0e2615742aa86e70dc213e435384f112ad146e2cf824d2472185a249c0690e421c74587859f13cd10fe07a80ed13910d061a5819283bb1c740ee892a859309e40cd42b98e461c7430141dd8e3e1c745558aa3252e2a1205bc5670aba0c0c18082f7015e00a40128091010a04d405b80471582050638e830105ee2f7c0dd814110e600d44534141806200cc49340b785ee157418180290ace0c040128091015e03a4391871f075e15d405b926d0776159c2aa85a507d20cb2080cca71aa608b467240b78aba159c1d785750756313417b8303010a04d431a87210e3e1c742b1855505fa0bbc3308733063e1974645834b0c52039c2758285016e05045c18b63119a282447f85050542126c0558003049604020a0c30305fa158c07380690e3e1c7438982b90942093c0a088cf03ba224a15cc0690e3e1c7438988fb11ce240424c824d03bb167c952414180d21c7c38e82e1140227f450589e70d5a02ac61b40b780d21c8438e895d123221cc17088d8810b159c2ae830105ee05841d783ab08ba0d02034c7230e3a159c2ae830306020bdc0ee806912b604d409980b7028248fc0b08085004a2b64048821b86960062042c2f703ba1574181871d0e4601a44ad813502820584099871f1702159c057802915b2) (ReplayFast.packedGroup 6 0x12400087211706005448084a1049e2db4057871302ae03743af880d104a184c2ef818b007a0bdc17781e923c20a7c1108329175202e20f4c1d902ed061601e8d5119021c7c38e82fd05ee088467282131595031601f83230e3e1c743908b8300d22ccc1ff859d093a03141a187d310461d745c6811b01460614480824f01b9061638e871f00d21c845c18b330b3a031408d80df175d046e01e8d5119021c7c38e82fd05ee0dc2062c71f0e3a2ccc181856706020bf40008093119e001c0c98a0a815f00b438f871d0ace15742d880af0766257c0188b4e808318bc900403f8ace00fc2b1835700821c7438f856706020c0c01f8093119e1c845c18069166616746008baf00ea2f72020c71f0e3a0c0c2aa82ef008203144ea404180460614051871f0e3a01044af802d00d2159c1808303007e024c467840303de1c8c2ae855507ca2d7c02a811b17fa03a407780ed16f62c442788bf9077a1b243018c04830b1c7c38e804112be00b42b38301060600fc04988cf0e422e0c034856305fa039c4808185060e07a41ab8b3283d3128420181ef02ae16740028083068a1d5c3dd87d6830b1c7438f830305fa158c0738901007a159c2ae835508d22ccc5b2800501562e62020c71f0e3a061402089d4830b0c0c96040c580420532020c71d0e3e159c1808303007e024c46780690e461554011804100860f9453485d9169e2d7c2db80c4807f1c7c38e8721170601a4000803f0b3a167c5998a0b05b200540098901119e055412784a10806061495440af8606157417b80af0265061601680690e3a1c7c3908b83007e1674599859f1416004c4678403002a2404250824f02aa159c2b1835305b20004181855d0aaa0bdc02580dd0eb620e43a8808101b6061405d84bf02660f9407f81e916bd0616016871f0e3a0c0417b8311169e00cc0da8a6881b700f438f871d05fa0bdc618822918222b2c1098c16809700f438f871d0606157417e82f7014604d4114895f01522b2a024c001007a1c7c38e8721170601a418185670ac61574180854b0a92100c1fd88cf169e02440098011009601240168a0b120229a44af824d053a0a5c05582e0807f00fc16c80690e3e1c7438983030ace158c2aa830118020d4c68d82e301b6185420183f507f6233c5af8b4f01220e541f240db807e00f46a882d900021c7c38e872117060bf417b8821104e208c3dd878b01b6240400a8a0b049a061406f8371985208a410c8aca81b71d745c6871f0e3a1c845c1824f0942036a16cc0690e3e1c740f681ef1416004c467403f800200f438f871d0e422e0c034871316660ffc24e803f1202037c6a88c011a3630a416c83450faa203441282e30c2a478c0f78a0b001e233a171c71f0e3a159c2aa85df078e0fac5af42d9807a1c7c38e85630aba0c1c21c82d8807f1c7c38e872117061c4c1278b33093a00040aa80db0ebe203441e86990cd201a41ff87610f761f5c1a1880f0606159c2aa82ef180200fc2a682e3078a27545af814d00520f92171cc010e3e1c742b385630aaa14a4292852102762d7c5b78b7b18b20f94272848e807f01a438f871d16660ffc0008721170612740aa824f01b61d843dd87d7068a0354181856706020064048803f00462d3c1be8d2c85c3028c16cc46916c90a7e38f871d16be01a455585eb0e3e1c745af87231556182402b8c04849320940b0c80d0ea902560f7840300fd02160aa80da807b0bdc042855d060600f459d8134807b1c7438f80850606159c2b1830105fa00f404a80e706b224045998c870162233c4768062812b00f438e871f12be054c3908b8300d2159c2b18001012a093c25081610b3a167c5998a0b06a6004c03188cf005a07bc20192a882c31c7c38e872117060254250824f000213e44af4095800200f438f871d12be054c04286350e422e0c03487130ace158c480816106a6004400a8063119e282c01681ef0806167c1268083012a1d54241880d16de20f456d4161810a1c7438f8001007a09244af86350e422e0c03487130ace157459983ff0b3a12740b08a0b03da093434d8837107620e4411881f0f12185c0c285b1144a29a45a481ab169e0b645ee416198521c7438f89011596003c4678161012e31620b0c71f0e3a00845ee8c8b005e29a204ac71f0e3a158c2ae846102c22d9201ec71d0e3e257c0a980850c6a1c845c180690e260c1c3e7803d16660ffc2ce849d185234ec04a800109220d1416d82e30486093412787cd0faa1f445718a0b120221644068839001e1dbc41e8751119e031c061869301062dbc4ea811508de050a04ac0690e3e1c743908b830b3a0c0c2b3856306020bf40738baf1202001446788ed012900f638e871f12be02143908b8300d20c0c2b3856305fa0dc407383571202018c14f8b39155a282c170803d119d0a7e3e7829f010a1c8438f871d0aba1554188839516ca19740558629184a30dc60f84eb098a2dea1b8c71f0e3a1c845c18371049a093c505801512010dc61a580010f9e021431a871f0e3a1c845c180690e26106c48084a10c22167c5058013119e07bc20186950d2e1b9c5a7831116ca02ac612837118391b9e0a9803125511a56034840303de1c7c38e8721170612840a98837107a20e440687510ebe020c06e803101562d3c1888b648c231c7c38e87211706106c48084a10002)) (q (ReplayFast.packedGroup 6 0x1de4420c7291073058c418c199105705e40e081728bbb18a42ee482983520e142de4823876a0d8240cc57f200d20361c283609003181c30685ba8f7702842bf90748f63184c3d6cad10a99048e0a881228a3707b428d439589360e52381c7190f610a4e38b82928d331c6434c412182a6048208fc153023d04760a9811c8e031c5438146978e2a1c0230bc7190d2d020e0ab808280ff055c03f41558e36185a06ec15501b903660aa80d88dc71c5c37146e58e2e1b92309c71b0c251db63dd876c8eeb20343ba47478f5a1d1a39ec7ad0e791d1640087448e77200439d47e590461f923cdc8230f351e9e41c87a68ffb213c3fe47fb90b21fea409c8191055202641888128e8720c43a1473790861cda402c84110511536404854c8f6f20142a642e58f6e0b923dac7b505c9050e0a88142828b05440a2408182ae02020a3c151028d1fce2d787f2868b14bc1a243718e3a0dc214fc71f053d22be3908c7685b3057c16c409582ae025209fc4fb027d22ae206926c914f0964927408f82be023a046c15f0119024e0af80928263056c098409182be0242097c15b025d04ce0ad81328c471c8c31146218e46188230fc7230c3d1ece38d91e281cf057407347878b52487a37ac71f0de91a9639086a48e231c7438846a38e421a8a350c7210d411a7e390869e829b05640a6470f8e3a1c3a386c71d0e191bce38f86f28de31c7c378418383060b943d988390f0d224e36b86d2910718341da86068f730b942a6925d0f7121ce0509000909b028481e47af85ca09ec3d587ae908f1ebc17243ed85ca1eec3dc43e787c20cc20edc3ed0aa60f9a0ebc1d705d6076a41bc37f061520d6216830c9067162c6b248219a3e207e2be8d1a901f18bc8fe47e186ca1adc92287e08d27353c2bf8d6481b71c7c38e80da8cf319e434a8692900f34ac0508cdc8feb1b646a846938e3e1c7434947f38e3e1c74274862d0d951d2e400874a8faf47e4662466f8e421c7c59786a916451686391866f0b42168c2cf8b1a8b431c8c3908b550b422c723eac63715311f4e38f871d09c61b2a3e8c81910651f3640c88468f170284679475f8ebe35923c4c05700b2220a337c7230e4219ba3bbc0a119251dbe68d8d5308e234ea3b3c7230e3e2a4c2da8a948ec3069c0cd475f9a3e11c469f44c989924ac462a44c989921314628475d8e421c740348b790b3e28023adc7230e3e01a45b986ab15fd1d5e31b89fa878b1c8c38e83c48eab16cc023407d9a6a34bc37c807c898315742aa84f10e461c7c6ab8d310982152c21d475398b234b426583648ea334fc3a7c0a119d51b9e39187210e3e1b9a3a6c59d15151cd638f871d13b6276435489d68e670524069472d89f21c8c38e8af50bd22be2395ccf70142352233ac6ab0d5248b2337c9f713f216744f543558e421c741aa86750cde19b453946758e3a1c841aa88af0cea2a72080c2fd05de08ec08088ae8e2735a46a387cf1a1d1b9e5be8a050b462caa34dcacd0d522b3a34ac6af0d5a00f2349c67916a61aac5a846798e3e1c745798af90d522bda32ac71f008e2bbc3548aea8c8f0dfc62444bf9422179c507446f944e246c018889886071c74524856706b615741d787231466291450785e90a9502de180805105de07641ad855d0aaa0bdc14484f1016e0c0c53d8af303961302181c35b0aba1554278830300a249dc1e184c11336016453e40b786b615742aa84f10606014493b871f0e3a12fc0e583c308de2a5c54a8a910d5602da30ac6a9145d184619a830a8bd72f840d48d568a972f841c28d568a93289c3578a388a8b28ac3558a5a8a532f9c1c28d5c8a4b48c40cd44f98be217ac03444c198c2132c6b344bf98c209e46b3449180aa015c4bd446f8e461c744dd89b50bd225e221dcb41167a16d451c441b808e1c8c38f8b350bce28cc2da8b36878b2a1c58f85e916350ef64bb88be872b054c055824b01b90df632386550ae50dc6298871086ab29dc33c8a9a81cb039405f4345880a499a171c40d0a1215aa170c71b0c290b662098090853f196428886f0852f1c7c12e864d0d4104d60ad813485270a8437241e98aee0c720c2c5a50c1504fe0a9829501ea047a091c143099a15143bb411b82a60a740178122815f084c10c8f3a809718ac2288428807b012c00f803c809715742b3804b015e0eac013803c81b718b436640af807a1c7c38e83030aba0c0417b8b4f158206ec534813f006a257c0128132809702bc01e80510e3e1c743908b8300d20c0c2b385630aba0bdc00f80250266257c0a981850b3a167c5998a0b06ae004c00082d9002a233c4808403049e1284040875310461d7402580dc818b0c6c18f8577075d02be183803d0e3e1c743908b8300d21c4c181855d0aaa0bdc19180af16660ffc2ce849d067e2e343e887d31072208c40387f5003e2f74012802718b204cc696895f0526046408a854d09822dec2768419089e10ec5b240af869600f438f871d0e422e0c034830105fa0bdc0c98a0b0b3e320400f8bdd036a33040d28a68809323e4186403f836a0eac2ec403d818a00fc01e871f0e3a1c845c180690ac6157418082fd05ee0124114811b1596167c50581930696005406d8469120202b45b24049818a1c7c38e8721170601a40c2859f141601a418082fd032600fc1a5871d0e3e004c46780a305b2) (ReplayFast.packedGroup 6 0xd8c19687d906661ef441b43178afe31fc64084db0ce20c5c18a833a8ce315fc63f8c810c8718c4214842708e62a3a26dc3cf0da1078e547856b08fa1eea044c08903c6162c211c57f2315078e0f18089034e0fd42bf842322c60dfc54e44238afe35346a786310cd2108c216844f089a3dd48ea821924fa210c476877d0efe47d4409819b0332190c3228265038219c433586d702e6094c26d856d1046064c17582f303f208a45118a1d0a6e1c4226dc6d30d9a0b441b844238c62109c2148473096e2a3c1a3832d076a232a0f6c3b50661022621181e307ea18c42d581a70b1615fc044914510860dfc44183630f820c3c21684f5084e11ac0f640898afe162c21185ab03c6069c1fa86310bba463442187b3011223b426d842d089e3d5c93e82190efa1dfc8fa88831026066c0cc86430c8a09940e086710dae16cc0b986d304a6064c20f82f303fe08a456140898afe162c2d581a70c62022426d842d083e113c7ab927d04321df43bf91f51026066c449864489b70c6c1bc8363096e10a2044c58b0afe346468d85ab034e18c4213842d089e11047ab927d04321df43bf892723ea204c727819b0332190c32282650ce21b5c36986cd096e139c26d8a8f0e160d9400f8089029a1e2476547b38b1615fc2d586310ae60c5454b84e71f9e0274885442383c60fd431885ab0ae6069c2d8857f0f6615ec42188fb1032000493f83b5079e0ca41b28359096e12ac21148fb8c62069c421832d065e0ed41e783dd08e621641b28d051a0612dc4dd48198c6216ac2b985b10f6615ec199881905720cc4239847d11f6340c6d7834d151e26ee2b58449085123ee0d389ba9033069c42183b5079e0f74194885906ca34146818daf096e0d3c40c84228f6718c42d58573034e16c442187b3065a0cbc1da847306c20d941bc8385096e23ec21447b38b5618c42d887b306920d1c1898315057210a425b8a8f06c62a1c1c28bda91f7111c47d8a8717b523ee1e785ab0c620cec93d871f0d950fd60f183f511f60fd4553c57f20912a7654d885903320ed40e0832d02e629a61998179129923ee47d89f98afe46f2411c85306960de441148fb8b1627e42d5857f034e45f447d915693f327e42bf8a688e4f1c9c3be4a698b56448410989271cc6008404e8fde93f316ac2ee857f237d25c61b184b712e1078e2c681e292e310a4473c42d061d2066224856a8ff7148409147b3876a0ca453447ad89061eea0f1c1e310311cc627384288cf7120c19743ff889610a219dc32d07ba0c6c196844708820f3c2b541e387ea069c33d837f0b1616342bf81e313f2326464b85ab110626ec3be87c102ce058c187849706761e543c6920d10220d841b185bb07e6147427a87ad0f650cee24b824506fe069c0cd819905220acc1ff81df0fb2060c1b083630676147427a87b883c71a9c0d3837f0e621e043be87c5241a47d4404830b061e0d841b1819b033216ec1f9851d09ea078c170881b0ff603f42664731834e0dfc0b3816311ce1e543c687c5241a2044185830f06c616f42dd8497014e13d431e87b3087a1cc441248e7834e066c0b388e712e2081c83c49718c62069c0cc819b06fe16ac4dd8333065a0cbc1da83cf08e60d843ec881107fe25c40a78b89151d239e0d3819903360dfc8508c9f0b560ffc4dd87d911cd2a6e3ca8a998f8a483418588e791ce0d8254bc631085119ee2c6867a9527196c2bd4a91882212ac1a9467b8cf6298a547c4d309b615aa543c2ff05ea056c0af8a73836e013a534c365096e1eea531c58b0afe423a33dc67b09060fd452ec58d0afe427233dc3f506b619ea40ec44d084d1eee318842a8cf716342bf8331065e42a484e8ca7194a421c1ee83e10c624984269844708450fd62c289190f750a6e2d585dc83db069c4218361076a23b411586a70b56220c3be816302ce05e40b981c103321e3440885bb0b7a18340f683f5053619ec17086391039293e3a587949423027c0508fb4941f0c2c01c8a0b8e8e1f1a1ffc2b30ef21ef4408816702c60c2c2dd8291048a077c1ff923a94130cc41978a07876a0ccc45f47bb8b1a1eea500c72903311b461a3832c8d9f1b442b886ce93fb05ec0b149fb839606624fcc58b0b0a42424fbc77505c927be04d8dea93d7028470f49e7a446066240ec6e3254620724ecc21302cd275e06f801c93770dfc18588830f8126c69018360932b07140cc4971833616f4449c2651125257e34886428a9b05740ac80cc86871534333834292bb12d405f46b98d7215ca4adc7090c050e8e1d1832092af0e144a7c0750071250e0d3892a928310244a0482390460cb24a0c1ff24d524ae0c08162923315fc48c80a1225d246605089190afe162c8854927834e0e14441877d02cd24662bf80a1123215fc04f8fba9233246480e81a70b5623ec87f4919a03a069c2d5884311fe0e1444183610efa0ed40b1832d02f20d2c0b98da3038207447588075033200e4489c7450f2923fe0108e3a91fb07440b948fb86fe216444183b50f820cb4199830a910747d43ee880903320d842dd81c1110523b60bb8175038205e446c48e786660ed419648d983321f4691181628dd718a437586d28cf7181c30181c10dee066433d87d10f2523363c087951071232e421836491830dfc45fd21106c121660d3837f109f0d84421c7d90fc6)))) (q (q (q (ReplayFast.packedGroup 6 0x2b9e35387870aba155417b82ef09d62b9c1428ae495cf1a9c17b82ef050a1a5438f871d15cd2b9638f871d15ca2c9c3558b2495cf2ba43548ae6965b15fc2c08d2696171e1c57cc021007d2a8e391871d06020bbc0ea81d307b6180a3f9c2f705de1fca3c3c5a915461e1c56fc2f705de2b7c68d8d550b161fcc6a94adf85ee0bbc2bf85811a4e34a43f9c0db0fe60a0a3c3caa30b521c8c390871f0e3a1e1c2e9856f15be15fc2c185811a4e2bc639f8c9a95bf1c8438e8d1b0b16163c6a9873f194d1e1e5518ab7103e1e1c2d4804d03821c8c38e837915be353c1b5860295bf1a9c391872105ee0bbc2c0828519b209d40ce87950f8a0c2c2cb8593160d2ade65c858119811e1e3c38aa319f6160468247d38c621f4a53aca7519092aa694e830a954716a454585ef154301043a8cae10afa1d42537ca6f241232aa545c7230e3a0f543014a77833e058a53ac58519111fbe2be8c8087eb1fbc3e283f494e310bc20e43f5885e0c341fa841c94df15f42c48ca68fa31f440cd417f82c61e040bf877c93b7010427548cb833e2cca453c56706022b7a3ead2a30f6d1e2e0508cbc8e9b47fc3ca47358442084c55b46938afe15f46b2404d965a013490b8af90bdf1a4c2f2c57d16150d062f38aa482ff48348fa83650d2a066a026cb49009a04062f785e500d103160508cee809b1c8c38f856f0ae217542e98b2d0e421c740808173009a0e940628069007a2aa4031817f1aa20d043a640c58ade1c7c39185710ba601341d28b2d072604040b98b490e6a177431381dd0f9e2d7c062845d01362d4239ac56f0e3e1c8c2b885d3009a0e945968393020205cc0bb85d515f2159c2b1855d0aaa0bdc4538341065a0cbc06283e9018e10842318025026602e2062c5670aba03121a0c04d165a04040b981dd86020bf41a0404d965a2d4c5a4804d06aa0774687435580821e2a0eec6f91a2218c43c5404d965a04040b98b530e461c7c2b785710baa174c390871d0aba155417b82ef007a2aa40bf8d0d0c5218ac0318399009a008414284eb03b905fe31a8639114e29b2080cb530ade1c7c39185710ba62cb4390871d0ac615740bf803d15520d5408080410c4e1f54596871d0aba15541c984eb15464a4c390871d155201a418082fd11950406390871d02fe2aa40348b53165a0c0417e81011a1e232c6a941018e421c740bf8aa900d22d4c596830105fa1cd408088cb8b3e16744ed88cb15151f56686845f0fa91cd664a82fd05de08ec5788cd082ff05fc1aac62d169216242c28cae82ff2d4c5a48b2d05fa0bbc0bf922f16c208ec020833106aa1cd43c5cd0119a11cd62b7871f0e4615c42e98af90ace15742aa82f705de0e4c1f484eb004a0a1c2648a7d0d562a821aac589196105fe5a48b2d0e461c840bf848d09062dbc53b8a750bce1e2c538832916da29ba0bfcb2d16a615bc38f87230ae2174c57c87210e3a159c2ae855506020bf419883550d1a0cbc6878d6d195e0d2c1c98bb703220fa46a9817f004a13c439a4b6f965a1234241878b196235b41168cf68f172d245af86f90f152db62ce8d5496d334ec2178d5096b32d6453d4b65891a0cc25acc7230e3a2d645424b63891a0cba5a9cb5305ee15bc38f87230ae2174c1cc85d5060206d25b0c683090618ca5afcd470df235225aecccd0df233225a9c3070e461c7c2b785710baa174c2b3855d16a52d662f38a7e96ab34ac9078cbc96a701141d54b51986e1be461a4b4f9aaa1be46a94b4d891a1a3240dc81b10ae1c125a4cb2d16922be4020875096932be46b28af9168715fc6a74b3b819201c250ac7230e3a285259cc57d1a612cde2c08d1e96670de42ec4b2f9a52344419a8d549513179c546403f8e461c7c2b3855d06020bdc01f4a15949212fc50a4a4989f21c8c38e8a450bd229221e2c7230e3a0f1427c8a890bce2a2a596caf916472c8c40fc587103d2c8e68f85811a9d1e1e2bb8786963b163c68d4b0b8b0a354a57cc7230e3a16943024af582f2482c656817315f201b40b981c106020bbc57a8d3307aa076257ac3b50e461c7c1bc85d9033e1c742b3855506b62bd41f48be30b4a4a142b78cc703321e549068365096e1b2c6b584cb0042319257cc179241632b40b987230e3a0c041778af91006076257ccaf5003e2f8a57ac7230e3e0de42ec830105ee00b40da4ae38c021c4256fc02101212b6e048808f03fa007256cc12f02660a9c05f49af8a0e13c24a5c9af01da252a56ac1d703b207cc0ba4ad385a60532565c01504be039a564c4ab09460caa398c6310e612b1e04e90fc95871f741b047478e8e1f8a560c91300752ab60d48a9d9536066a543c09d1f8d298e27391f09447139c3dd4a1d86fe25c23d6c4e70f59280615281f1060926ee0d48198924f2f645eb830491f7315462983048cb318a432c86d2881f103c93548cb86960642449c48f0199220e254848e899b48d42664837877e0d82411c0df0031206604e8fc28813102419647b38b1a298a3c4c7d90f7a47da338c0a120f5190e050809b1e31110e0d4803887eb0ccc235832e867706a44a741e394021f8a044c58503c602242bf9056862f027480b41e383c602242c5857f2061078e2bf83f50c6216ac2b980890b62320463f8317204e15ec19d84490886078c1e7927e86770dfc63f8c810c6210a432184b7079e) (ReplayFast.packedGroup 6 0x32f40508c14807f006c02687230e420c0417e82f705de47846398c6f198e305411082131589006e026801b01621d442d283b50f0e0704391871f11961d743e0881f0ade15dc2ba85c3007e27946828c811aaa3544427830f06f217640cf884300421d4a4f2c01b01620ed440f804d03821d442d2856f0b861d7406d87230e421c7c38e857f0b2e164c2cd806914062df40b786750d1235b2410cb311aa9207e3a885a5003602c41da804d03821c8c38f89e48b871c7c38e85c2900748841b047518036036c199832f091a17ba2e1c6cb0d9a12dc132922c8b4335542be8d668163036c199832c8037036c026830105de16842bb80b114f22ae406d83330f0e01342b3855506020bf41f2806714ee062c00d45a1903e29dc401882101b60c9402681c10e461c7c55b8751156e207c026830105de29dc40181d901b60ccc0e082f70b4e16840cf85c3033207a43ca8b2f241a0d9425b8679004a0a222d0cab7103e29dc02681c10e461c7c2ec837903c62aec53a81a50b412aee026830105de2ae6401928894eb16045ee45a18ae2200c06d8333009a1c8438e8c8114ea203c2d04a778f0e159c2aa83e307ca16944e9481f809a0c0417781d503a601b440146e1843205921ddc58b1ad9036e37085770e461c7c18082f7103e036c2d28ae70775036e06d804d06020bbc0ec802500da316404f927f1a75207e06d8a771006207a53bc787009a159c2aa806d07c9279694289e50ba9207e40f8d4e8dc31b841da8803009a0c0417781d90f0e2c92370c6e114ee1e1c06d8d2d1982232c3e08ab91a0a17bc0208b6906191b863c380db1a5a330446587c11a0a1c8438f85750dc215c441a865c8dc315d4391871f0dc215cc2e9819f0c520de49078b0b016929de3c380db1a5a330446587c10efa2ae43ae8d050e461c8438f85a519020c2c1868379085a17640cf81670416213c3308a76909f10b464087871a5a18d4427856f258a2da2465c04d03821c8c38f91f50fba066446583609573036c3c3804d0ace155468d8ab907c60f940e8858f194d2ae606d8ab90ac6159c1a987230e3a200c58f8b1b0bc2353a55cc787076a200c3f847518baa27942e9417f8ade485a06dc17f0ea2036c4ffc78701421e44695480f82de1a2206dc17f16921d4440780db009a2d444ff8ab9157647842494abb81421e446a44ab98e461c8438f871d0d1215bc31785d50ba60de40cf878701422d541da857d100634fa4ffc17f16921d4440780db0e461c8438f871d13fe1a242b7862f0baa174c0cf8379157209d43c54ab9809a070466681990f2a48341b0857d076a200c6b349ff8ea205fc5a4880f01b602d4026830105de27fc0b7802503a527fe3a8817f1692203c06d8b33251e02d45a8830105ee124c55c8021036a27fa55cc7230e420bf417b8221191a084c55d89dd0b3e2ae25a8c17f16921d4440780db0f0e15742aa879109d5203e390871f0e3a0bdc1778285050618b4365868909ce160c8f34751969205fc17b82ef101e0a1438f871d0c5a1b2c25b82650f0e01340e0830105fa0bdc1778cdd182a0a0c273819d0f2a48343a88365076a200a407c80f0afa33aa407c17f1692036c67b880f0f0e0134390871d0aba15544018b510eba01040b784eb19c21a3466e84c506522b925a8c80302fe2d2406d8cf7101e1e1c02685670aaa0c0417e83e503a2062a407c0db0f0e1c8438e855d0aaa124c40784ea969305fc02687210e3a0c0417785710b4a1a2411c81d496671e1c02687210e3e1c742b385630aaa0c0417b82ef0aea189c63986870cba2bd42d285a703aa05bc1428b33092634dc67b80a11a9201043e7835307c64a1c2d04b338aba155420f84ea95eb189c59343f5966632f20bfcaf502fe0fd42cc4b33814232d21fac5a708321e1c02681c10e3e1c742f78b2d15f2200c2b785770aea0ed436686cb04ca12dc0ce83f50f2905fe0bf8b3095eb05fc57a8b318afe35b2401c7230e3a200a57acaf50afe351a57ac5a70e3e1c7431886cd0d96099425b8af5009a07042cc922d076a0ae42f74b278aea15ca57ac78715e905fe2cc8b2702fd2ca62d28572964f15dc57cc787009a0704391871f0e3a17bc2bf85a50c064a1469a85d5076a27961bc819f03c7078c1b0417f8b322be40bf449393ca124a57cc04d0f0e0c041778af90b4a0764592c01f007d2be62b1856706a60134353878703821c8c38e855d0aaa0c041778a79003e00840ec84f10c060ed41948ae70ade15d421584c907ea1e540ce82790afe31a21fad20d06ca34cc67e83f51a552b9e391871f0baa01142e9475d809a1c8c38e830105de07540e985a507c2180a249c4930d2a1d724ffc7870e461c7c2b3855d0bb2175418983aa93cb1c8c390871f13fe1a543548b09161a167c4f249ff8e3e1d6c349859f13fe1aac4f146938e421c7c337cb770d562c020bfc17f0b3315fc664417f8d262cb4391871f065a0ed4337857f1a1e32242cc817f033e17641bc88be8b331c8c39085990b2a2ca2427c7230e3e17542e9819f06f2213a53cc787007d19be3498ae70d4e1e1c390871d0aba155469a8691166219bc57c84f08d271c8c38f85770d26169453c85d495eb15fc69a4a7983d20e9453c4ae795ce15fc6b44a778e461c7c185837915ea29dc2ec4ae795ce18ac2ba85730b4a17ba574cb5d1989)) (q (ReplayFast.packedGroup 6 0x11c6028812300361c8c38f830105ee0eec5a3872508e200b41c281bf18f606ac530447180a21c7c3918a050e422df401e847106960ca45b387570cda32240c08bb688e31b9c3aa43bb8246006c2b3855d075e0ea4189802d0dce1d5a1aac5670246157400d83bb075205fc15e83550b661784023435588e2159c091855d00360eec1d48341164605fc2b787230e421c7418082f70bde1a1c020835506fe06dc5708b4513e62cd451d85a306521caa238c12306cf0d9c15e446d8b0a0af21ddc123057a0d9c2bc834102fe0af42be8d510db23554660856d0ade04042e14341964605fc15e83b507760d04236847106260cb21a0c3bb057a123c1e184f9076a2c8c0bf87230e3e0c04177803d0682179c502832d06260d2c5a383850eae4a245e2818117251d5e6008755803e2f721ddc5670246157400d83a902fe0af43aa84710775123e15e848f0eab17b401e448f824631ec1da8b2302fe0af43918721091e15e46968d330c1e0cb418a834b175606043ab8a02891f05fc15e81230036159c2ae83a908da11c62f3875488db0af41ddc5ed00d105fe00d82bd103e0af40bf801b10b50d9e2be8d2c857b2d0c6b281439a9e2a8415e41238eba048c2b68143151632e438e87230ade1814551873f0b1633220a1c919198a048e2b68123151617bc0bf8123824615bc2b687230e3a246468f860515461cfc5968d1a8247256448c856d0e461c7409186050e9d048e2b7856d15461cfc00d881b024615bc2b68aa30e7e069c2c58c88824715bc2b68aa30e7e246441985550ac6048c2b7856d15461cfc24781c10ebe2564391871d0c060f6c1da836708e211b460481990f1e48ac02f83bb028601a21ddc1230e421c740a18a670b221dba0a1c95912320b0c382885d0eea027c0a143678e3a15b439186030ade1c7c5298a5713b616cc51b83670d96294435483ba93b7006c40dc58b1ab51d7e48c81230ada1c8c38e89db0ebe206c302475f8e3e0bdc177875f0fe633ac1428d6704ea28ba3afc71f0ac61554247875f14a9206e38f872313b629843908a65007a2464091856f0ada1c742b1855503822a8c39f848f14aa1d7c336860307b630241da881a93b71604184473f8e421c7439f430980360c246a54959824615b448c8d3f1516345c2c08d3a903700f4390871f033229943c7922b00be01742c58591058614ac0f7840310360b821a0c03d0e461c7c1a08a949233179448c81230e421c742b786890b12479248cc5e5123216243bb49198e421c742b7873e8c2b1a9c00d871f06020bdc177802900460a240dd85450d2a1852465c0690b6600f23fac069007a183c3fa485b8b0a356a427c74b0f011f4e0ce8a4f00bd1d9e35489a28e5b006c6618cc515d201a43078cc0824715b43e9830105ee0bbc09182b900520a2405a802703b2486c280c72d16b105062d98a26824715b43e9841900361c8c38f85670aba155418082f705de1d9c24182850052009c011836b06e602d492f814d012249c40998141021e289c517891b1456258c280851f0d5203bc1618122903f161c68e480f8b6e16d457747678ade0dcc2154725803615ea36ec57d0ace0c0417781d90aaa0fa436e81010ecd1b761bc86dd0dbf078c66046dd83963302181c01b0ace157418082f703760ebc18187670dba2f840e58bc88dbb0e140d4841b198917ae18082f7003606ec1e18cc50bd6227402b8a0c8d2f160434b82bd0ace155436e801f07c91b7638e87230c0615c4390858315e22cb234bc2bd0d2e203c36e801b0e461c742b3855d075e207c1da858119722f443928385035216ac36f81e2903f1c8c38e86030b561604392c30105ee006c0dd871f19722f4469481a9070a1b6451f46978d2e1c92407c01b256d1cae391871f162a16d458b46df8382181234bc5810b062cb464d823918e50af62be8b36847b006c18082f7036e292201fc7230e3a159c2aa823d007e0af42d5860307ca274c34b46dd8b02344a34bc5810b06326a15ec57d047a2cda01fc23d007e1604694423d807e08f415e804110410af601f872b047b165c01f87230e421c7436f85df0b56490430286290dba15fc2c9859b047a280c0b78adc847b05a4391872105fa0bdc2c98069057a1a5c42d87a7045e08f41108ac48dbf207c2be8d3f1672203c6628a6f12321b7c6b2481f8c62010492085ee901f0ccc197848300364ab236ec7230e3a16ac36e86028dbf18b490b46dd8e461c7418082ef07c216ac0e986048b73006c18082fd05ee0bbc6ae87a5034e3332087d28b021e31bc0d48bc4821f069c0d58bc88213157417b801f004a04ca026cd3706fe344201fc6a70b2601a401f804d0d561aa436e86df0b72165c034801b0e461c842b3855d0aaa2dc45838b4509e2042408783af01d225644e5802d058614ac3c3c12101b7036c3b145b9807e01342c987230e4216e42cb8a5f0ebb006c51246478df2357a1dbc64718a101362c987230e421c7c02640db876e050a01fc5930e461c8438f803f009b165c5be403f8b2601a435386a900361c8c390855d0aaa16042bf85971a3a356c4ed8b7080371e1c00d8d2d01b6013439187210e3a15fc2cb85930b36160c01f8d351406203c64e475184ea067201fc56f0f0e006c65d8d2d15f227fc66e401b8036330400d80db0e461c842cc85970b26166c01f8a028163) (ReplayFast.packedGroup 6 0xfe4390871f0082354c21d87cf0836354436c803d0cd62d6a21dc01b1a960d7c39187210e3e159c2ae83a91a0a0dfc023866b16962d1435585b50335106e1fc80411aa6006c6a5804d0e421c7c3e78d510db200f4335867716d618fc194842d063d0fe634b8b1d07f21a5c6538cc106121a5c2b3855507c60f944e985ab1aaa0d7c66083b50836483c13a8ce48837006c6a5835f070a1d521fcc697194e106c1fc801b0d2e352c660835f0e461c7c2b3855d06020bdc0db8a47148a16cc51981e3075e0704524801f171e353a20dc6971a360d7c391871d0fe20efc30481d118010fe634b830919810ede00d8d5b03522f921afc35f0d2e34b21afcd2d0afe34d4020880686ab01341a0c62d248109360d388ec82471c8c38f8069154a1aa454f410f8e421c745a64063960603b44aa404d809a048c2b7810f1a6a485c091804d0ada1c8c38e80630c06159c2aa824d07c9043e091804d021d09364e98d130b1e3272087c57f1a590136087856d0e461c7403186050382180c1da856f06aa170c0268379049a078c1b0835f0b721f8c1848729033a099434a875b0b262b92026c3550ada1c7439180630c060ed42b786050382170c087804d03c60d842dc87e30e5206741af83ba809b0d542b6871d0e46018c30183b50ade18140e085c3021e048c18082fd05ee0bbc1a087a50b7201340cc857900421e543c68d6b06be31b4906877906ca49f42638c37246e35221a0c355021e15b4391871d00c618140e08603076a048c1fc83410af2106c01083b688371c742b6872300c6180c1da860503820d541fc810f0036008462e43418e3a15b439180630c060ed430281c106aa0fe417b8301003606dc08787210e3e008462e8c3b18ca31640d386d906810fe6265827924590f165bb859116e5013600d804d1ab90eee132869506cd0d7e091855d0aaa00842784355821e00841af81230aba155417b82ef06aa310466684f10512132c3ad8367049a2b942c98cc086cf1c7c0238b410d5619521afc01b1986043c09187230e3e15742aa830105ee0bbc1bf88cb196e15e40db8cc706be333436c802109e20a2462084cb16e616dc2a2435f80420d52087c2ef0ada1c7439180630c060ed42b786050382043c2e182f705fa0c0438f8355182a1b2c273878a86ab1c7438f856d0ade1b3417b82ef050506fe59f8591167905fe3548b470b222d2a0a1c7230e3e10ea087c01b028614a403e8579021e35641c28be2821f006c0bf8d4b1986043c2b687230e3a018c30281c10c060ed400d81990f2a16042bf920d1a3a356c1b28041098a34f20bfc01b05ee0c040df87230e421c7c36c838517ba05fc1a0ca610b2229920bfc01b021d050e00d856d0e461c7403186050382180c1da81431a9632045ee81ab0dbd050e00d81230ace15741d7834102fe050a1a0c01b05ee0c040df871f021e28fa0bfc1230036159c2ae83af008e15b4391871d00c618140e08603076a1aa433a835f0fb21de400d82f7060206fc09185670aba0ebc391872118de043c51d8a3d0b3e058a0a1c56d0e461c7403186050382180c1da801b1aba33345f380b78352078a03ec30105fa0bdc177807d070a2f341bf807d8036341c1c08bde80c72c8c17b8301003606dc0a1817f05fa064c199817902460d2c03e80630042043c01282bc80c7048c2b7856d0e3e1c742ae855500c61b2c27680410bdd01f600d8d311aae32146848cc5034e0dfc4a640638ade485c2aa812305de0bdc144817f0286006c17e830103260d2c2bd824d066605e42b3872d00c6007c1f481d9016a140469880b71809018e2ae855509e20bbc17b82890602006c0db82fd021e018c260807d06823444294894d0f490d0600d86f92566152203ec01b00fa34da0a1c12302860d9a15ec5670aaa0c0417783e903b2285211ec361241a1e020a1c12302fe006c39185670aba0c0417e81430af20ea40c5875d047a330c6ab8c831a0e0af40878bdf11da0e048f08047141a17a451d42bd8036352c6ab85670aaa0c04177801f057a0fa40ec83c4847b050c2bc823d190a0d04684423d86aa183c11e4355828615e464083411a0908f618082fd0286159c091855d003615e41d4875d0e46155417b82ef00d20d541bf838518ea32dc5e681a7003e0fa40ec823d097d0d060a185670246157400d857907520dfc390871f0682198410583bb008e05fc0bc81650efa20242f08355033e16ea1ddc17f02f21c8c3908d4f190a05943c087c50616164c2cb8b44868305fc0bc842d0682321466281a711f247da1a0c1430af21d74216837f0ace048c2ae801b07520d041aac3010246006c39185670aaa0bbc51d810f003e0fa40ec841b09f22a321a0c5670246157400d81430af20ea41bf80470bce26c48fb433f8e421c7c5a585b514790af600d85670aaa0cd495a8d1c828705fc17e856f0e421c7417b85ef0d12478411082bd02861c8c38e857d02023544672821314da178453542bd8fde32120bfc2bd06aa00f42f0817e849b048c00d85670aba0c4c1d4417f86aa0d04591832302fe048c2b787230e421c7c38e85670aaa2df45ab8a0507d20934028846d0cd21a1c1948b2b0dce127469686991076199c19f83bb168d0cfe1fc837f067d11b62b381230aaa1c7c391835506822d5c1f48b2302fe006c2ae84710af20ea45a3846d254d))) (q (q (ReplayFast.packedGroup 6 0x13601f804d00f6042e2d6857280f7042c00d807b1aae330c03e830105ee0bbc674828504ea14040ea801b00f633a417b82ef050a1c8438e81230d12216a091c07d007e006c0b780a1013a352c69e8c5d09ca124a085c03f009a0dd42b9410195062a143548a7c816b1f14416407b809a15cc03e807b05ee0bbc14280b5007e006c39183010b5a33ac6628275020206dc516410180f600fc2d6807d02023314675827505ee0bbc14280b50e3a16cc3ae8a31144e1aa41b68a2a820301ec01f85ad198a01f4675827505ee0bbc14287230e421c7c5848b0d0b2200fc2d68d4e816b042c026857280f701342b9807d016a12dc01f82f705de01ec3548069008e0da414285e30cf101ee080807d016a1a5425b85df057a01f401f87230e3e0c04177812316120764012807a857b178401e41438c1e2d3a087c6d9007a1c8c38f85e1161102d62f282f705de0a142ef855d0aaa0c0439f81d50f220fd4087814309de02d453e4143805200fa087c7910bbe071c3bb8ca2821700fc2d687d682132904186407d80fa34a42d0803f0b5a2a2a03ec5811aa901062cf8164807f010401f8d5507f220842c1810f047232c2020c36702860fe41af804d003615742aa830105fa0bdc17782bd003e00940dd8109070a042c03e885306420cfc2768927098e010219fc3f90ac60bf4241927f089e01ac07380cc821301341fc82bd004a0cfc2b9846d06020bdc00d801f037604240a18367008e0d7c391835524fe47c403586c9097e2f046308c410352106a1aac3f9057a009419f921708da0c0417b801b003e06ec0a18367008e0d7c391855d0aaa13b402091f306aa106c0d483c48837132451d4355997a131c620433f8e3e1c742ae855505ee0bbc21d42bd82860d9c023835f00361c8c390871d06020bdc15e92830b5618142368355004206ec19f83c5070a2d1451d81a90cd633221e2c35f02862f240448be4867f0ed41e2830105ee006c0dd81c102860d9c1af8361067e1f8c394859102862f744dd8cc0878b050c1b383c5008d0af620d830105de07640a1835f00360bdc01088a703760af41c28a130a962f240e58bba88370fe42b3855507d249fc177871f0e3a157417b841a86cf13041b383f90ace0d7c0a1855507d213e41988bef091a022460444c18ace157400d83af09824a0a27cc3f90ace0d7c0a1855507d213e41988cc5091a02246b244f987861b72264c5e70bd2078a260c5670aaa007c010846d07d10c0e4a389ab01da2baa15ec30105ee006c0dd81430ace155417783e903b20c0c5dd8c05057a06a45f743038036159c2ae83af02860d7c2f58302878b0c0417b801b0376159c2ae83af02860d7c2aa82ef070a2eec5e4808917ca0d541f481d906060f142a544bf8e461c7c24e84bf101e2bb225fc7230e3e252c2da89ad01da252224eca27123e03b44b2448f8352483a238c90312d203d44b1446d809a1c7c38e855d0aaa0bdc1779241087718c420dc28309da1b3a1e2c4f914261c8c27c8a888777015402981e2876f16cc49143678036159c2ae81dd803e0eba0dfc121012a1cbc3b4417f8c1e34fa0a1c04d007e006c6ae81431a7a18c41fc857319d202745318c5c8287006c94840479196011a020c7230e3e010451c8a5b0b662962020c19f0e461c7c8f58142807f0fe41db803f008216640bf403f807e05fe1db8cc0807f0edc00d8cc3009a00fc0bf855d0d4e155427583b706be0fe400d8567197a131421d84930eb62b940df85b306ce07741d441bf8e461c8438f83c482ff1574353855509d60edc00d817f19860edc660801b0ace15741d7835f0e461c845e48385037d05fe00d85670aba0ebc1af87230e421c7c18082fd05ee0bbc2628d3b1a7a249c1c2817f008d0ede353835f00360bdc177841b096e131434a83b7050a11b41dd8d3c88db106c1db802109910eee1af801b0ace157418082fd05ee0bbc1d78927070a19521dbc3bb0afe0d7c20d84cb07f2006c38f85670aba0c0417b804118d211b423883af03760edc02386a9147d11c61af841b09960eec2bf83f900820084634443b85ee0bbc144c0210511106e1dd86a707f215742aa841b09e213ac020843b08db0d7c00d857f1ab60e140108be48877006c1fc80410832013401f835f06c61f643de88110afe356c18587130db200844148be488370eec390871d083601a42c88b7888370eec35382f705de0a143ad85910d250eee1af83f9009a006c6a5841b076a0cc4235849d097e0eec1bc838517ba0c84216846d1a7610ec20e87eb23ea123a236d27f07f10eee25f849d0036352c1af86a70aba15541b187d9102213041dd84eb0f9e354436c882908e10eee1af849d06c61f8c394801b0ace1574247846d077513063f1872918b209e424744bf893a0fe420d83b5065a0ccc00d8d4b06be4854682449d87f2106c1da832d0036352c1af84b706ba131426586951a763164020849d1a0a2ab4238449d9aa6006c6a586a70e461c8438f871d0f9e354436c803d169e353c301857108520c443358b4a8837006c6a5835f08360d843a9838508e300845ee441b8fb21f7c3f188110f9a1ca420d848f06be34ec262801b1a9611c4355843b10522f72247c309033510ee13c843a88e3006c6a585670aba232c35b804708db09e41d7843b8042316220dc7e30e521f64402801b1a96) (ReplayFast.packedGroup 6 0x1c34091867f0cfa033a091c6790abe0bd435386f302b2056c134812301f603d4356891082471a9c2ab82ed0e1a19a4387815f02b61b2416e81230d3203bc435840307ee24ec2fa893682470b7c250824f0abe0bd435386f302461c5c26184bb02be053c0ad856905fe202c41e926b0c2e1b6c3dc86c701de21ac0f7893a8d8f057c0ac887b03de267216ec55f05ea1a9c379812305be155c176870f0bbe1c3433486c705b91b260ac815b133e03bc49e412382b2056c09146c782be056c34c80ef057e21ac49484030bee24ea34cc15f02b221ec20183f7133a17d44cc42df82b2056c0ae88d301de237216ec2dd05b60b7c26184bb02b2053c0ad856905fe1284405883d104a49ac30b86d90c262674077893a84d31a9c2ab82ed0cf21c3c2ef870d0cd2157c17a86f302be05640a7856905fe057493586c904d2266c45a8b0311de2c0457f87170542093c25081ef08061a644fa929907da04e404ac095022a0362134c15f02b2053c13482710d2603b44e289c7110a1b1c4e146c982be053c0ad815d127225544a9887111ae254413482710d8f1c5c12784a103de100c1f68699907e209c30b86d90c251a5e4a980ed13891a560768505138d1a4e0ac815b02ba238407688d68d0f15a417f926a8cf305640ad843f0abe0bd435386f30d0a19e40ac899b02b603ac49c468582b2056c35786ab057919e60ac815b0d52048e09189a08ceb313c5df838518b519b6280804c8ccf199c78984312051199e21784331e0919560d281628c933cc404b8faa8c8f16242c78583231512d630484b48c7f1434099445984ba194c352445388a61164026461584720d9a304c32f080e0cc22f7c62d0b4e1b522f5c7c9064d17962d386290dd21b4a2f1c1a9070a14922f0c34b065d170e29f870c8b7315c42b6865d04ba19922dbc349063d168e2228475084916863838602899310bc2648a708b3305640ae82390195165e0bd894c8ad705640ae886681b7036c08f456798162fb22b1c2a10dc5157605580a90211155619e8335174d152e12c825102e906f62b78571054a0aa42ed41b983720bcc0de45498702283a2a2c01d002e1294209804c85c307bc20182e08a77093c25080850fee0202294c5690aca0d4a0c8c25303e605bc0c845018956128c19744f389e613c4297847d066113e62a7855b07d113263f4830c88130db42048622898f1894204926a894f129c34f44c1846a05da25fc25502e912d61ac832e8927124c1e183c7220d124e88e83bf221d11b616b853f029910ee20692550765106e29886c70e190c0616a830087f31b3c36a86290de90fd630181f78c1607dc93543c5865a0cc403dc52d00f50ec629c8ad2875b1f54371437580ea002a1b6c4110c450da625886a486cf07440bb435fa2160cdc87f43558a1e013219fc48d01a10c261d8855b0759003e00780e6860b0cdc18543018a762b8a17ec25f01950bde27187ba80f7129403d41db87220d2402640c98a7a076c1f4840701920cba177c7070d0d0b8e302860b128205ca15cc03900161cdc3a0428d86fe0d82145c4a70d45090e242862f084d089e13086a482431414951923d0f321b9409082790359089629b82d10d0a1c320cbc4b504c6039a0bfc17f006200d444d417f923a00cc4364147894a12cc06841438b8e49aa095c12b017105060d4844312260662087c4b50d49031632482a90ae616ac37940b189c62a5a00dc01b140101f600d8a8e80f7006c171406f803649a2034c01b24c1013600d856a808f006c182403f85160b9c146403d844e0bc4112401b807a00fc00d85af0fe617ba01ec03f003616bc3538a8b15bd006e18082fd05ee0bbc026801b007a332431780b0807b00fc01e804d0ae2006c545858b1971006e00d807d04ea00fc0268571007a2a2c672858119b1006e0268571007a00fc545801b008e34742c5807b1ab5011e01f804d0ae200f45458ab7009a15c401f803d1516006c18082f7036e011c0d383090b0231e2023c04d0ae21c8c38e803d0c0a070401f82b907b62a2c03e82f705de065c3c6879310221f340238379068a16f41428a310d5228aa023c03f00fa1c8c17b82ef008e185425b86b5050a0504516403d809a00f431385ee807b01f4037803d00d2006c1b38d5680d301bc03e801b00d21fd46ac406980de00f4034807d00361b64948406f803601bc0a18ce880df01a4026810f0c4e01f403786d9018901be037817f0afa4a32037c07d02fe1bfc37e82f705de043c14287230e3e0c0458485e90bce2a0c57b81d503b205a4028806f134208e438f8721161a19a45678243045e051c3ba87a882ff33ac0a1c0a100d1043e034835f00f901a6026807d003601a4087862b0c5e05fc0a18d570df2356a0bfc6471ad1050e034804d021e18bc574807d02fe09d417b82ef050a1c8c390871f0db22c3458481431aca1a446a7417f86aa33aa087c06900fa006c02682f705de32f469e8d3f067e189c6a1828519c209d40874069809a01f400d803d00d2189c3178d430db234f2034c04d00fa006c0348d4b1a9e34ec31587f480d30bdc177828500d2013403e801b0e421c740bf862b06d2330c6748d591ab609d43488b0e86d300f4034860f06cf1b646af417f803605fc69e435f81421d3c1aac6f919e50cfe5af8d3e857b018c4e3412381de24fa03dc62f2559)) (q (ReplayFast.packedGroup 6 0x25bc27d81bb005a06fc02883c307d226e20cac29502be056417f82ed0b6a06540d489c71116260427d81bf00a20762125c13902b2056c08880630b561b4c31882ed05ea0bec17f813f91f60284621412381b204e40ac815b0222018c2b282fb02461c1c2d58c67027e1b4c31486a118c603144cf413f827e04e409185ab02b2057c43d80ad00c6056c08882f50abe1bd40118bbf0062265c2b4855f005a17741d9413f8272048c0ac815b0222018c62d82f50abe313c09f86f504fa092c4cb427d8b560dfc2ee8c46849716ac2b4855f0bba0ea209fc06302b2056c0888c4f0272048c2d580d90e0e02540af887b080602b44cd84fb02ba237462d8b870aca0bec0a782f50ad2157c17f82ed13421b4c15085b30c6218a44cb88fb0d420ebc25e899f005a1284590412382b202540ad811100c604f206cc15902b604440318c5b012a04e406c8122827b048c62d413b82761ab435589c882771d9c4cd413982b2056c088806318d6316c09c80950b6a0bd417f813b0d5a06dc4b4413b82b2056c088806318b604e404a85b505ea0bfc0db8962827305640ad811100c631ac2af82f50de602540568b870aae0bb44e389a109f61abc14a89d50e1e177c09c813b04de30fa09dc15902be222c20181ef02ba23942b2814f24760b943b2811f015602a44df898d08b216444e8413982ba05644728241049e264c26189d081e307040af8159076a04e204ac2ff0ad205642af82f5012a1bcc031815b022231ac935899d13861ab44e6409582b2056c0888063027604f404a8401136a18040ee4095827a04ec0ac809512f203c44be4095827a04ec056806302b2056c08882f50abe057412585ab027e1a1c47189cd012a1bd209fc5ab0e0e05640ad8111170e159417d815f029e0bd40ae86d70a0a0a8436986290d42318c13e85f51332237c43f89b705660784127863905ca04fc4c3427d8542141417d815f02b2053c17a815d11c6267444389cb05660784127863905ca262c09fc765027d092e031815902b604440eecc5f0afa315a09ec13b00c605640ad81110aae0bd42b4855f05fe03641fc86210b5e26744da8c3f07d201b44be8195003e06ec4b5413b815a018c0ac815b02220bd42b4855f05fe0bb409d813d01b20fe43108c5f0b5e270c4e785f1189e25f41ae81d903ba26b209ec56905fe49ac0ac89cd0d7604f462b413980e204e209ec55f05ea05644e686f502ba238c0ad857d18be025604a837d131602f40548c0c8277018c0ac815b0222155c2b4855f05fe0bb436b86cf0276188462f8711138618b436985af189e0d741e189ad03ba2fa209dc6d70d9e0ed4353806302b2056c088856505f6057c38385ab18ce1b4c3148c430d4204ec5f480710802074461e84bb045a264209dc15902b604440318c63015a2e1c0af813d027621ec4ce8057080225d209ec15f02b222144e18401092104ee150850505f605640a782f502ba147409d813d07ee09f420088db12fe128431c87b7049625ca13ec2a10a0a0bec0ac814f05ea057447189cb094218e43db898b049748f409fc2230146047a09ec15f02b221dc200888682770a8417d815f02b2053c17a815d0566015c4448861049e18e443c8223014604fc3b187650f560b940e1827c815b05640ad856905fe02b4935890c815b05640ad811100c6316c056812398be183c62b40ad82b605640318111024602b4488413980ae2fa2056c55f05ea1bcc2d586f502b605640ae88d1012a0df44828909017a02b4606412382b2056c48589070222018c2b282fb0dae1ab463586cf0e0e16ac3698c670c521a84631890f018b1a4462b40958cae0312031c09501fa018a078c56905fe17d4310409580c605640ad809501e6241a06cc2f50abe16ac1fc409581f2018e078856905fe127c0ae80f111de018c58084a1049e19fc0ad893902be22d40ac899b029e0bd417f81ef0806036404a829d036e28aa06cc15d11de057c45a8159133604e415f82bb0a7629f45668001000606444f14095812a100c0f787b905ca045c4f080d8812b07bc09e813b05ca05844f0809480c719fc078815d11de056c0af88b502b2266c09185650c2e0e541258241048e278c5668ab10d0e130c57f843f080614ac113815d11de056c49c81591336053c31a86530c9a2bec03184ff09360eb233fc0f10ad20bfc38d849fa4d62bfa1cac0f10d8e185c33f815d11de056c49c815f116a05644cd81230aca0bec0a782e524ca2784951849f13c6000c1ca8afb0d321a9224fc0f10d8e185c33f8123093d1b1e0ac899b02b60b0c15d843f09862b3230bc15b01e224e40ac899b05ea157c14c82a11562185c031449f82ba23bc0ad893902b2266c2b2814f05ca49944f092a3044e1a6457d849b01560362002c9e102c2127c00246998c6a192c03185050dc519fe0af88b503de1a1c57f46798aca0564125824712c22624329822685bf159417d815910be215438086690d4218d432582de85bb159417d867d0d4509a60ac815b05620adc4c784c3087d07ae12581eb00060b9416e816104d1185e32686f48acf159417d86a28987159417d867f0d4512ee17d82ed047510062b482ff0bee188216fc6e3138d0016002840101ba09a608a808281e303c413442dd800607ac2b380dc84d305640ad80f781ee242a091c55702b20bb40ae86a70cf2) (q (ReplayFast.packedGroup 6 0x4f2051c5df014605640ad811118c62e1c2b282fb015a1a940f08159029e0574062826f04ce1ab448089d51706148402980a9028903160f08159029e05744d188f316222c3c2908053057e051436d80a9849e27da051c15902b60444631856505f61bdc357851f0d5204044d082c100a605143ba885d0e0a19a435080a2814b01040ac815b022231ac2ab82f50abe0bb438780d90de2029405480c502021abc05640c598be155c17d815f02b20bd42b482ff05da072c5f48071004e313c1f184c511f618bc240842a815305640ad811118be319c37c80a9015b04043568aaa815305640ad811118be155c17d815f05ea15a417f82ed03962fa40388027189e0f8c262856b11f502960ac815b0222317c2b482ff188609d40808b050bd2188c57f40a382b2056c08880c51619010617a855f015a0364378809502b2056c0888c6b008205640ad8111188609d463181c10aca0bec63386a101462c44587819d0c721e4c3d186730411028e0ac815b0222319c6218275170e0bec17686f918be028c5f481d1187a08ec116869a81471bec37c80630b6205640a7815b02ba04e4354893f11e2268458684fb00aa128457b811d0bf22c22020c15902b604446358c4304ea02b406c8c6305ea157c378809503820bfc176815d0cd2010462f81d903aa01440b480a30152147c35486ff127e23c44d0814509f606743b887730f2648f43d387a301b60824052820f023d036e120822e8153310c63182fb05ea1cd461c40a3815a028c582404180c605640ad81110b4a310c63181c105f60bd40ce878d0ef202a42b98041187208842e285c70426036c50b40ad838205640ad811118d6018c2ab82ed0e1e1c342fe85f7188609d40ce878d0ef22bd4020cc631886159417d82f51872088462b86a504262ad40208ab281530bec17a82ff05da18bc05640a382b2056c0888c6b05ea157c37b80d90de204fc0ac815b0222318c17d82f502ba266c49c88ef16060b0c29585050db605143b8923d023e028c0548223156104e63358b0081b305640ad811105f60bd417f82ed01b204e20cac1ef0c2504e605580630aea02540ac815b0222065409c85730b7e170406d8a2a832b05640ad8111027e31aa09cc06302b2056c0888b0515fe15cc2d485a5189e317c2f485e7245902ae0ac815b022202ac621412394fe2a04250811d83de100c3d840ab82b2056c0888c6b0156018c17d82f505fe0bb408e85750b5215ca08ecc4f098a23ec02580991819036e0cf815f02b6013c5df8033005e24d2055c15902b604443158c4305da0bd40ac815b02220bec17f80ac812b05640ad811118d6065404a8c4302be05640ad815d04ea21ec432886b117622b429084fb058602a414c80da812b0bd40ac815b022231ac0af8195012a04e45c38063029e0bfc0ae829f188609d443d889910ca21ac45985210ba2172c27d849b0156048c45b83fb0f6e06d491e802d023906560ac815b022231ac0af88b5027f09d46214139833e05640ad811118d6018c17d815f05ea157c17f82ed012a1bc461c81a5177e013c1cc8c4f098a23ec0258c0d1886087c13a82111159048e45886af118901e622680778c5610a2031c15902b604440318c5b187e01e417a82ff036e01da04ac0950d5a1aa445d409591721abc4674077824600b403b806302b602540af8899114221a415a852109f60a543c3412380ee018c0ac815b022230fc62d815f05ea15a42af82ff177e06ec0d48123075e19d444e412382b2056c088806300ee0bfc17a81bb18b630fc5df81a902be226445081230d4e21a414a84fb012a14840ae886305f60d6c2d784cf0ffe1db408f80a3015202ac44b889f0cb2088a091c15f05ea157c3798c6b0d5a229203bc06302b2056c0888c5b02be057403b8123189e008c09c8bbf17360e1c623821b18ae04f62c08c4a8273008c0138bbf00ea2fa2091c37902be056c17a82ff06b629cc33a40d7891a153203bc15902b604440318c5b187e01dc03cc1a7187101de031815902b6044461f80950ad2157c03b8079189e0ebc1dd801f17d101e617f82f5036e01dc0ac815b0222018c04a80d700f2009c5f4805506d628a206bc02717d201541b58a42814f029c0b3407982b2056c088806300f2009c5f4407980c605640ad8111187e025462d805303321e3440885bd0d5a01e42d78c6a80f305640ad811118d60bec17a82ff05da1b5c09186d280ef018c0ac815b022230fc04a8b87029e0bd417f815d02722efc0dd891f11d228e451384fb0a420ad414a813d189e04fc3538027099e2fa43ff87fd00ee01e43b683ed0f6e035c08f413f85ea157c3798c6b0d5a28fa09ec3bb028a1dc491e80a5023d04e661f801f00462fa41dd8c4e824718c409f40d98c5604fa056c0a111f50256031815902b604440568095027203640918195027a1aec2af82f50dea316c61f81bf0352008c5df41bf8aca1c1c17d86a318ae057c0ac82f505fe30e40db887512da16742cf8023177e00c42ee894d188d06560ac815b0222018c04a813901b230fc62d8c4f027a1c1c0448c66824702b4091829501b204e404a815902b604440318c5b0aae0bb41258c5f0e2218b436985af189e30fc0ca81bf0b66078c5f4801f02b20bd42b4855f05fe0ebc0dd896483c70f0c0e581e2837f155c0af815905ea15a417f89c71116) (ReplayFast.packedGroup 6 0xd8a14bc33d052b060408442938472093213ec4a308d109c60c08165001a09be39d878084db1b6435a42698b7a099e404877c82ab04fc0aa8e9481f70de456b40f58ada0f3c30c86030d7a1762077c56f04cd029607780a5120a03d44c440a581f60292077c92d156203bc4c1426788e6140421340e181be0384063817502ee07cc0c9426384620bf40ba424f8a9e1544234424b831205d2123c56f085109063488ab4845f15bc213422d82ba056c05c42279d6215fc75c4223847205d210fc1f5012506fe0df8e8704223ada107c7c7061d05c60bc822b02e107ae2c08eb083cf162c75c41e183663b3c2bf8eca8367162c2c08ee2836306cc0d8804683bb161c0edc58b1dd1075676e857d1db106fe10982191d0506ee758857d1d6906be2c08ed8835b08e403f848d02462d920cac56f04721c1c07681750d1211ec113418d831a3a6c2be8e98831b16240c641918b123b720c7c78102c906362c18ee082d711d421341618a0e01320aac5831d95053e0cc816b02c50516233855908c9050e2c08e8e827f163c2c08e98827709d409d413d84ea066a09dc1a7244a1d8209cc3d516c9048e300868e82430284749411d89de001208dc4a90655046638c851a822f0d1c0ed4085880a0212087c62b10390406282856281f315e422e831e81ef063c17c818c81e316ac2d040ed8c5a490a075c62d05dd0376208814281b70b5c2e140d984c6043a062c2cb083502b62598aca81530cf418640a388160242042c55b0ac2101c18e831b010715e4231407f847205da038c1f103a5018e25686a4808307cc166816f03a50016020800501fa001402080f3008200140ac815b01f2241a002c15b000a24e4020815901ed001602080630b620564062869301da028c06c800505b609c41348071094201fc054869505262144605808500820314076815902be221434980a301b20014159897b056203744c7407f8082031434980ed01460364002826900e212840ac815b056e10fc159897b0562263c136815f110a0a5403185b10aae053c2b480db015a100c04184710ba226ac018850301d620940b087e7101601fc1c483c100a20d6c4d9860107d103ae0af8159110a100c17f82ed02aa06542cf85df12c205bc0ea4083880600bc0d6879d02c2020c06ec001000606444b040db82b2057c442815b0b92172c4d5804f00622f1a06cc15f02b2010406280ed110a018c0ad871b0e2e02b44e385c90b9626ac02780311709028e0af815900820314076888500c6155c0ad82ed03ce07840f7847112f602b42e085cb014617dc38787110c5a1b4a051c15f02b2010406280ed110a07bc056806302b6079c23885cb01521b3c09d8ccb04e633d2002c1590082031407682950d26053c0ad82f50abe00142a18547092a126c25089c1137a01c416e8679087e0fb416f86a70d0a192c378400582b2010406280ed0d26018c2d8815b000a09041278247131e01c44c484c3087e028c05486950d0a0a4c425885701b2148c4e086810acd036638086690acd028e031856505ea157c14b864d0bde1bc2002c15f02b2010406280ed110a0a543498565029e056c2b487b507da4994172879b0fca2b4442a923d13c200144d480db03d6036405187b90a06045c27f830301ba26f4000924c8147010406280ed02b226a40af8885052a018c2d8856905fe15040518613015a188c07580a90dca04ec2fa85f7092226ca075c15f02b2010406280ed110a0a5434980630b62056c2e585c908e226ac01781af023615741c540a38a8201440ac8041018a03b40af888500c616c42ab815b0ad20bb42ef83c913660fa41f5835b0b520ca44e08523087e1c3c388862d0da6028c4d58031071103660a780c5052a499406d83ed10aa1ed4568872f02be056402080ed110a018c2d8855702b60bb406c807f0a8200bc0188471060617442e680a9015a1b940ca86a70276177c38740db82be056402080c501da221414a80630b62056c1fe8403060602b42e485cd015211c4017812081b31ed43dc872f023201fa062c04102b203ac4cd40ad82b2056c4a880ed138502ae2d28af480e301040388b00815301040ac815b05790296076893080e305640ad86968083018c0ac815b0222010403880a50bdd01c60ac815b022201c2052c70703b9028e2d385cf0d7102564468031122901c6633857f18ad01060ac815b0222010461f40538c5e1214215404180c6155c17680a50b4a010405180d8808305640ad811100e231ac2b2855705f60bd42af82ed0de2318c0208c670e1a1a8462b86910cde2de2020c0a50cd205640ad811118c60bd42af86f100e231ac02085df170e159417d80a900a602540f086a5027e05640a7815d133623bc5818b0516020b0c29586db0e0a093c92b405382b2056c088815f0dee310c13a899b0d6e22d4029884901e22fa49068af307b60d9462740a982b2056c088813f14f901c617a855f01561bc403840a395ea1c32038c15902b604446358071188609d46218c6305f6057c17a8c390442084c4564071814a01040ac815b022231ac03180a3015202b40388be8815b2e1c2d8856505f61a9409f85df02b2053c0ad815d12ea23ac494852100aa13ec53d85f5024502a60ac815b0222318c17d82f5187201c45f480531886088413a8213130501c60ac815b0222315c0af807107c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c0ac80d702be05742b58469019a14a400c846b050a10b401480490042009402c855f0ad20eac2ab83e5045201545f98b9517f62ee41c0830280ab157c2b483ab05f6057c0ad82f505fe0bb402a817f179a2f4c1df85ea80b3056406b815f02ba15ac23480cb0a52006401485570ad200941f2804100b113ae17a82ed00520a0a234c0d708d205740ac80cd090a0a22142c2f505da00142148631050911a60ad815d089e02ea144c09905110ef61c981e88513162c61940d781ae0c8c144859901ae0c8c05083bc851315942ab815902ba224a06bc0a11a2a035c144411d823a00a40db411d8aae04721decca10b1e34521dbc56b090a34921c4c3b7124901560af8159117a269402a8b128607057c0ae89e911ea000c45e422984520ef467c42899a8a15fc69c40598aca15a41ab822900b216045ff4229877a340c19c8ba2836f155c17a855f05da0a14275800480930bd417f81b7036a01242bb822880930bfc17a81b5036e0124114c0210512169c2b982890aae157c31884ec81531d340cc404985fe0bd40db85750cf206d40cf82fb02b60bb40ae802108d208a461f80490176025c6094049997e057c0ae842d0aaa01243c080190f8a02a45cf4229833e0bfc17a81b50cf206dc2ba802108d215940af815b0abe05741148c57060602ec216845f0aaa01243c080190f8a0c342b583bc8607025c6134229833e0bfc17a81b50cf215bc0db8575004211a42b2815f02b615a40ae867f085a02ec114835906a6005c0bc81630efa47d41818439085e308c21384810afe30ca181cc63071233b2114c2fb05ea08a42b286a502be0bfc0ae801903260c0c6318097185d0c0e21c8b9703020cf44ee863b13d901262b2815f0ad2057419983590606012233fc19f05fe0bd40da8679036e15d401084690aca057c0ac856902ba033433f856b090a0d4c00c83bd009206042bf8bb48cff155c2af84ed89da19b2234cc3902b6057423480bb012e303a234c56505f60bd42af8469044208b233cc2ff05ea06d401086790cd915562b2855f0aea059c2aa84688cf3311c2ab855f09da05640ad815d012e306c066841f01750a262ab855f09e20a2233ad27d08721e0a339c09f19bd19be2168ad68aab082c116405982be056402c4289800a0bd41768288877b15545d683371a3101664bb83bd1152016443e43bd82be05641de466d85ea0bb400280210505198e911899485bb057c0ae82dc8cb311541d185b70099115622a845b009912be1c09204819f12bc06741f382ea07cc0bb4653974a0d4a326c6a50c4602ac935464b84f209d47c2462189461444026461d859e034220ac0ff0299080620a82008c33186467f8c210872350230cc619183210cc6854619885e10c46164617817e02ec1288613854e0882308c4851445112622480768c1b031c05e45fd839e13021cfc39f033117e605c80bf0a2604ca064c0c90a7a2b4c0bb43eb8cda0faa100c201012112c6258869e8baf0f744ad42ab8bae174c15582578a221bc2076c0eb04ae03b22fac507094614b4026407b80f60c7a2f8c58120d117be4ae86628bd30e041b1407b864201ec2144355863e0c7425183548bcf04a405d45d18142418227fc42f09fd171e0b485c685830afc160411b8966046a2e7c6290b4e2c9a2e6c6e90d95172e19e818106e9001e00380388b8f160c24845c387aa0cc21ebc3d7066117062c291788b7f1c5438b86b28b6b0dfc29245b38b5a1d622d0caa720a10b5e16b87108b3f0e0470b459d839606722c8c381034a1492143c4c504ea48b208ec2ed0abe0bd4143811c8acf0f5c5b2426784ce058a2b1c58d0b1247322aec55d0b1216147d1455d9ff216347d0454d842604ea2a3c5af24a1150e1da8b648037152c00d42cb85961c422a0c6650cba097612e828a8a7716bc31885728a57085481b4523891a0f9a290c56f091a1a2a28fcb651dbd092e118824a873f48cc2dd42b1873e0ac2267c4cf0731146e0d381988a071e2414644ff88723cba27dd0f10aea43d2267c37f1531130e3b687f8897b059c25dca990f01121e24384ad87ba0cc2254c4d70dd512860d38838893706ac24d449f9f9e15f47e9449b870e04541fe830e87170e2c2c1857d20f10e2e897858920e9004e1f383e103a20d9c47e801307162cea009c3e707c207441b388fd1676004c1964495869e0cba248d0f30b1241a223dc27721b911de23b832e84af095c35242ef85de4092238c0f103ee187431244678b02455a232c58f0b0242aa22cc60d01e110fe7bc86151e41106e7b985751eed10060d4819a87fb282c01d43fba25a15d489843f987f215d42bb915c87f345642bc91c687ef46fc2bc915687db0e1c0d5803a87c7069447643db847223b2051c1fd01450b6600b82d900390ea621883a8879306944188654875b0e1c30843a9885e3cd21d3c5870b0246f21ccc1a711990e562c78581210d0e2e0fe82fc871309cc0cd437d8b0241d21aec07300310cae2b683f4860705e400b42fd82e605dc129819285df15dc82542e58b0e16048b142df867a06044a642dd803229a400b426784ce16ea16dd2290dc10b362c78581200d0b0e0be81811b2507de2b6870703ee03c2160cf570afa3d6a15fc587057b16047ba42b789461182158c3a700990a7e09280ba8323064474b429d84420a9c05d42999086) (ReplayFast.packedGroup 6 0x6ac2bc91571b7e106c1678333066e45f4196848d2382001c1ea85852379001e199857922ae0cdc8be832d076a41240d5919d15320d843c087d902c64864003441b8af2455c1c383f98042398a167d0490af2455c18585970f821f1c84e91f5245212848734135814235cc1c3830b15521f0410391f50336365a098c3f900521aa404e80a1026204d41fc841b0aea15e42b68fc31fbe3e240118e05070e0b7c6c284551762009c167814d0a7a14cc2a7855307660dda354c09d014204c41fc841b0d523e240d580231c091aa601483f8883715d40148fe087f304c42ba80a10836467c04e8fe1237618d41fc80211cca0e0450486a38b0245fa20dc1310af2028404e841b204a455c7e191510d4606ac0108e468d4702740508fc30042391c1c286a30f022054352c6a502c51a8e9068361076a009419892471d7d106e09880a1013a106c1bf83871fb2140e0108e5a883704d409880a1013a106c351830b0f821f1c40492290a0628247ec919d207a008472d81ab129a1a962ca85ba8a0740bc8be850312864342351c333065e45f419e85039b663f3406f845501fe02ec32d80b8883704d409880a1013a106c19b83351b7e3f7c8ce80df08aa009407f8ed901760efc2168502883704c418587c10fba1a8c20d83608d470284230c5812339106e09880a1013a0efc2c08fdf004a3b6209ac1310aea15e404c80a11ed23dac7a4841b1ec20dfc504813488370274050809900523bea09ac5811ea904c634885750c6a026404e8131083604d42c08f58826315bc21586910af204c427284611e9604d42c08f4688c315bc213842d085612dc3489207026a05867b185811ea504d62b78161085504c62b7869108563bf42c081611df1020e041846081670b9c0598135004204c20ecc2e705e60762350c34b065907d60fa80908d3f14bc1f4469b85aa1c3234cc211042a3e42123c447048e0c8234bc2eb0e19091e22382468d2b091c18c469386ee15b419043558352059c3c0877d241a47d4404867906c50b86244835484930f541bb9241072e0e3c2e28331065a175c252804c81030b8412480808d2318ac22884268d1300840a64519890610920f7c1ef0a311a1e073804d04aa14d406940d78aea035c32e467d8a1e100e206804c851719f4145408188060202342c6870d0a43540d58e2a8d0f40cc70881a920191a160d381a51ca11a0615182c7008d099e0d583850c1e099a33fc0a1013e3eda195c321174a0caa33cc1a910521ab40cd46738d6e067437b81c103090d7e244804c86730d7c19c833d21f119c62c090f68cdb163c86d4667879e013230ec61d0299146628c8dfc8cb33c3c0d48de68c43199c812904f08723c2a2fac0a121d917ae0508f2e8b331dac08f456b813e3bca27fc09b217110ce27f90c708663ca21d4c3a9219515a689380991edd15962b28211043244c22b2cf7704263d022afc19b0f1a1de44ec45578ce2428a2aac0a120ed15162c1858920ad14a605090108a3300b428c81ef03523e0a28cc1ef1f1913b61dd8fa883df07bc0d581a51f5907be70481a71bfd02060f78080800b113c00244eb8b1646ca274c62f04721214069810d085511a63e392290f8247d41e4414982920332231c38106c1115606f80cc88a7061c0c48046855b14641568130880f0d146c38d8d042a35da1a2c3451b5208646bd4345842608446be4315862a0d1419743eb8a6a0c74202835487cb18ac2268004878b0bc412c85f887773fa413a8fb8800b001421340f1880e1044078426189ae013203dc56f04c247ba002c00500f5006e002801a86ab00141aa43b7800a11521a2c0050c410c0e002865885ff00142fa42fb800a0faa158c005056106c600281b085eb001422942ed800a0f1216ec0050a89045e002811680fb001403e406f800a01ba034c00500d10136002804c808f001402342618906058600283310a5e182421380ef02c1018e11c81750d160984327806285130e4c5d2428382921ccc116c0cd04aa039a114c34b0cf506de2d3925082bf1cf43f1415d8aee0c7a0acc3930b52174a084c1a50e4e195206bc5710bb501662ba8b2880ab00640bc8333021101263f18360800b015406b80050cda2f2a002c2f501ae00141768049004a0a0a024c04901ae00141328055196631c45d081a503361e343bc892b19c50126024805505f6057c0ac82ff02ba032c10d80170082062c03f8058823b071408e417f834a483a024c55f0ad206dc01683ab009201540af8cb319b6333c6388bf125020e040d2817e836f035c275800482b72484018889e823b01d40d2889481af05640ae80d702b6033206bc0d7023a06dc02a8229199e336c024822d19650a162bb85da845b0154638856505f60bd42af8021179606941428379070a339c2bb85a7174a176c3748221045a118a142c4b700aa0d8c3ec92190072009425b83630fc61ca40cc87d92432057c0ac815d17e2253c1dd8ba100ae259410d834512cd047627284e9023908a602a80d700422f2c1838cb302be15a42af804919b60eac1c0802517e231c40d2928102ff0b745d0415b80aa15ac242805980b2335206bc055188619cc02a856b19aa05640ae80cd090a01662c58cf080ab05740ac80d7019a01542b583b70afe346202ac0d700aa05640ad815d019a121420f80bb0511015617a800505da)) (q (ReplayFast.packedGroup 6 0x2848be802104d6398a11ecaa902ce0c9411e42df84ea470a167c0a12092160401680a1059e40bc0108e15070215fc504848d20a10b3e014884c857f2b6c00c426d891a08e406880d90d1509ae1d3858b0b1e470484e8239032a05d48e1817921ce07d613a8108835b11e424a4107867a060458c402d8052041c01680a122a2467481e81ad0b0615fc84c91a5047223b486f41ad8aee467c81e81ab0a05041e0168029020e06b40fa858b0b1e4554274908283eb00a404c8f63089e090c19a41ad80f645ca083c029005a1604083807b005215bc04c8f53089e195c213410780f64502016c099020e00b40d681f504d615dc7b9844f04860b7a135c581005907d60d68577005a041c0508581237506b601680a108ce0e54016412382e6037c0d6402d805a1aa409141ad804a005c16c808b03e9048e01680a12286455c2bf915f091a2d942b7857d0b06456c0919084805b041c0508577005a0bbc8dd80211cca43a40d285830afe427c1ed91c8805b15dc04c807b23123d6422782430059041e04c81ad060a1e0490682bf020e09ac03d8f570afe160c7af80631e3509ae04c80a11eaa3da40108df30afe20342a18f70820f0afc32d81ad060a1dfc409877d108a47d43c0920d0e8a001c05082cf020e09ac010837b1cc638bc13681a70afa26540448e671c460654735437b83560e1401c880d129e015c1da8199065a0d2c6cb426d814239b4734854d1c5d09ae00380a1230645f4109857d0afe160c8c09185211a06548c3813b21a1041e003856f00f648dc2278107096e139c121820b06c60d941c2838306f60f041e1826b00423952135c51f0db209b432286b10c8209ac38a84990cd6348c93a451fa32210fe2bf919a859f00943c0920d000e15bc21f807b246e041c5fb8ecd17ea12dc273820b059e3b4221fc02501423b2476c80211bba20342bf83b50a3d0afe32d80a10a4e0afc01281ae857f02642c0858b057e113c01282431dc50afe2c7858b0b023a1421f82be8a4f196c0d683050f0248342b78099077e0d9425b8527246e10ac24286af8b021282293c1ad060a1e0490683bf101a02842c083f880c715bc2428063048506b62b780a10a4e1abc8ab8581228615f48ad857f0b06457c0d690848d5f149c354c07b072a45142bf8583229a13a484043958b02162c1ca84e922c9196e2d880070af5149e293865b0d52113c03d82430d5740c42bf90388d53196c2b780a1205e41242be904d0afe160c82881ad2009048e11c812300fd196e050865b0d471604824465b8a4e113c12185ed8b02162c82c4527813202847868f0b00f616047834305800e0264182820b04260fc429385ed035600846fc45ed8142084c00380990416149c7b78f77040e160c0b18f2302f205cc010807b004a07046fc8f5d037e0e1479a83bf1005149e00380a1020e46fc29380b901be371449581ab004239a2293c007014204940938e690356160c49581630afa428c6e281792396092c0b985fd039a011a083c56f246e113c08380c087e316c42bd430582ce05940d581a70b62001c2b78099014215ec29380211c5e48dc2d8857b02f20c140c083f10a4f00846f443f18ade008471784dd09aa113c213848307e2037c16e43f18b0235c2182c3f100420c1473143f1804237d2182c56f089e109c1218483004239d42c58e4e859f1b643c0877d0efe4834422881306ca0d8c13686b10c8a19041f88527070609ac2f684990cd649d2098c44f0e61001e1678305000e04c42bc8483090a196c2bf914c859f0b3c18280070262027424184850b0215fc7ea465b8b020c12167c3050b020b3c098800700520c1432bc57f0c9f12142419178859f0c14167800702620264327465188a21cc2327c37f0b0215fc2c18483090a3d7c81c90950096008425b8e5706c606ac42190da8b2f483450e4305800e04c42418007026215e41829145090a162c8b24305800e04c404e83051f9e12142c58ff089fb2b6405d4305800e04c4014830522e6121419ac58b235d0c16003813101320c1422883348943162c7bc4305859e001c0988099060a0cd67ab858b090a3de2182c37f0ade10a425b83630fb21ef49068485066a463c1828dcd0837037c08380ba866b162c3d990310732434a167c007026215d41678483090a462416fc58b23a50b3e00381310906001c2ba81310b021214016c57f2325001e2ba80a1000e46ec35180070aea028409891bb091a15fc8e44007826202640508007005a16047aa8105891a15fc7b8402d813a02840988007020a04c40168007004202842c08e4d091a04d62bf8e6a805b00b4050809d000e04c4082c5811f9a12342bf8fe6805b001c2bc80a1005a409409a8dad059e041209ac0a1026a0b3e1c2802922a104d60d5892b0f021d144a780251d7d00b61c3810500520e1c016800701420b3c20d858305be364c6dd81351b2e0e6419a8a991b65106e81e8d8b067a152403a80251d190b3e05082ce820b00b42ba85790142037c014830903720414167c1ab03524042082c0a1013a0b3c32d8657146a02ec083810501fe28fc27e8a39144e259435682b50ff50b3e05c8a19020a081c51340078aea15e431a8099014202747b48fdf22ae41240108e630356001c1c380df00520c240dc88e90e0628f43278651017d001e0509049026202747ef80211cc6) (ReplayFast.packedGroup 6 0x55e1bb802909dd054e0ab81530c3221ba346c3d907e91a2e37780468867187406643a988660ea487640d981b20342337cf0b1ede084c79f46679c5a39740d38e1285470a8c153891a85b708644af817d05b620ba1c6c38d0099024e377865d037a1982033c09300ce07f40b945cd8c52169c2e642ff86ee0bfc198435f8c5e0d7a32dc3cb0da1049609280b88caf11f4223804c8c9f18c4002464181be032a0cbc0d1032e1a2a309c3dd0ccd179e2f0821f06590b46287804c80cf102c03341cf839e0b8c1688176855b013c2ed80210559165e31892408a8707c401181b488c714cc569431b86360dac196435f89020c76215826f884e0cc4304852f0a0e1404026421f8a6a0c720b5c44502d5019e033821e84a306940cc42078786118a0c7c25104760b9c110408d83fa02320a0c32d06620d241af405584de002a004c5810afe160c29380a1001242348c2823921a2015481740e3870a050202ac8ed034a008472640098afa15fc2c18527014200240a5848901a60cc41ee80e28013028404c80070a4e160c2bf857d001212347b88029234a42940108e6b239a43bc23c80e120a211a402a915f09b601341db85e680ab0e0402a830b1532081c2cd818e8013002439983e701c7428411c91cc80131824198800900520fa2004c331076a0cbc19985c301c6426478f8e9700124214300815f8042388a004c3330c120c0c2f08349076e0c847118d930b2e0de403a80d506c2057c00440e38b860cc41da832f066618242a191a51ee23b7c0108e6b01c618048af8349076e165a300c381117d165e30485e70099038e19883b5065e0ccc30480d501c6037c02684b51b8e116c03a832100120de456187388a8708e403f833f0bfe18043ac80d90d19149e050809d0a07160c2bf85810afa3e747f38fcd1fc6123430a8487072913ee03a8140863b0c7418f8405076d130626b86c1009a1044301447f865e115406680e306b10e5611c807f15a6034a14acb63005b281c5b2400d828e12d2003c0a1013a001c006802d052a01ec006809d1f9e163c2c58f9f00c63fc21c1c58b1fed0d762c28fd286a7130411a82d301950c9605d842685bb162c7f3402d805a3f7a102c20502c90b0e06f823c853b16347ea40bb81c202fc05d854b0c250a56006800701420274016423d803a005c209835282c3037c2148427017e02ec23f82a70a1a088412c82dc820f038414e80be805b15bc2c1857f0b0200b47e68f9d04da3f9a016c07b1f32018c7ea400d813200340148107005a01ec0b0408ba07e15fc822402d801a00a4016810700f60c94816402d801a001c11e80ff088a10b401280df0042041c161807b005200b4183808b02f205943bf8813052a288c192917722e6257c3274295858600b4183800d00f608f401080df004a001c07f8445011605e40b2877d23ea041c01483251c96433c8bd813d834a04f2045c01d002e0b640458352847b08f40068295020e00a4327807b00520cd62bf9172852b041c161800d00f600a4016856f084e10b411e8db122e60cf414a902c847b003408383248247043422a4107805a0034161810700420e541c081230702162c2c09059047a069487b4107801a01ec0168021020e0cd42c18e4e866b160c1c0807b0b1a463c091c56f090a0e0c12141078042001c00682c3005a026403d833506ba018c24a806300f61aac1c0806300f6069409190d3020e13ea091c1231e5513ee2bf8db68247048c07f81790cdd0d767109003034a419219ac07b066a388478d908f20060e040b3810715521e046c883330e8a037c1ae8038866b01ec0318335092b395c2bf8e4e866b15bc24a8334897b3d7c24cc57f1ead0cd603d878102ce0cd224ac3810f8a48344b843f18f8a165a1f1c583231d0b0e00682c307c601ec0108e4f0b0615fc71080631cad0f8e161800d00420e562c0858b0b1e39d42748e24870710b4215837b896e4812161c2c3001a01ec014837b22e6160c2bf908b00c645e21bdc2c3001a0c9601485810b16163c8d784e921350b0e00682c300f60c9419ad0310b0615fc801806320710c962c082cd0b16018c82c42cf8b164052161c02d040e003403d8307000e084c1f882cf034a0b0a167d0d90b0213ea161c3810ade16440cd84b70f2a10a43e288e684d7400c2c19030820b160482d400d805a001c0508029059e09ac0068213234600847348381237e2824246857f23a101561c081a515390036050802d059e09ac0068055020a001c2b783f9058609b401081348587015416780a104d600b4006810507f2008405085831c4504161c08325020e439a02ac00d04d60b3c016830701420414010805501c6037c6b9838115321e040b28dbf096a03841614105801a09ac0168099014200846f983811ed204145044055801a09ac167802d000e028401080551ae6365c192c381034a12f202ac021060e009407f842d0a02117c2ad812901720afc16c809100a90afe17982f90441003613582cf005200b41838007013202847b080211cb600346dd80df004a437c0d281670f021f1407f842d0a02117c186855b06660afa07fc0df017602fc09380ff04420944065400da33a0cf40c081650ef61cdc2e5800d1da603540a4848d060b15fc8d2426b814209ac2c082cf0042393486885830afe42348c282ef84720f8a135c2cf000e))) (q (q (ReplayFast.packedGroup 6 0xc203892e823322cc463888102322322001c03100062352052c0a50236101c354862111ee000c461411b957a261455f8aaf02330ad408c40a593e2277c4478621068a01d40df401b87aa0cb42e184a50b5a4904052837700360e5c0b7401b87aa0cb42d69241014a0ddc206801b07ea1c2408b40a587aa0cb42e184a50b5a137c260401b804606e492083d50b5a0cb420683f50d86009c014846d00460ecc28a851705da006c29d800f028a170c1a084a701aa15a429081ef014a19bc10c821481ab026c050809f1de902b686390e920223ea424d8f2e80e3026c7a14035839a098c023401b807a003e1ea8035004e16b4196837709ae137c2e184a5009a1044301870b0c0e003c1a380f100520ec436085730d7a006c2ec807103a60be411d80cb01aa02b2083c58321cd02b61ea80270b5a0cb41bb84d709be170c252804d0822180c385860700460d3435e801b0bb21b042b9802903821b241a38333041602b4083811a815b009c08380071c7242e489183870159041e050809f1f0a36041388fba80e307341318047043a2a4c083401b803601c201ac03507aa0cb4198848908f2103408b8358825b027c0508f84823742148638dad204a45640bd86ee819f1b1c6eb86e71d1500d600783d5005216b4011832d0b860bb4252840d0696038401a804d0a2e1e5a01ac54f05ae182c29b84fd0766186c2e486cf04b61a02007c3d5019e0b9c17982f1006a02fc060811b025a003c0b7c32d06621224201400f87aa046c2d6802706ee137c19685c3009a104407886070c06031c0e986c1001e05d201ac2f107aa00a42d6842d1592008c19685c301c21b241bb82ff096e141c1a3834d01e2117c457864d006a04340b781d121fa027c7d941d1814220620b7c5c308d60f541968333061a001c3e187ed0f8e48a420e91211b42406c4a19122821b0a2c36e40e1865a0c4408640cf819e0f542d6832d01c2196c18882fe81c3033c1ea8ac90046170c1968333005217e421685ad004e0434364837705fe141c20880df08be181c31a864d0c5207042b980e102de0c343df87c10e6e47d40e881fb0517028404e8fa883f742ec2c1906083a30744363819883a307ec0e880071c0226ec7de41fb83f626ec28d8e0e83f7155484f41d1813a027c8908da11c72406c0be833c82df05bc1fb852721f905be05086ff21fd04361968ac9081a0bb4159850f08fa14dc1d985cd08bd033e1ea80290b5a030401181330c7e145c1bb40ad815a069455440ada0963a3427d8d8a810716b437185c2810344ac014809d1fd100ce01991ce80731e543c68745102200e404085ba80fb06949148840806715f48e1400f8d7a00cc03e8427001e0a2c330407d85aa0dc40e8807d0a6205bc18080cb01a607ec19680e1015900ce29f82d506e207440b78507006601f406580d3019e0384041403389ce107c01980d280fb0434231400f8a7e0b541b885f703a214c4180816f09ce109c23a80b1006601f406580e1015a003c20b802b05620e742bd465f81be064a29fc6c50ae507ee065888301a5033e25180ce806b18a4376865e806714fc0fd81d115a500be017886f00662512017c02f006a230a37fc58320d9028e05186fe8dfb069c3e844158e0a1c0437e8415000e15d42b7858304da387a382c6fd000e1c0e2bf8e4080cb01944eb40a38afe160c7134065865a208c03280a2882b1bf42c080071c69096603186fd0b061604710406181be208c00e81fd00c2062c1748259082a02e2380c0071c791bfe712858d1ce91bf60038e3a82d705ac16143c98f021e541e446fb9056094225dc3810976195237cc17905b10fee00383fa8def1f1c50e46f588a605ca19ec33d06e918f61e181cb2459175e22784510af5087e196821f065d0b862eb82e08c7716bc2ee4639869211cc19743d987b2013231bca4f00b914862908637149618f453246378c7618e452645219442287c31b8a1a88ef0d2423b44bf84be12fa1f0d1250afa44820fbc3e103ed036624680d90a4119f6174819289a31344026464d8c52016230ec48d16ca115406f853d0c3917be17882f30c9a22ba2f3c23901a50b862f0834b05c20214368452b8302059222bc4570bdd09262d782488543141c295410185420402049c5750125175e1a585e685470a9415141598aee056216bc5ab0bad0ace255867c83f714fc16b40dd83f6037210bc0270032008c56d41df834e1e043ca816302ce066c0cc824503be084c10b82b30f5d104e209808e84a7064c07b825302ed1bbe28d922302c91ba62c790d28d8f1b1c37381a71bbd182e29a85370c151b9e0d281ab1d451b96129818a8dc714d429b86028dc31294209804c8dbf02848264659834a35ba295c41f24dd02be2959111015e405a2ccc58123ad0c2620680f90611141632c81a5034e37da080c1010a0a1662354c6a9080d14ae295821104263d72295c52b1e0d1b7685c86db813e3e92366cee51bc20e1c76142c785aa0b1c36642cb8a6e0b2a2b0c0a101363bd21d5c5590ac20eaa311c1fb0c45137626e804c8dab135422584248d9316bc27183768d8f37540d48e908d770e4c2bb8bcf07791ae6317842a8d1b20341c280750fb2486422145538aa616b434646b78c5e2ca21f2c57907c91ace0ca83408d6306ac4ab4215a09e085480d46a98302159230cc0991e05) (ReplayFast.packedGroup 6 0x21e0438187002d07c62c58f7e83df08dc02341e981423f9a0e9c1a7034a38f20e8d073013e3e5a0dfc483027106d6073825523d906a628d92231285067e2d4828482df1a841a585e10796031c10b415b9b2636fc0be8d8a81a7123406941578b5a0ddc1e683d882a710441de41458aee04662d482aa81df120c227822f0641024e077809281eb0ef430f40ef88820d2407783188127046432d80f5005e0f4c0494119814a15c4213832f068e04642154139845a034a08dc11b081a0c441a484dd084904be08b844f0a1214bc939411b8a12143c2124119888200ba086c10d216a11ec7d3410d8232043413c911482333ed413a8fd6822f113c212411588561094315824e821b09dc13990dc814b043423e8473014a0f2c1948657005e1a52086c6d108fa11cc0528657005e1a4a07ac65b005e0dda06ec0dd1cca069482540dd8352029c70a40d78af218ac2a0850b00f1031622383a2815b0d1c18c84050da102961c8838c8127091c026408387360d440f440598c560162040c243090a10b41bd86b880371f8c37b400f8c5e0012001c5ad07aa003c19681390106000c19884890822131c34b83f4801f0f54198847909120cb409c808308220134014800f0b5a0e5c1bb82ff0a1a0a241ac879701ea0f54198847909120cb409c8083082201342d6839706ee143417f828906b21e5c28584b70c36008c23580290666003c264801b0102026c04f8f00810310442ba86610bb617bc0da401b87aa0cc423c8489065a04e40418411009a16b41cb83770a160bfc30d802304ba006c06b80930369006e1ea833108f2122419681390106104402685ad072e0ddc28682ff051204341ac400f87aa006c19685c3094a16b41bb840d000604e42448095001d00d62c690ee803702b400d80a5004600a41b785c30a5a000c277850d0a0e03142ad830707aa0cb4252835901ba16c42d6802702721e5c04186330c3608042b981b5082a02042fe845302e6053401a4081822a00fc04090e7075243b48778f2f05b6419a06ec0030052006c05285c30a5a13bc2ad830707aa0cb42528359018a142c283850d01ba00fc157810d8f2e00f2040c081034a11bc13c83ba81bb0f5419685ad021a15cc06e81390105043600180a5018a04e431940c5800600a405285c30a5a13bc28585070ab60f5419684a506de008c2d680ad0aea174c2ed861b036a17bc04940ad804e000c00d80a50046170c1ea80290a5a13bc2ad85ad07ea0894056846d037214341b780c5021a045682485272035043601f80a7021a0e1c513849d09d9043671180e18b06398a062c0270006006c05285c307aa00a429684ef0ab616b41fa822508da0c1c19684a506b205d400a80ca815b39948dd904b21d2160c0d288ed213d029e0d581a71c5d020e00183d50b5a181c30180830d35006e00d80a587aa49fa017c4d909a1006e00183d50b5a006c1bb8029065a170c252852d02ae156c2868507005e0a241ac8fc30f2e025c7a4402f87aa16b400d83770006170c29681570a0e156c0148139005e2b1c7e1402f87aa16b41bb85c30a5a0cb4001832b0d361c3430382eb0c49006e1ea8331014a0de400183d50b5a0cb409c84890046103400d8029218e45648b08e471f8606a413c819b0f1a204401740a587aa0e5c198847902dd02561cb838f0099003e00783f4805f0fd434d88008037045c29b8552801f1a6c386860705d6103a001c00f07aa00a4011832d0b860ccc001864d014a03140178095014e141400d87950f8a0c2c1c38df3013e3792053c56b1e5d02561998029015a10c405390111c5e3ea41c381ab0129029e2188333005203840d3801b0f1a1de405340e19c2a3e241c381a9012b045404a40ad8c760ccc014830d0f8247d4056810d003718ec25285ad0336066413281c10c0e1044254801a815b026c056402f818a000c32680e1005e026c87440e18006193400780c500523bfc04f8f6a818b170c01183d501620384364402f804616b400186290ae61054052864d037218ec1ea832d0b8612940078029004e03141bc86c906ee137c26b82b7025e0134370834d005e056c2188dc11fc23b6c03a811510d100be0d2802f0862412a062c0230006193401480c5021b025c0f740c58b5a000c3148573004619341ea832d0666029418587c10e86105401491fb1f1a2aa41088fbc814b0f5419680030c9a16b4314857308e2008c31d85c3094a003c01480c5069a006c26b84490dd60ddc1328379021a026c0528f4e821b45647238fc31e92431c0d481151582066a062c3d5065a000c32685ad0c5215cc2388023037218ec2e184a5001e00a401383590876156c20886c906ee04bc3038603018a1af41d880f522b2391c7e18f49218e06a408a8389093903d604f809b1ded02b60568e2e803701341d9852d06ed000e1ea832d0b8612942d6801b0006196c189857707ea0ddc384826081e315fc7e240a58afe3d2a04ac3fd061500c62bf91568007006c2b783d5065a170c25283330046003c01485ad004e15ec2d88249082a138c26f836f0542135c370812f009a054c1f78411069a03c407a86070c06129c0cf854303820ec40f880c5051e0bc415280e7032602940868003012a101c08c8621122e00c444841198caa1dec39b8375037d000e0a9857b0b62000c31086a913ce059a001c1190062)) (q (ReplayFast.packedGroup 6 0x1e343a287c5241a1de42c6807322ca18448ab40e38b0602848ce8a23090a16348d740d9890a453201ac0170142001c2c780eb048200ac06c87ad0b1243ac1a0803481b343442cb831880e706941c085e902ce00ec187830b09ea084c106811f092e130c21e40178722160c06c80eb048200ac88c801722421cc485d842d225a071416e83750f8a47dc87f844d089e159200bc0d901d64464120802b217644b40e28265034e0dd43c6820b01361de47a0816313fa05e46d180df024a005c71d807301c50e462c18eb081b3160c1c6862d071219342c7910b01b22ca21c6c58307190e3e2bf90c0871b1634899438982d20e2a1bdc5e5059617321bbc58d0b1244ea1bad2270a350dc62c4911c848302742c7824106a3093c1a8420f8702083a0c5c18b05b10dbe17982bf0bf10da6241845486cf160c7ab4359812e3cea17fc63105fd0d462c1910a869b160c88c4241813e090216ec1c50f2a0b720adc16902f6056a147c62d051d081e1879203040d0d1e04b8f10868b1634894433d81323cba075c58f01d50cae2c18589237903ae01480ea8653160c8be43259f4e000c7d743198b12435a189c0a12169064e2c18fba81d7064c07580030b0616247f64311909e0172181c09f205d0bd681780030b124132176c7790a550ba6174814c85bb160c28d912c854f138c31892368543162c899428da1de15fc87341938b1e027c0c942738b1a16242c191d684cb071428d425d8b1a0f8a120c09d045b160c89041938b12160c0c94215890a3b3a0f4c44702ad064e2d78193231645f427186310a760bdc05884a303d216c42eb80971ead07a68c480971eae0ffc0ab8095812a171437141938006093c8de4139870a0d8a078c4bf032502b62c58fc0805700ac1168201015a0316050828c815b3ee406982a11f6900f614d86b2805700f4015828b1fa900f6176802b80563f040f480f1025e1862015c25d005603c411680ad007a0b540628fe91f7218cc7f285850a9a0852062c0bf090608a403d812f24fe18e43048139076a14f40268447018a146425b83650afe210c0d28e06807b03c401580ad007e3e247c18f851f2a3e4433d812f0c9612c401e8ef11f161a6412040ad815a09ca131c379064108567f182af1fc100ae131802b054e0852015c2630056085200cc34b065a178406f80190176122420583b6805702fc015826301420992015c0f10aee098c2b080f1045a087c1a385850afe3fb4009802b0606122425642d58afe3eaa131c0f1045a02fc13182dd0c620a3c16a831104ca186404c82f48623113c19242f59de6022477f42d58c6215e422685dd021e01e435f854084c7098c07880bf1faa3f347d38631051e02247e84263817e03c4131824f1f523f9c0448fe084cb09947e04263851e18c413940f181e20b54131822d01420a8611c85871f7e0d9c2b0822304720a8403f42f18b023eea16ac0f104c608b405080d31f690ade2c58f9284c7098c07842a183e6032c25f865e84c7097410a40f181e209ca069c23901a503c607882010459092624f82118b02161c7f64201890a0922078c0f104c63f9a078c2f101e23fc418880bf1f2608b415b822d1ffe3e4c7e0820105ae3ec2100c21304223ff4781862b0aea1144025869105aa1502078c0f105da02fc1168201054215fc17a420185da08b417882a10afe3eec7f9820105ae3eaa100c5b1042608447f783fb1dfa1a44228847d04010bc61788ff1049e0c462c08fd48603001c2b942ff89a60ffa17cc3f107310bd67d584cf1fd50bc612782ed8b1615fc7e742db8b160d7216bc27505ae08ac104879f0f421de48fa816510561d4216bc17502ee05e40e0816524461d4216ac50b09e50b462c38ff8856f3f247fb84cf1f6109c62c28f92845b07f4068c22d056e0344138835f1f3902d68fb80b50c890ade0fe8f9e856b15e43ac42b385ea1972119c44f048507f611981fc84d306ac1348162856316047c541fd845a07f41af8272851b149c7ef42338b06096a0fec58f01d7160c7e740d9891a2d8c06c80eb04660da20efc37f03be1f1490691f706160a341b18435086e0fcc28e84cc80c307f4030412f81de120c097927e80c319045d8853900c10abe2bb8b28855717841a583eb06590a9e050858b1f690a862bf8f8a815b02b4087428f8aee492a145c5811fe10a161bf883684ef49fc24183cf065e2ec40a3835884c3120c0f2422d845a0982139c5031fbd09c62c08f9884df05e44eb42659f7a02247d242638afe3f7a130cfa30b063fc212ec57f04b702847dd424f8c62085a116c58d0afe3e7a10ac0a11f8103460508f968197032c1d880d081a705dc5b2848d01a601b429e839481af037c5d8801f06a6032c2458688817f19fc06b40438af2037c22e83210f2e02fc153804283fb208c4eb81fd0dc9035e06b82151fb208b4124c62f048608e403186b90d1e15cc29886c5135d08de06f8bb1089e185a117c53308a905862278160840318ac2a084290b9e080206bcfdd01ae162c7e5422d9fb2035c7e584850b163f7210ac2151f3508960038596842b035c2c78fca81af3f647ed857f042902b6240847d08e615e422680d7015a01320f2c62b04de079210bc483063908561af8fdc8403142c27841fb891a2d9430e806b08a9061e0268613069a0cb2099c40505a1010e28b80430265) (ReplayFast.packedGroup 6 0x165c8dc857f236102ce0338003072d019e06480b300ce41e41af837680cf02cc064858906be019a087c62f0ae502ce06480b300520d7c04e855c819302cc064810f20420d7c2c29022821f043c1af8115a27615fc897410f86be008c087839b0cf649fc19983730b0a1464720842d08d20c32087c5852181032605980c9021e120c304927f00520f4c1b98f8f0a320bec2258346821f0324059835f0052027413840c981660324191802900462a1c04e8325021e382a064c0b306be00a401180c90b0a02747d88e0d021f19ec93f846906660dcc11b40c98b0a02747e440b381920d7c05940c9802203241af810f20861614822410f86be0044241832f06621824199869f084a10b4087830d0f8e04542c290e308d2397a08ace6100fa4392087d1530b0a4552064c02100560d7c00880c3813a44742c2911e80f707cc0ba867d15a901a624184ad0185017e1da83330c01011611484830c1219ec93f80c30c7201a427c853d025e1a1c0664011849e09841af805f002205a41ad80c9090601ec10b86090cf649fc2b8869f07d213e428c853d23da033412a823b05ce0bac37884090ba6175402288aa819303241c68010819300441ad8483095a030c06440e78b1a160c82c40c9a4fe0ed433d833302d216342c191650c0239d404e802103f9017e1af805f002205a41ad80b38906182493f869f07d214642a8853d23da033412a823b058a02cc08880c9037e08a408a405f86be00441ad84830cf649fc2568333076a017c061d27f0cf6120c114863900d210cc09781b505d2039a02fc58d0b06474c4609164809f011c0e686f4807f15f42bf90b08023093c0d8835f06b6013c241867b24fe00fc02f80c3019a12cc06481bf000208a4015809700223ce2064c483025e067a061c0c90a7a17f40a6405f86b649fc33d8069021e0d7c130805f0afe408c8828f45227a004421c8219052d017e24184ad24fe0ed4304819f0daa09dc12380c3009a14042d184b702060d9405e857f0fb2082c81182ed1b55013e0d8835b013a19ec93f803f009e01a4015404f813a0d6c015826101320d7c02f857f1f023dfc79b804f1e29017e1ad927f021e0ed41af82610906067c36a8277048e04dc0618613045614042d184b7020602f410582bf05fa07041b2857f0fb61f7c91587a300be082475382751ddd06c612781b084bb096483a42478daa0cc4197834f0c2506c61af803f036209641ad809d00560d6c12341b1807e06c412cc57f20f906c601f81b10afe42220d8c35b013a00ac33d927f06660ed42bf80210c02389a02bc80d070a26ec02b844280230964125927f076a19ec19982170ae201ec24188bf0afa15fc1bc838106fe44ec72091390bfa0f74010814d036210cc1b4801084b315fc6d5401180220ab2129c5930b2a002a123c67b00d249fa11bc8350a3107963488236835b0c8c12c419f8c1211fa06bc23901ad05161c98144830f0e141aa411b84be0f1207ac36d01e902ce28980b281df163c12e40b58726067a01fc35b007e02d42418331065e01a40978648816b00fc1ad848306620cbc1da83332176432404e802b0c02008471840a38db202d201fc35b007e028c1cb848306620ed4197833306b601a40779027117e00842cf40ef86b6120c197833100d20ed4199818722ce18040108e7680d3120c1148639023603bc0df853d00d1061e13a848303ca0d7c198835b021e17f4256870d048e06b40c386d50aca0b5a123c483063a15c419883b5096a140428c84b7245a07040b9825303fe1812087c4830c121a7c1f48551029604541b484b4814700fc1ad8397090600fc80390af04ea028c8438021021e389412390aa8147085c33d927f0c5e0ccc1da86010042028a1cec275048f06942af404f84260b5a01fd01d06b6013c015803f09060d7c33d927f03ca0ed489991350962132c13c87e10cd619dc57e404f809e0d7c2c2913280cf161483e404f8cf649fc19983b520ea013c01082291c76180487f404f8cf6120c304927f06b6019c89784ad0bfa013c08d806980d21354123404f890649fc1da867b066612d487f81470a0212cc2678601117e08c428c80cd225a38ec1bc81030362013a1cdc585220908361c084bb15361bea075c3d10da1005e00b8025041a03ac1cbc09d0055031604e80c486a3025c79c420d8b1e0d442c4820d002e448488491250a460e562bf91288723160c87f432b804a00d2106c017004a0832194c0a101323d5218cc1a507024a7a16ec0a121a10b2e04d8d7a84cb12ec720414f8702069454c87810f2a053a120c6cb05961b4a106c0eb006b027c01540178b1e00d400b80eb048200ac10687ad000e02842c6826506820caa132c583238108362c680a1000e0264092862d041a288c0028072841b02841944125a30a193c7af411f81323caa01ac58f006a047c75e80eb048200ac09287ad1d7d047e092820d01d609040158017006a099416e811f0b061eb476c411f8042047a16ec0990b063a1208fcddb1d9206941c087310ca210b408f8ecc84cb09942c78ec684cb02843d68ed2841b00d42c780eb048200ac0928e9d0f5a3a7a092c0a1002d047e109929e806b00d4075824101c700840154073890a3d7a01ac0170132005c0758241005600d407180730142160c7318a230906163c7274073838a160c12880a10f2a)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc196856f0a6a0c6c0b7831502ee0b1c56a4101801640f2078c587204205f42c381010b0e065c274819a819708e403f822303e603c406541cd8af2189c34e82b28363121403f82230bce0b4c0d841c38b4e18c43dd842906f60904288827c837f121403f805308c6179a03bc4b700ed06d62d48af483630764229419f8b1640aa0cdc58b20bd065e2c390210b0e1b7a0c9c62f047212140cb416187ca113c06f81610f2e13f42b78517064105f604e8f8e826f08e43994135813a02840148f88825f15e43158004821311745d2410781320284785407989ca01e2080c58f2011031e2c59050801b2d8c2468239001900d60108034810b0284005405f96c6017c5b240318472088c0f980f1067d002e008800b00124122005c06d06b600c40058085004204d42c180c702f6004408081a51cc5040600b801105be1f42063c0111b7d02ce73580ab1ccd02467b680ab1ee10216008800b020e419a005c091010a01b405980c7004215dc0088099020206944768009047208c411a8f6900d2087c19988af0212004c00580751db104260d280110caa059c0bc820b042605cc8df81cd08ba1a2c330400b8ef61df439b91f50df6002a080c0110012398a063c011004200248dd8e6307321d1401286b11db102ce042806d002204bc8ab820d07f102461ad8031002204bc6df40878e920172042c0110012439a016c02d017e00641a6403b834a01f41cc83870f8e205c3a285bd00760c3c2188100805b02fc00c9071017e00640168015223d00b605f80b30033004405f8019005a021c0158021004a08b41a58583013604247a0402d803202fc03083910122008401280850b060e042c6809b22663d040168108816f160c85d4091803202fc0438192810b160c71d4061802208b200cc087005604dc1a580bf00220064839809b00c23c6200cc02500420d2c05f801105c20cbc196856d0aee14d41da817d0336021426d81cf0032092c00a804f05e6024410d80c702ee07044f780c3070a02da042c01107d20194042419ba01638a485d90bd035620341c287d90ef22044352417da03638e485c8103224504de043802b004a04da0a3d0ff0afa440a09bc147010e00ac0108137017e00040be906d1922323c74990011c3e069425d838115321e043ca816704a2066c12281c303920a440c188470f5609ec262859b242505f60be8015031e0834049418f8042062e720857f1c7505f687f80150afe44120a7c1a5029b0e040f141499c7e15f471d4147817e418400a80bf218215fc85d4137817e004483990fd017e021c0088fb9026e008471c4137802202fc80d820d2171042606f8823065a102c56d401980220b842bc801880cb0d2c03240bf8062021c05f8137028e0284008903d002e00848d38e5b04ea04240be919c828f00c4050801121bd04de05080310022426409b8015234904de01880110afe467207dc0b902f210b410580fb037900c60188007055500c6050803081c300840624031826e00440a38031029203842c1814f2091038600880e08293021c0714137814204dc00890e6828f00c42c180a10022455a09bc583006300c4050813580224274097c0110011046e0508f9c8063028401841158afa15fc73d4031802a00442d08031010e00ac08d820d0022008408a411b80220a32018c015002200c200acb63044608e400a833e822b04d473141038792483440640cda1ce15f48754087813a021c04f801120e603340748011012e07ec79f40cd80220d12043c09d013e03a40698011010d032652e91c10b064292061d12d0afe44e2052c36f0316046c16c4087872a4482023c353010e011a034c0690b0a15f48e040318062457a049d0230afe4072045c1150b0a01ae2be913280d327e48e64011890600441eb806b00d2024c05f406b80d6120c008814906620cbc30483df0966022c026409380220d7c034848307ce030a035c0690022009404980bf002201ac034848307ce024c064809d06e1024e24183d7002101a6008848306be01a41f3827280db0d6c1cb40698022120c1f3835f00d200fc183835b012601ae241832f06620044035806d019a00540b9406980d20d6c00880a5004a04bc2418011066218e403581be814b01a41ad809281171b54141403f807e022a049c48300220cc419784b507be156428084b30292269a034c22906be01a4049916480d308a4241801107ce0d7c034857d22d5024e241801104520f9c034c5850afe458a01fc585007e42a2033c4b70bd1011651184e706f500460338093014a0044033835f008a01a48da40a580ce040c049c093014a0dac198410380ce01a42c280110afe46aa022c5df0089032604e9070811742b42be90b080cf0044033800301160d7c05ed11f016715fc88c408b80ce02cc008800306be022a059c0670006004405980c906be026405e8f670132019c00180110166032405e858d1e3902f6241835f04c20cbc93f86d50c26051c28084b30b46067c0c78103017903260598067000600441af80c90132120c09b8275029a46bc7b38021048e39846de8181021105361af80990906098409b8217065e000c0a6854d036212d40a38501046215fc25985191ec646a40668103004202f41d581bd044106c604c8003048e15fc7b1414d8afe46b209bc00321ca15fc87040c986be019c0018011000e) (ReplayFast.packedGroup 6 0xc3a01dc5b10b5e442c87c86a7066249442bd8635004638d404f803a80d70054022910b00d644342bb81b7066101ae00a804500d6441c885811f0afa0224887803d222501ae00a804500aa442401482a706b23ed202ac02914210056022811f00aa173c00a8eb300d63aa42678ead024b000c0dd406b8b9e3acc0d3863b1d5a022447682391d71005602a85cf008a01ac08f8011002a448c89090fd034e133c88b8003224a072c307839f070e008c71c401580aa173c022806b023e00541ad802d001a05da00ac125002a0032092c14d011501ae08f801102de015414d807b0b9e011431d8131047201ac89b857d225901ae044806b22750156022812500aa063a0d4c0351bb1063e1ad802d0062089a02ac125023e00440228055031e4484008835b005a15fc0069128831f0044890835b005a00446d08395051e448c0d4857d038209f4892405580aa04941ad82de80ab0494022811f00aa0d6c04f802b043e4414106818e843f00842bf90ff041a38ea02ac125008a047c0bb857706b600b404d809f005600841368dab226639047a28181034a01d410f816306660152136c577011615fc26d8f4104cf087c1a48141042b0e8422d8ba48283184c0a0420786b600b42bf8da282ef0d6c04f802b0042030c1ad802d01120e646d58e410e8a1ac2092c045024a1acc0a6c003017904c688e8d9f2236072c0d49118824b0494316826c824b022c022c177008a02848179031044a15f481a404582ee011413380a11d9202740158a231d9615fc10a4045808a099c071411583624602071c09d01c5036613f804e808b099c0bb80a1008a3934727809d000e00ac2cb84e9022901160bb81250142047c133804480e713a41384045800e02740158099054201cc0228597068901160d2814d14461cc40db842d008a0362039c2a102620ab45118731085a036432880731eb1036606c8319040e0c1206cd1450afe0362150d17122e6165c2be9174829b450c0a691808263001c1504073811201ca092c11f0142099c0bb809d0132001c01582c1036e04941a2813109310b060038099013a00ac19f82c10543165c1a082a08583001c04c82c10c9e0d16004917c867f45c40988f52860b084c8ca42678052001c29d80c482ef00440bb826701420b9e0058ed284cf05dc050801100063b742c280070a8e3b7a0bbc011023e05dc13380bf0142002c17381011b760cfc2e7919f073202743a2802b00420c1472d433f8022002c05f8dbb02020b9c8d18213013a00ac0108e5b034a059c3bd87370b96467219ac38106fe3862182c3870675099e05080110006001c2a3806882ef047c008816f0142002c0bb81011b76099c8d0800706820c148ce42678016004404e802b0042396c0d289fb0f1a1de4495919c82ef0044196407b80f605da08fc11f04ce42d2198c57f2225099e08f8267064a00b485d857f001a4302197c57f2045099e08f826721760a6c2d5857f218206549284267823e0c9485b80112172027c01580211c5242fc008816f1b2a402c85d818104ce42f4147838e864b004485c80290db50b768a685852291047e16e811f013200442f542dd864a0b7405080c5005208d20b7c02d000605ba023c0df0496011a196c02901890b7616e8325864a027400890cf00523e9a192c01106b60c9404e80070056165c3278731218a435c2168e9d040f0e04103432586b60e5c00880211c55019e317820f00fa10b43f18067085109a61cc86fd070a483413486ad06c50c7600982370637009c0128200862b160487f4237846e004c0088297046e0a32159c5811c7508ee1b2858b241a08ec8604237846e0d6c159430d8b1619c217dc57d21a508de0138013002208da176d0cf05d7162c87241fba372162c8bd4137826e07ea174c58b236d0b6e2c5858723b909c612785c122e908de114833522f108a62c58581235d07ee1149112826f162c2c2910e802709c409b8271004e0b6c00981fb046d0b9e8a8800b21f904de069848d026d0b86044905085b709c401382db05bf00b401842db814209c4009808a84f3402c13c901885af44842c0910885a7160412dc09f04b50b1e0d385bc8557173c888427184e20b1c88482ab05a3162c89442ab8c2a0aaa163c02705650b162c591a4857f162c8af42b3804a0e5a155c27105560ab68c0857d22f90aae13883a6809301f41c08048841f01f410742a1a30a02248bf4271814209c430a828d052f444c2bf910a8523162c88f428d8b020a820cdc58703350a0e2c0912c84fb16ac38382e284f7162c89c4279a03e022481142778b024462138c0a104e2091e123910e84e30284122426183a623b212fc5872239065e0cb8423232d09562c08587235509460d28e6e849f161c2c591b4816b02d43118158848f15f488542458b02161c89742298b0e44ea10dc229043509061d28108847b162c866423b873244e20fdc00b03f508de8d08585234908d685c800b21bd08c68d3800b225508a616d82d08443162c7d8421b86ba3f5210cc58b1ffd085e13c87d083fb0cdc30041018202406a0c4c587224903962c29112803b12fc2a58189003a0394255823c832f161c0cb41fba24a161489441f38b163d120ecc58b0b3106ae2828f33035637a20e7c581225d066e2c5913a832f16142be918e82fb1604890416f8cb6009c1a585af05c2)) (q (ReplayFast.packedGroup 6 0xc40068015202e028481784e90d5500ce2008913067500c60068015062e3e1a00ac00d002a00cc0168031012500ce006803b002b004400680a1026a0402006c00d006601a400a8021037e0a5a00ac077002a00340199115216a3aac0348cd319ae38d403591070152367405790f90702083c024806700fa11a41dc83c122261f8c18583630afe125c25c83428153069403a80a921f20ce42a440a980ea0694097844f2222022c8868ba502ba0de419982b90302442a045c6b1070a1b643a28815058d01ae0358033001a42d471a81a500ee005488a808b1b3a00a47da82c90f1a037c2fe824b0ef202c2045c029001a00cc71a90b5034a005488a8fb505921e343bc892b221501ae019800d216a38d40d2807700d23aac88780a9220e022c0a7806b03c502a6019800d221e01a401481bf01c901de00680331e76025c7da8021006600340348e3500ee064c14b40778066003485a8f3b012e3ed40348015222a02a403b8029220d02a6054910e815f113c09780bb03c901de79d81a5015e43e41c0807d041e19d43f1842d222201dc2f440af87ca02bc8858187221a15fc2bb86b7222502c602782f30df2058a054c1b101c901ae25b8379011a43e2034c00d00663aac00a91152212284485a806b220e02a487c8069004238d2054d109222a441c262809b1e7600d471a81a50116069488a910911da08e40548379070a443415781090c6502a626282988117441c8878493039602a2035d0b5004638d40d288ed04720a5a034c4c50bd200de0d2884280670034019809d01423a2476484e903c100ce0458037001a0264019809d0056008400a8069017e01ac00380b10186033406a82130a9a02f47288e530d6e125206ac0211caa03fc216844f041e452a058c00102d20f0c17d82750c7a072c2ce857d096e1f4c3c68793009605443bc87a30f9a16fc058821313b2059410481a1034608fc15d818281a7113c131406b9e5637bc09e81a50f2a1e343e2920d0ef227647ae862b07ca3d1c0a78a1d1eb601647ac4069a2f63d4c72590cf027a06943c6877913b245dc0258451083500de0068033002a022c04e802b00d200dc05f80c304ea01ac02584b70c7a0084066c04b096e04bc13a84e9019a394c72280590d0a16d472840cd84ea178c2c882dd00b2451a035c015001a022c019809d005602fc061802100d6084c05e84e9092901ae0108e5500d64632061c4e921b615fc86940bf89d2147a01bd17b1b62433c0108e4b00ea04f40d280bd0f2a082c109874511da45dc01b84510d22044c3064069813201a425e40bd827a069491240b189d216148cc4095901a1d1c358408d889e48dc2b783208117003405083448067008c019407b837e086a034c193065100ce00680150066027404c80a100d20234045857d00f6001c05081a5027a1e34004857f0ef2276404a85ad0ae618bc3159198812b04540cb408d9c9e3f3c7ab917d034a04f4272878d00961de44ec918c81170274035807b8052380a035c275013a06943e880090afe06046db84e91b0501a6050809d23223f5c8c384e9087d00ce00680a121a6434404e8fa709d215fc86d400d802a00440198069001a3aec7578125005a3ab46ba81a9041a3aa40d280111d5e131475881810afa23b41348eb5044e210c75982af06ca1a0c0f6400d80660044006806b2242004401080d3072901ae04a800d80d201ac019807b011600b4183800d0316083405e408b806601a400181490006069404588ec80f7004403d802d0162448471c808d1b4102c601680b1017e43fc719808d80ea023205fc09b017e38ec6f5857d1c7e030c47682390e05030e26d81a703a6105413340bf8162026c0168075011a446426281a511da08e4421913306c609b41c280c2811b0694495877b0efa1cdc8fa8253033207040b982fd011a07fc0fc88a2816300b46cf8d6f034a081c47682391b5501ee008800307c2000c0a38003016201ec045c239011502c6032802901a901ae034803300220054895806b1c860256011803480d744d40d288ed047215fc89f406980660c9401690bb0afe00c4860404580523e92019c033012a004400180a103a900ce0228015006601ac13a80bf002202140508dbb233a06043e881a501c2396a019c045002a00cc0018011014200248de4033806609d42ce857d0b0a1e343bc806902ea23b40bc8023034a069c0b28e751cde084c0da8e728067000c00880a1006501a60018011014208e4034409581420044173406b802202841184045808a015600880a10469011600180110142033200ac045002a015480b803b005a00340494055802a011480e8055203e0a3c1974055802a011480b803b002205bc2d8803104f100ee008901b005204b200ac045002a01ac87c811f221600ec88380552212025488680b100b2165c2bf8195222502c600a8045048d0256884863105f1015688390f900aa443404a820f1c6a027c0108fb4812b10bc1554055a21616c40d3857d06fe022488791130b561c1c171885903820ed422c839e8077011400a806b1d56047c2d7803b221a015488484e30052008c7da8e350262165c05882f709460d6404a82ff02ad04c60d291090c62442c87c910f13f61e3c3c687370ef2172c0b18d9d02f2014c0b581c280ab005402a403ba1f200ec88480b1004610b471a838708d2) (ReplayFast.packedGroup 6 0x1174499840d06ae1604259829f00e501c603883bf012a08e4010824d1c5101f614d82d1077e162c03e407980d200340028031010e01e413b408780d200140068087016202ac0da825e810f01a42bc8005006200340438089016216cc88d8293216d02c60068031000a162c014911e8123026c0f940898af20c8c0cd8627011203e4499840d06ae15642a88457039a087437940898312026c11c8f2700420982043c069000a003414d863b04bd01a6002800d00d2022404385770d6e0a32043c005001a00c40438068811300340028089077e02442c08031004201ca048c0311b2a369401081031add0226002803100d2003401484e90521021e19184e9026d01a6006800502fa01a4006806f077e00140188089048a0abc319809100fe00840e0808707b616040d28e3a810f430c71484c500ea021c1b240919b2a0f6c010865881130efc2c5807b00fa08e40108261217a0254714407da27e131411d407b9b4a36541498daa80d301a42bb81b7001a00141464069800a003403783bf006201a403d803d0b1644e404a80211c8101ee2c58587226e44ec14990be80d300346d28d95011201a401e8daa80e744b404a8e3a80df0014018800d005209da02ec3db0521015e2c08da28037001400ac24500190016037801500ae00c40068005017e18ac02e80730b16035402c84e91dce03a403e801a80e71604760405d819602fa002c01500ae00342bc805d0c5600142c080991d0901be0188015001a00a405d405d802a02fc006401580ae00c4006805d00de01cc1f283bf0c56026400385870b16160403d86510d22012c228846b096e0d943ed87d90fbe1f8c3e587790f461f343948327002a09d43a886b503821b5c332820b041205c40b2407b8186016403d8091016213a47bd409189d235fa03dc4e91e9d01ce1f283bf013201cc02c807b0d22012c23584b706ca162c2c087db0f960c9c04883371b31024627490cc80f73ca46bc80b11e6501ce04c83e5077e161c2c580c30d22012c23584b706ca1f6c3e5832705ca0cdc2748dd080df015c02e8031001a024419180b30052001c039858b00f601bc02c827501ca13a40108dbd2366038473040e589d24552061c4e91ef902ce31580790af200142c5809909d23d9a048c05d00620034191802909d20bb203dc4e9049d01be27481fa80bb0034018806f018602841df807b0b02119c010805c80f7003402b806f0186039404c80a1077e01ec08a82750b0e162c048810904820de40bf80b2822b16048e1407b801a00c402b806f0186039404c80a1077e162c2c091c304ea045490787d106f205e4499807a822b008406e40e5801a00c402b806f018602842e780e5077e162c2c091bb034e2164476823922bd039614d85cf077e161c01091c51b86025473340e1870e00ca061c0a1001a00c401484608127467c14982c480df0034050809280af01bc02b8031001a030c10980cb000e03842c580e5017a13a4074c0211bc503962748eee81c3165c06ac58709d2076a065c58b09d23a9a061c58b09d23bb205dc5811da901be00680bb077e00c402b80c30196084c04c800701aa01bc2c5858109d2008407080491ce903868b780bd1c9101be0068031000e084c1df809901aa161c070800f089e0084190831f0b160de419983610fb61f643ef87e30f961de43e68729064e059c23581a5034e045c73f8e791cf612dc03782750ce503860038213013203542c584e900423e0405e8dfa81ab106407486a70c62165c2c382bd0c9e162c2b985a709d245ac8ed8d631ac2077a065c00d0062015c05d80c301960efc04c80d50b1613a40108dd322da07f473e40d5800e00341df803101aa003c22780210642162c1bc8e7d23be09d40bf40d589d207c2065c0070b2e13a416d40c38062015c274830d001902ee006803100ae02ec00380c30426032c03984e90042035405e80cc81ab0c8c0fd40cd8b163982039c3230b2e01ca065c00d006202ec02b84e905d5030e27482e880af003402b80bf814206ba03dc2231ee1017602e83370c02398a02ec0491ae5016e4768239057d015e00680bb006203a406180a1000e032c03d8021077e084c02b80bf0b02016c3c0858b02ce05940d28179044639aa02dc74b241a0d841b284f71cc601d405e805a80af084c02b87810b16059c0d280dd036e39aa02bc0570d4e0efc3a5920d06c20d9427b805b00ba06dc06685811cc5033603a858b1b8d017673280751b81016e02e805b03921fea02bc1a701120dd40b381c10f021df43a2920d23ea015c03f8e6a80f7084c6dd80211cb6069403a80bd00f6469c8d083410589032e05080211cd20694476858b04724742061c031004217d4109800d0176028486f83bf1c5e365c03a858b21de088c03f817903820c440b240bf9ae602f46e440bb805200c2049c58121cd00c6018809305e20032058c3bf066e2302054c1bf04f501de03b800c81270034049803100ed024e04f80312242032c1ca407b878e072c31b89fa80ef06fc14640698b0e369a01dc5811d4100c61cb800d0646031404e80310c56001c085807a806300c404e80c5001a001c01d82130a7601a42d685730c5e086405e80230b163832034c069017a161c0118e0a80d716047f940698b0e3fea01dc1bf0b163ff2018c09d018a00340df8220802b373c19b9166801b))) (q (q (ReplayFast.packedGroup 6 0x40028015003a003408285810bda40fc82a9013077e09d40178e1700420802017c385091d007600a8005001a000429485810bda40fc824905b00fe0efc0174015801a0004014809d0561001600a800d000203c414d80050aee165c2fe824b009e020c00e803700f2041a00ec005001a000407885770b2e0312002c00d000200e400280a1000200c48084015802a01040714015802a0034000801d01e200ce2bb86b70bd90076020803b002a0034000803d09d200cc1df82cf0b16386c00e905c8067001c04c8d89208e384c820900f1e1209d40698032808300a401ec015000200340df809d056d00ee00a800d000200e611280f08063000481e800d01e2412c01e82e0802b005400280e2805f07041434015801a000400a83bf005e02848298d8b1c2a01d480882750b16414403f81c10c6e0672017c00d000203c405080070682031a00ec68d1b1d0056000884d000b04d4000c01d0062010400e802f001a00040028045072e008431785870b02005401d8ed505f2019c6ef81ad165100567528ed700ce3782002c58b1d8a13a41cb4001808201143178047001a0014017801d00820054022862f0002001c08540018046000406785870b023bac7528de10d9a3b9401c813c808f16a41804045803a06cc00640158082011c00a80630b2d00560228014808f007402281e7001901160208225008200140d8800d003a0772020c01d0062003400e80be806f0a0406c401d801a007401b8045004200a402082770b020a3471d80672175011601b801d00ed0106017801d00e500de01b801d001a00bc01483150b0242ec88c83bf009223fa01bc01d001a00dc015809f02f900de00e800d004605f404f8fa51c020694036401d806e00340028047013a0264003802b00ae008402d85a500b21adc2b9801d0bfa092c02782f300ba1aba00ec037008e0264006809d0056015c02d80070b2e1adc2d2857300b200bc00280210646011400e85fd01be03fc02784450842049c1618bb108aa02e4020814b01b606f4099818480bb037c09380ff01f60b6202dc00d000a01ec02bc00d064600140178037008e02640508007013a00ac02b805b077e026405080070646016c233858121ce01241fc405b8b4a45447b085fd0496037c02781270f2e02e4216820b054a0aa42ed85d506f22a441378ad6808f00dc02d809d000e008c19680590b2e1adc014804700ba3fbc703839d1fe501762c0800c808f0b547d840459e9a3ca46f6839d1ea100de017800d008a017401b9101217a011c88d83bf009238f401080a8808f42f401181d30b160f6c89c4037805e0174002800d006e011c03783990f8a483414280691c6e008401580971e7a035c1484069875a4462023d0b321f6069c1cc83bf241a040c1b28e33004200ac03480f301fa037c02382a3025500de017805d001a00dc0378581004638ec1cc87c5075a01c4146406986a23eca02ec045001a00bc002806900fa017404e802b0042021c1df858121e20124737408789d213aa02ec07d013a0264015802100ba02241df8859010d02260108089011a13a4066408d87321f143a2838707da0c3c089842d0f2d02262c090e080bb06ac02e83bf0b022164798405d9e5a37c41ed83990f8a017203ec07d013a00ac274858b22d101f604e802b004201f41df808909d2162c7244089820613a411e407d89d2162c8aa4069801a0114034809d000e01f4085862f00520e0a03ec09d0052161c7fa4069801a011404e800700b6165c085862f0c5600a4110858b1ffe15347fe405d875a128202dc09d001a00a4108404580b600bc006804500d20a0c03781a707324834142805c80df160485d404582fa008c04f804503a600a4036c09f07b602b202dc00d005e0cb4050806d077e016c2c090e710b246ea02dd159218e069c02d406d8126437a017c02f00da00340108581051a01c471d406d80da00bc03b406d805e0034169817c805f01f4017806f001a0c8c03685770d6e0782036c02f00da00840068323019e16040f083db1d4101b6017800500de027404c802b1d02008c0b0402f80de0014006802f00fa01b42bb86b70132162c2c080af1ef101b603680210b1616040438089241a210c1cc8250811302641df8365106e12dc1bc808d00a63de2043c4e9061901f6006806f000a01ee2c381b103b100be006806f000a0c8c03d807d010615dc35b8229077a1aec1c98653005e07a203ec07b00de0014006807d013a00ac01083e50132001c2cb80870112084c048816711da1dfc11587a30412160413a91b0812306943334089815e3d92043c0af1e5901f6014809d000e042c317858b051501ee006807b0052095203dc323013a0922037c00d0142015c062806f0aee162c2c091c121ce06dc05591c3237e084c05e83f880f303fc1db812702961384088406f8b1616048dd90e70526470202bc00d01420e9a00dc0a701ba43a2002c005003600c60f5800c8037006c006806f077e00140188057066e180401082b28037006c0028073862a0032038c2ef217500de01b90b280d342cc88080378b16069c1ed910480370034002806900f2006c01b858700b2073a01bc323048a0b5c0558091126609041bc858b106e430401b8e40803701a41f2800d00f201a40028031003601f4334807b00e601c48918293217101ce1df832301f2) (ReplayFast.packedGroup 6 0x10c04290748003007c00080a10715000600f8001003600144f5401b803e00142e8801f000a006c001800c8037007c002801b001b0284006401b800a010c02c8555013e00ac00284db090e006c23b83b702520304246820b00fe061c027401f800e001400ad09d002215f4850800300ee010a000c0050042000406880230086005403b8001000a008404f80d0802b000404f8011800e00c2007c5f120c900361be80748003007c0004007801e0034008800f000e0a5c18d8068801f163c0198581000e41d2006c083000f001c04e8011001a00ac00780151f32009c0004015802216247e980570539003e006809d006600ac003858f00f10036008804b01320034012800106ce3c6a006c05d000e00bc007862f004201140258011008e090c029842d08a212dc27284e7009a003400a8e4522960e748a740158022018c7108e591caa392c0e3821301460052031c4af22ee0e748bd402f805e0044030c0ef00e5011602580070132004479580211c560184862804720ca0114008824300a610b425b84e5095e433a030c011000a003c01790648097163c0258033000e0264030404b800e00cc2c7805d00c6139429d8053009e012c2c5807b1c4d012e04c80bd0b16084c792804b00e1018e019858f00ba0094031801100860efc033806b00a601ca035c4b709ce0d9402787e30e5204f2033c09d00f9018678b80211c3a0184831800f00d90186030804309ca014c036406187020204036400d80c200340ce878d0ef21e3c3c2801100d6019c6c8406b80d601740bd820502d901ae0089003004238840d2892b211d003604e801104ea00340358fd6801b09d4043804f002213a428f84e90b160032043c2750022163c6dc810d207600840bd80651cb1020e0088075216901f62c08e2500423e7a03dc09d00423e8a027c07b212e004403e403f809e00fa00ec011003901fe14d80ec80fb429c050907e80f7160485740798b0e162c7d080571f4501de008800b20e501d600c906e80e71ecc84a8581215901c623290930022155a037c0291f39010e02190990022422c2c0909a80db162c835406380c6048474b406989d206fa031c011027e3a52030c013008f13a40174043814241c2020c1d1013a046a018d08d0b02427200cc1690716163401880410022000c00c817b008644a488f809f013600ac7a280050042099488240438082011c001809f00560084018801902f601042918583006238ec0218eb0808f018402040198082000c016858d00220c8c0238da11b56018c04f80051b02006402f80211add019e2c18db480cb069446c4015802a394a00cd0f90032366a031c0a10595016e02d84ff1e4d016e050833c80af16b4087404d80a6121409180530486121411789ae8093012485a4047805a367a01bc029005900768a8800322b500160028017003a018c073854501d60a3c0fb8340800b001400880ef0466001200dc477090e136c0264005800a171c00d800500ad006e02c801a800b006c2bb8169008e0e4c35d8023077a2e944998119000a054c01b8356808f011c1168583233a002c03340478036016c03285770b4a1d64023405b80b60196050838880b7016c00d80350b1e08542bb806500b2160c8c6910b073a393a032c06f0b06464202cc577042a01ba023c2150aee01bc0774043834a198c32a4037806e00a40214037804e00a406f80a4803700dc00d803e806f006c2c1858f2312163c2c180370036016c077864700b2442c2d6854d056a463201bc01b006e00fe2c186e8806f006c02d85830b1e01648c4917d22e6069c262910b04ea1534292918d06f224ca00dc01b06b6013c0b4801b004e000c0eb865b00b6008c0dc8065011e160c2c480691ce204746e5401b8036011c01e401b805a016c0388037007e006c0ad807302c61f443c0877d04ea48348fa8809222e38e433c8138806f01c402d858300da160c016807701f224cc18483af0a2e096c0128075082611742c4858302d203dc060820b02760e3401b912e80ef00b41958075014244648988e3b1b46022c7584075814244d2038c05b00e201cc0d3802d02b600fc0108217005501ce8cf800b224501c62c1802104b5015e2c7805680df136c0a085010b6d01b6050912c80d30554001818c80cf163c8be405b803a009c02d40638b06163c818405b80b60174015858f06050176012801c80b700740128027025a00ea028c051003901662c1858f2321015e18990d0809f05a42c1849100064382024d0b7000642fa023c0a1016d01162c6866c8083160c2c7910a807f0044118403d802208d201dc011020100e6139803e80670c74000402f846e000200cc35b0031004e0098000803b00bc0198039207a007400082f5200900e6019802f003a40bc1ad8100806700cc0008872806f008407c8933081a11740018627056a02ac1d781b90252145406085b9043a12345b285ff0be617ec10181ef0d1d00ce05080318b064072002c0030512051407a800505e6095a017c011000209ac00ec001059900567288415165100362c091d8800b05640a980b480030004002800d0b024072002c0050002050c00640058002005400e8005001a03c404e802b005e001c01080310d6e160481f8335010100c600085ed001900be04e802b09d2067a00ec00d0002028435140058002007400680f10066)) (q (ReplayFast.packedGroup 3 0xc0008589000e006404e80a11cce00847f14001801e00140078001001a00f400880a10b1a1624191804900be4302008c00d007a004401a8e2880230154006400f800e003c020802113d6057a007c007000200440218381001a0a5400780c88023001c0089073013e006a008c0a1000e02740374001803a0004008906c803b00041c88011800200340508007210a431c2c4801900160072006c00d0b06163c88580a1001a160c2c7800722f900360068010800b0d6c01f4001800e004c002800110e6007a007c0a104b90036006800e803700a47cb4001800a000403080390006010c04282590002018400280390006) (q (ReplayFast.packedGroup 2 0x4c003800d001e000400c8003005a001400880170142002c6dd91a702f607d2008c019014200ea002c0070006003c0008019001a027401580210142002c72d4003801e000400c8589001a000c0028011000e000c05085630ace0642008c007003207140288065013a05ec0508fe3006e370a002c00f001a) (ReplayFast.packedGroup 1 0x1800500320002002c03300090006003800100b500160028007002900160008642800702640038001014200247b44001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31666 : (runProg 6 (evenMask 217) (s31666,get4 s31666 0) p31666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h82 h85 h89 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s31666 := ⟨⟨⟨⟨⟨⟨Z141,Z3756,(R (R Z7490 u82 82) u89 89),Z141⟩,⟨(R u96 Z1247 96),Z5411,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),(R Z6148 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,(R Z6935 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z378,Z4777,Z7588,Z378⟩,⟨Z1508,Z5539,Z1508,Z1508⟩,⟨Z2229,(R (R Z6380 u82 82) u116 116),Z2229,Z2229⟩,⟨Z3035,Z7038,Z3035,Z3035⟩⟩,⟨⟨Z647,Z5056,(R Z7692 u89 89),Z647⟩,⟨(R u96 Z1656 96),Z5744,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2362 48),Z6544,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3233,Z7199,Z3233,Z3233⟩⟩,⟨⟨Z1005,Z5233,Z7778,Z1005⟩,⟨Z1931,Z5871,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6782 u89 89),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3495,Z7292,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3829,(R (R Z7518 u82 82) u89 89),(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5441,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2112,Z6205,Z2112,Z2112⟩,⟨Z2890,Z6962,Z2890,Z2890⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4808,Z7614,(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1535 32),Z5579,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z6422,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,(R (R Z7112 u85 85) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z695,Z5095,(R (R Z7712 u89 89) u116 116),Z695⟩,⟨(R (R Z1763 u66 66) u97 97),Z5778,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2405 48),Z6592,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7221 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1096,Z5266,Z7799,Z1096⟩,⟨Z1967,(R Z5986 u89 89),Z1967,Z1967⟩,⟨Z2647,(R Z6832 u89 89),Z2647,Z2647⟩,⟨Z3557,Z7419,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3866,(R Z7541 u82 82),(R u69 Z281 69)⟩,⟨(R u32 Z1419 32),Z5480,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,(R Z6304 u85 85),Z2164,Z2164⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6990 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4867,(R (R Z7641 u85 85) u89 89),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1581 32),Z5624,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,(R (R Z6472 u85 85) u116 116),Z2310,Z2310⟩,⟨Z3143,(R Z7131 u116 116),Z3143,Z3143⟩⟩,⟨⟨(R Z746 u11 11),Z5147,Z7733,(R Z746 u11 11)⟩,⟨Z1840,Z5809,Z1840,Z1840⟩,⟨(R u48 Z2456 48),Z6641,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3373,(R (R Z7242 u89 89) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z1148,Z5298,(R Z7821 u116 116),Z1148⟩,⟨Z1992,Z6044,Z1992,Z1992⟩,⟨Z2764,Z6864,Z2764,Z2764⟩,⟨Z3635,(R Z7442 u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4734,(R (R Z7567 u85 85) u89 89),(R u69 Z328 69)⟩,⟨(R u96 Z1457 96),Z5504,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2184,Z6336,Z2184,Z2184⟩,⟨Z2995,Z7014,Z2995,Z2995⟩⟩,⟨⟨(R u75 Z594 75),Z4932,(R (R Z7661 u85 85) u116 116),(R u75 Z594 75)⟩,⟨(R u32 Z1634 32),Z5706,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2337,(R Z6508 u89 89),Z2337,Z2337⟩,⟨Z3180,(R Z7159 u116 116),Z3180,Z3180⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5203,Z7753,(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5849,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2481 112),Z6693,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3439,Z7265,Z3439,Z3439⟩⟩,⟨⟨(R u32 Z1209 32),Z5362,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6088,Z2022,Z2022⟩,⟨(R u51 Z2792 51),Z6897,(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3668,Z7469,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3761,(R Z7497 u82 82),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5416,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6164,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2838 u115 115),Z6941,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z392,Z4781,Z7595,Z392⟩,⟨(R Z1516 u85 85),Z5547,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2233 75),(R Z6396 u82 82),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3047 u115 115),Z7073,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z654,Z5066,(R Z7698 u89 89),Z654⟩,⟨Z1723,Z5748,Z1723,Z1723⟩,⟨(R u112 Z2376 112),Z6556,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3251,(R Z7207 u82 82),Z3251,Z3251⟩⟩,⟨⟨Z1023,Z5242,(R Z7782 u116 116),Z1023⟩,⟨Z1948,Z5902,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6798 u82 82),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3512,(R Z7404 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3842,(R Z7528 u82 82),(R u69 (R u65 Z238 65) 69)⟩,⟨(R Z1359 u82 82),Z5456,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6212 u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),(R (R Z6971 u85 85) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z471,Z4816,(R Z7619 u116 116),Z471⟩,⟨(R u96 Z1558 96),Z5585,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6432,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,(R Z7118 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z704,Z5104,(R Z7716 u89 89),Z704⟩,⟨Z1796,Z5783,Z1796,Z1796⟩,⟨(R u48 Z2410 48),Z6600,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3328,(R Z7228 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1105,Z5272,(R Z7803 u116 116),Z1105⟩,⟨Z1971,Z5996,Z1971,Z1971⟩,⟨(R u113 Z2713 113),(R Z6836 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3578,(R Z7427 u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z288,Z3871,(R (R Z7546 u82 82) u116 116),Z288⟩,⟨(R u32 Z1426 32),Z5487,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z6312,Z2168,Z2168⟩,⟨Z2979,Z6999,Z2979,Z2979⟩⟩,⟨⟨(R u75 Z557 75),Z4886,(R (R Z7646 u85 85) u116 116),(R u75 Z557 75)⟩,⟨(R u96 Z1601 96),Z5651,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,(R Z6488 u85 85),Z2314,Z2314⟩,⟨Z3151,Z7138,Z3151,Z3151⟩⟩,⟨⟨(R u75 Z761 75),Z5161,Z7737,(R u75 Z761 75)⟩,⟨Z1846,Z5813,Z1846,Z1846⟩,⟨(R u48 Z2462 48),Z6652,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3384,Z7250,Z3384,Z3384⟩⟩,⟨⟨Z1162,Z5306,Z7825,Z1162⟩,⟨Z1997,(R Z6056 u85 85),Z1997,Z1997⟩,⟨Z2774,Z6868,Z2774,Z2774⟩,⟨Z3642,Z7451,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4753,(R (R Z7572 u85 85) u116 116),(R u69 Z340 69)⟩,⟨Z1476,Z5508,Z1476,Z1476⟩,⟨Z2188,Z6344,Z2188,Z2188⟩,⟨Z2999,Z7019,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4957,(R Z7668 u85 85),Z618⟩,⟨(R u96 Z1644 96),Z5716,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,(R Z6516 u89 89),Z2341,Z2341⟩,⟨Z3189,Z7168,Z3189,Z3189⟩⟩,⟨⟨Z936,Z5217,Z7761,Z936⟩,⟨Z1900,Z5859,Z1900,Z1900⟩,⟨(R u112 Z2485 112),Z6704,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3455,(R Z7272 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u32 Z1216 32),Z5373,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,Z6110,Z2027,Z2027⟩,⟨Z2796,(R Z6905 u85 85),Z2796,Z2796⟩,⟨Z3697,Z7473,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3810,(R (R Z7505 u82 82) u85 85),Z185⟩,⟨Z1315,Z5427,Z1315,Z1315⟩,⟨(R u112 Z2073 112),(R Z6180 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2852,(R Z6950 u82 82),Z2852,Z2852⟩⟩,⟨⟨Z403,Z4792,Z7601,Z403⟩,⟨(R u32 Z1520 32),Z5561,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),(R Z6407 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3054,(R Z7090 u82 82),Z3054,Z3054⟩⟩,⟨⟨(R Z667 u73 73),Z5071,(R Z7702 u89 89),(R Z667 u73 73)⟩,⟨Z1749,Z5752,Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z6568,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3262,(R Z7211 u82 82),Z3262,Z3262⟩⟩,⟨⟨(R Z1040 u116 116),Z5254,(R Z7786 u116 116),(R Z1040 u116 116)⟩,⟨Z1955,Z5942,Z1955,Z1955⟩,⟨(R u51 Z2633 51),Z6809,(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3521,(R Z7408 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z262,Z3854,(R (R Z7533 u82 82) u116 116),Z262⟩,⟨(R u75 Z1394 75),Z5463,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2145,Z6224,Z2145,Z2145⟩,⟨(R u113 Z2936 113),(R (R Z6976 u85 85) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z497,Z4850,Z7628,Z497⟩,⟨(R u32 Z1573 32),Z5603,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2285 112),Z6448,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7122 u89 89) u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z720,Z5122,(R (R Z7720 u89 89) u116 116),Z720⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5787,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2430 112),Z6616,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3337,(R (R Z7232 u85 85) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z1137,Z5284,(R Z7807 u116 116),Z1137⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,⟨Z2734,Z6848,Z2734,Z2734⟩,⟨Z3615,(R Z7432 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z300,Z3876,(R Z7550 u82 82),Z300⟩,⟨(R u96 Z1440 96),Z5494,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2172,Z6320,Z2172,Z2172⟩,⟨Z2987,Z7004,Z2987,Z2987⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4904,(R Z7653 u85 85),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),Z5662,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,(R Z6496 u89 89),Z2326,Z2326⟩,⟨Z3155,Z7144,Z3155,Z3155⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5183,Z7741,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1857,Z5830,Z1857,Z1857⟩,⟨(R u112 Z2473 112),(R Z6664 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3394,Z7256,Z3394,Z3394⟩⟩,⟨⟨Z1193,Z5310,Z7830,Z1193⟩,⟨Z2010,Z6068,Z2010,Z2010⟩,⟨Z2780,Z6879,Z2780,Z2780⟩,⟨Z3654,Z7456,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4763,(R Z7580 u89 89),(R Z351 u67 67)⟩,⟨Z1482,Z5524,Z1482,Z1482⟩,⟨Z2203,(R (R Z6358 u82 82) u89 89),Z2203,Z2203⟩,⟨(R u51 Z3007 51),(R Z7023 u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u9 Z624 9),Z5010,(R (R Z7673 u85 85) u116 116),(R u9 Z624 9)⟩,⟨(R u96 Z1648 96),Z5724,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2345,(R Z6526 u89 89),Z2345,Z2345⟩,⟨Z3207,(R Z7188 u82 82),Z3207,Z3207⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5221,Z7769,(R (R Z984 u81 81) u115 115)⟩,⟨(R u69 Z1907 69),Z5863,(R u69 Z1907 69),(R u69 Z1907 69)⟩,⟨(R u113 Z2515 113),Z6722,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z7276,Z3462,Z3462⟩⟩,⟨⟨(R u96 Z1229 96),Z5383,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2032 48),(R Z6126 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2807,Z6909,Z2807,Z2807⟩,⟨Z3708,(R Z7477 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3823,(R (R Z7514 u82 82) u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨Z1327,Z5434,Z1327,Z1327⟩,⟨Z2083,Z6193,Z2083,Z2083⟩,⟨Z2869,(R Z6954 u82 82),Z2869,Z2869⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4802,Z7605,(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1531 32),Z5571,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z6415,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,(R Z7101 u116 116),Z3077,Z3077⟩⟩,⟨⟨Z680,Z5087,(R (R Z7706 u89 89) u116 116),Z680⟩,⟨(R Z1759 u97 97),Z5760,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2390 112),(R Z6578 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7216 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5260,Z7794,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1960,Z5964,Z1960,Z1960⟩,⟨(R u51 Z2637 51),(R (R Z6823 u85 85) u116 116),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3528,Z7414,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3861,(R Z7537 u82 82),(R (R Z270 u2 2) u5 5)⟩,⟨(R u75 Z1406 75),Z5476,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2156,(R Z6294 u82 82),Z2156,Z2156⟩,⟨Z2959,(R Z6985 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4857,(R (R Z7636 u85 85) u89 89),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1577 32),Z5613,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2303,(R Z6460 u85 85),Z2303,Z2303⟩,⟨Z3132,(R Z7126 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z738,Z5143,(R Z7725 u89 89),Z738⟩,⟨Z1828,Z5795,Z1828,Z1828⟩,⟨(R u112 Z2434 112),(R Z6630 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3353,(R Z7238 u89 89),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5290,Z7817,(R (R Z1144 u82 82) u85 85)⟩,⟨Z1981,Z6030,Z1981,Z1981⟩,⟨Z2754,Z6855,Z2754,Z2754⟩,⟨Z3619,(R Z7437 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z320,Z3881,(R (R Z7555 u82 82) u116 116),Z320⟩,⟨(R u96 Z1450 96),Z5499,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,(R Z6328 u116 116),Z2179,Z2179⟩,⟨Z2991,Z7008,Z2991,Z2991⟩⟩,⟨⟨(R Z588 u11 11),Z4920,(R Z7657 u85 85),(R Z588 u11 11)⟩,⟨(R u32 Z1627 32),Z5692,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2332,(R Z6500 u89 89),Z2332,Z2332⟩,⟨Z3163,(R Z7152 u116 116),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5187,Z7749,(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1870 u116 116),Z5834,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2477 112),Z6680,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,Z7260,Z3433,Z3433⟩⟩,⟨⟨(R Z1198 u85 85),Z5338,(R Z7842 u116 116),(R Z1198 u85 85)⟩,⟨Z2017,Z6076,Z2017,Z2017⟩,⟨Z2784,(R Z6890 u89 89),Z2784,Z2784⟩,⟨Z3661,Z7461,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z357,Z4771,(R Z7584 u89 89),Z357⟩,⟨Z1486,Z5531,Z1486,Z1486⟩,⟨(R u75 Z2224 75),(R Z6368 u82 82),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3018,Z7029,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z631 9),Z5028,(R Z7688 u89 89),(R u9 Z631 9)⟩,⟨(R u96 Z1652 96),Z5731,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6534,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3222,Z7193,Z3222,Z3222⟩⟩,⟨⟨Z989,Z5227,Z7774,Z989⟩,⟨Z1924,Z5867,Z1924,Z1924⟩,⟨(R u113 Z2556 113),(R Z6752 u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,(R Z7281 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u96 Z1238 96),Z5394,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z6136,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,Z6914,Z2823,Z2823⟩,⟨Z3715,Z7484,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3758,(R Z7492 u82 82),Z158⟩,⟨Z1250,Z5412,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z6152,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2834 u115 115),Z6937,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z379,Z4778,Z7589,Z379⟩,⟨(R (R Z1513 u85 85) u89 89),Z5540,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u75 Z2230 75),(R Z6384 u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3041,(R Z7042 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z648,Z5058,(R Z7693 u89 89),Z648⟩,⟨(R u96 Z1657 96),Z5745,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2363 48),(R Z6546 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3234,Z7200,Z3234,Z3234⟩⟩,⟨⟨Z1014,Z5236,Z7779,Z1014⟩,⟨Z1932,Z5872,Z1932,Z1932⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6784,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3496,(R (R Z7399 u82 82) u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3830,(R (R Z7520 u82 82) u89 89),(R u69 (R u65 Z227 65) 69)⟩,⟨(R Z1356 u89 89),Z5442,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2130 u97 97),Z6206,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2891 u116 116),Z6964,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z459,Z4809,Z7615,Z459⟩,⟨(R u96 Z1546 96),Z5580,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z6424,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3103 u116 116),(R Z7113 u85 85),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z697,Z5098,(R Z7713 u89 89),Z697⟩,⟨Z1765,Z5780,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z6593,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7224,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1100,Z5267,Z7800,Z1100⟩,⟨Z1968,Z5990,Z1968,Z1968⟩,⟨Z2648,(R (R Z6833 u89 89) u116 116),Z2648,Z2648⟩,⟨Z3559,Z7421,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3868,(R Z7542 u82 82),(R u69 Z282 69)⟩,⟨(R u32 Z1420 32),Z5483,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,(R Z6306 u89 89),Z2165,Z2165⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6991 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z544 75),Z4869,(R (R Z7642 u85 85) u89 89),(R u75 Z544 75)⟩,⟨(R u32 Z1582 32),Z5639,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,(R Z6476 u85 85),Z2311,Z2311⟩,⟨Z3144,Z7133,Z3144,Z3144⟩⟩,⟨⟨(R Z747 u11 11),Z5156,Z7734,(R Z747 u11 11)⟩,⟨Z1843,Z5810,Z1843,Z1843⟩,⟨(R u48 Z2457 48),Z6644,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3375,(R Z7243 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1151,Z5303,(R Z7822 u116 116),Z1151⟩,⟨Z1993,(R Z6046 u82 82),Z1993,Z1993⟩,⟨Z2770,Z6865,Z2770,Z2770⟩,⟨Z3637,Z7446,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4736,(R Z7568 u85 85),(R u69 Z329 69)⟩,⟨(R u96 Z1458 96),Z5505,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2185,Z6338,Z2185,Z2185⟩,⟨Z2996,(R Z7016 u116 116),Z2996,Z2996⟩⟩,⟨⟨(R u75 Z595 75),Z4933,(R Z7663 u85 85),(R u75 Z595 75)⟩,⟨(R u32 Z1636 32),Z5707,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2338,(R (R Z6510 u89 89) u116 116),Z2338,Z2338⟩,⟨Z3181,(R Z7161 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5211,(R Z7755 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5851,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2482 112),Z6695,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3451,(R Z7266 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z1210 32),Z5368,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,Z6092,Z2024,Z2024⟩,⟨(R u51 Z2793 51),Z6899,(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3670,Z7470,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3762,(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1307,Z5417,Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z6168,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2839 u115 115),Z6942,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z398,Z4782,Z7597,Z398⟩,⟨(R (R Z1517 u85 85) u89 89),Z5550,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u75 Z2234 75),(R Z6398 u82 82),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3049 u115 115),(R (R Z7083 u82 82) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u69 Z658 69),Z5068,(R (R Z7699 u89 89) u116 116),(R u69 Z658 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5749,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6557,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3252,(R Z7208 u82 82),Z3252,Z3252⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5243,(R Z7783 u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1950,Z5926,Z1950,Z1950⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6799 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3515,(R (R Z7405 u82 82) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z3847,(R Z7529 u82 82),(R (R u69 Z244 69) u85 85)⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨(R (R Z2135 u73 73) u97 97),Z6216,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),(R Z6973 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,Z4825,(R Z7620 u116 116),Z472⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z6436,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,(R Z7119 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z714,Z5114,(R Z7717 u89 89),Z714⟩,⟨(R (R Z1812 u97 97) u115 115),Z5784,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2411 48),Z6604,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3331,(R Z7229 u85 85),Z3331,Z3331⟩⟩,⟨⟨Z1114,Z5280,(R Z7804 u116 116),Z1114⟩,⟨Z1972,Z6000,Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z6837 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3589,(R (R Z7428 u85 85) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z289,Z3873,(R Z7547 u82 82),Z289⟩,⟨(R u32 Z1430 32),Z5491,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2169,Z6314,Z2169,Z2169⟩,⟨Z2984,Z7001,Z2984,Z2984⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4900,(R Z7649 u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1602 96),Z5652,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,(R Z6490 u85 85),Z2315,Z2315⟩,⟨Z3152,(R Z7139 u116 116),Z3152,Z3152⟩⟩,⟨⟨(R u75 Z763 75),Z5163,Z7738,(R u75 Z763 75)⟩,⟨Z1848,Z5814,Z1848,Z1848⟩,⟨(R u48 Z2465 48),(R Z6656 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3388,(R Z7251 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z1164,Z5307,Z7827,Z1164⟩,⟨Z2004,(R Z6058 u89 89),Z2004,Z2004⟩,⟨Z2775,(R Z6870 u116 116),Z2775,Z2775⟩,⟨Z3644,Z7453,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4757,(R Z7576 u85 85),(R u69 Z341 69)⟩,⟨Z1479,Z5517,Z1479,Z1479⟩,⟨Z2189,Z6346,Z2189,Z2189⟩,⟨(R u51 Z3004 51),Z7020,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u9 Z619 9),Z4968,(R Z7669 u85 85),(R u9 Z619 9)⟩,⟨(R u96 Z1645 96),Z5720,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,(R Z6520 u89 89),Z2342,Z2342⟩,⟨Z3190,Z7169,Z3190,Z3190⟩⟩,⟨⟨(R u51 Z943 51),Z5218,Z7764,(R u51 Z943 51)⟩,⟨(R u69 Z1901 69),Z5860,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u112 Z2487 112),Z6708,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3456,Z7273,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z1218 32),Z5374,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,Z6112,Z2028,Z2028⟩,⟨Z2797,(R Z6906 u89 89),Z2797,Z2797⟩,⟨Z3701,(R Z7474 u116 116),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3813,(R (R (R Z7506 u82 82) u85 85) u116 116),Z186⟩,⟨Z1316,Z5429,Z1316,Z1316⟩,⟨(R u112 Z2074 112),(R Z6186 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2864,(R Z6951 u82 82),Z2864,Z2864⟩⟩,⟨⟨Z404,Z4798,Z7602,Z404⟩,⟨(R u32 Z1521 32),Z5562,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2248 48),(R Z6408 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3073,(R Z7096 u89 89),Z3073,Z3073⟩⟩,⟨⟨Z671,Z5072,(R Z7703 u89 89),Z671⟩,⟨Z1750,Z5753,Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z6572,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3264,(R Z7212 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5256,Z7789,(R (R Z1041 u82 82) u116 116)⟩,⟨Z1956,Z5956,Z1956,Z1956⟩,⟨(R u51 Z2634 51),Z6811,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3522,(R Z7409 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z263,Z3855,(R Z7534 u82 82),Z263⟩,⟨(R u75 Z1396 75),Z5473,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2146,Z6226,Z2146,Z2146⟩,⟨(R Z2942 u89 89),(R Z6982 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z498,Z4852,(R (R Z7633 u85 85) u89 89),Z498⟩,⟨(R u32 Z1574 32),Z5604,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2286 112),(R (R Z6450 u85 85) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7123 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z721,Z5137,(R (R Z7721 u89 89) u116 116),Z721⟩,⟨Z1818,Z5788,Z1818,Z1818⟩,⟨(R u112 Z2431 112),Z6620,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3339,(R Z7233 u85 85),Z3339,Z3339⟩⟩,⟨⟨Z1141,Z5287,Z7810,Z1141⟩,⟨Z1976,Z6020,Z1976,Z1976⟩,⟨Z2748,Z6849,Z2748,Z2748⟩,⟨Z3616,(R Z7434 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z308,Z3878,(R Z7551 u82 82),Z308⟩,⟨(R u96 Z1444 96),Z5495,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2176,Z6322,Z2176,Z2176⟩,⟨Z2988,Z7005,Z2988,Z2988⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4910,(R (R Z7654 u85 85) u116 116),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1606 96),Z5671,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,(R Z6497 u89 89),Z2327,Z2327⟩,⟨Z3156,Z7145,Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5184,Z7744,(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1865 u116 116),Z5831,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2474 112),(R Z6668 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3395,Z7257,Z3395,Z3395⟩⟩,⟨⟨(R Z1195 u85 85),Z5311,(R Z7835 u116 116),(R Z1195 u85 85)⟩,⟨Z2014,Z6070,Z2014,Z2014⟩,⟨Z2781,Z6881,Z2781,Z2781⟩,⟨Z3656,Z7457,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z353,Z4767,(R Z7581 u89 89),Z353⟩,⟨Z1483,Z5526,Z1483,Z1483⟩,⟨Z2217,(R (R Z6360 u82 82) u89 89),Z2217,Z2217⟩,⟨(R u51 Z3008 51),(R Z7024 u116 116),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u9 Z625 9),Z5011,(R (R Z7674 u85 85) u116 116),(R u9 Z625 9)⟩,⟨(R u96 Z1649 96),Z5727,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2346,(R Z6528 u89 89),Z2346,Z2346⟩,⟨Z3208,(R Z7190 u85 85),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5222,(R Z7770 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u69 Z1912 69),Z5864,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6724,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3463,(R Z7278 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u96 Z1232 96),Z5386,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6130,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2816,Z6910,Z2816,Z2816⟩,⟨Z3710,(R Z7478 u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3826,(R (R Z7515 u82 82) u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨Z1333,Z5436,Z1333,Z1333⟩,⟨Z2084,Z6194,Z2084,Z2084⟩,⟨Z2870,(R Z6957 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4803,(R Z7606 u116 116),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1532 32),Z5574,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z6416,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z7103,Z3078,Z3078⟩⟩,⟨⟨Z692,Z5091,(R Z7707 u89 89),Z692⟩,⟨(R (R Z1760 u66 66) u97 97),Z5764,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2402 48),(R Z6580 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7218,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5263,Z7796,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨(R u51 Z2638 51),(R Z6829 u89 89),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3531,Z7415,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3862,(R Z7538 u82 82),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1408 u89 89),Z5477,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2158,(R Z6296 u82 82),Z2158,Z2158⟩,⟨Z2962,(R (R Z6986 u89 89) u116 116),Z2962,Z2962⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4858,(R (R (R Z7637 u85 85) u89 89) u116 116),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1578 32),Z5614,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,(R Z6464 u85 85),Z2305,Z2305⟩,⟨Z3133,(R Z7127 u89 89),Z3133,Z3133⟩⟩,⟨⟨Z739,Z5144,(R Z7728 u89 89),Z739⟩,⟨Z1831,Z5801,Z1831,Z1831⟩,⟨(R u112 Z2435 112),(R Z6632 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3357,(R Z7239 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R Z1145 u85 85),Z5291,(R Z7818 u116 116),(R Z1145 u85 85)⟩,⟨Z1988,Z6032,Z1988,Z1988⟩,⟨(R (R Z2757 u50 50) u53 53),Z6856,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3620,(R (R Z7438 u89 89) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3883,(R (R Z7556 u82 82) u116 116),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5501,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2180,Z6330,Z2180,Z2180⟩,⟨Z2992,Z7009,Z2992,Z2992⟩⟩,⟨⟨(R Z590 u11 11),Z4923,(R Z7658 u85 85),(R Z590 u11 11)⟩,⟨(R u32 Z1628 32),Z5701,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,(R Z6502 u89 89),Z2333,Z2333⟩,⟨Z3165,Z7153,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5189,Z7750,(R u112 (R u96 Z819 96) 112)⟩,⟨Z1871,Z5835,Z1871,Z1871⟩,⟨(R u112 Z2478 112),Z6684,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3434,Z7261,Z3434,Z3434⟩⟩,⟨⟨(R Z1200 u85 85),Z5339,Z7844,(R Z1200 u85 85)⟩,⟨Z2019,(R Z6078 u116 116),Z2019,Z2019⟩,⟨Z2785,Z6892,Z2785,Z2785⟩,⟨Z3663,(R Z7462 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z359,Z4773,(R Z7585 u89 89),Z359⟩,⟨Z1489,Z5534,Z1489,Z1489⟩,⟨(R u75 Z2225 75),(R Z6372 u82 82),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3022 u57 57),Z7032,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z634,Z5041,(R Z7689 u89 89),Z634⟩,⟨(R u96 Z1653 96),Z5733,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6536,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3223,Z7195,Z3223,Z3223⟩⟩,⟨⟨Z992,Z5230,Z7775,Z992⟩,⟨Z1927,Z5868,Z1927,Z1927⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z6753 u89 89),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3489,Z7285,Z3489,Z3489⟩⟩,⟨⟨(R u96 Z1242 96),Z5399,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6138,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2827,Z6915,Z2827,Z2827⟩,⟨Z3733,Z7485,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3759,(R Z7494 u82 82),Z159⟩,⟨(R u9 Z1257 9),Z5413,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2058 112),Z6156,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2835 u115 115),Z6939,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z380,Z4779,Z7590,Z380⟩,⟨(R (R Z1514 u85 85) u89 89),Z5541,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u75 Z2231 75),(R Z6388 u82 82),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3044,(R Z7047 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u69 Z652 69),Z5060,(R Z7695 u89 89),(R u69 Z652 69)⟩,⟨(R u96 Z1658 96),Z5746,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2364 48),(R Z6548 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,(R Z7205 u82 82),Z3236,Z3236⟩⟩,⟨⟨Z1015,Z5238,Z7780,Z1015⟩,⟨Z1934,Z5879,Z1934,Z1934⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6786,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3500,(R (R Z7400 u82 82) u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3831,(R Z7524 u82 82),(R u69 (R u65 Z231 65) 69)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5453,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6208,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2892 u116 116),(R Z6965 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u9 Z460 9),Z4811,Z7616,(R u9 Z460 9)⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),(R Z6426 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3104 u116 116),(R Z7114 u85 85),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z702,Z5100,(R Z7714 u89 89),Z702⟩,⟨(R u51 Z1771 51),Z5781,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2408 48),Z6594,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,Z7225,Z3318,Z3318⟩⟩,⟨⟨Z1101,Z5268,Z7801,Z1101⟩,⟨Z1969,Z5992,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z6834 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3566,(R (R Z7423 u85 85) u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u69 Z283 69),Z3869,(R Z7544 u82 82),(R u69 Z283 69)⟩,⟨(R u32 Z1424 32),Z5484,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2166,(R Z6308 u89 89),Z2166,Z2166⟩,⟨(R (R Z2971 u50 50) u57 57),Z6992,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z545 75),Z4875,(R Z7643 u85 85),(R u75 Z545 75)⟩,⟨(R u96 Z1599 96),Z5647,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,(R Z6480 u85 85),Z2312,Z2312⟩,⟨Z3145,Z7135,Z3145,Z3145⟩⟩,⟨⟨Z748,Z5158,(R Z7735 u116 116),Z748⟩,⟨Z1844,Z5811,Z1844,Z1844⟩,⟨(R u48 Z2458 48),Z6646,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3378,(R Z7246 u89 89),Z3378,Z3378⟩⟩,⟨⟨Z1160,Z5304,Z7823,Z1160⟩,⟨Z1995,(R Z6048 u82 82),Z1995,Z1995⟩,⟨Z2772,Z6866,Z2772,Z2772⟩,⟨Z3639,(R Z7447 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4740,(R Z7569 u85 85),(R u69 Z330 69)⟩,⟨Z1466,Z5506,Z1466,Z1466⟩,⟨Z2186,Z6340,Z2186,Z2186⟩,⟨Z2997,Z7017,Z2997,Z2997⟩⟩,⟨⟨Z605,Z4935,(R Z7665 u85 85),Z605⟩,⟨(R u32 Z1642 32),Z5712,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R (R Z6512 u89 89) u116 116),Z2339,Z2339⟩,⟨Z3182,Z7163,Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5213,(R Z7757 u116 116),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5852,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2483 112),Z6696,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3452,Z7269,Z3452,Z3452⟩⟩,⟨⟨(R u32 Z1212 32),Z5371,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z6096,Z2025,Z2025⟩,⟨(R u51 Z2794 51),Z6902,(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3675,Z7471,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3763,(R (R Z7503 u82 82) u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1312,Z5422,Z1312,Z1312⟩,⟨(R u112 Z2067 112),Z6174,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,Z6944,Z2840,Z2840⟩⟩,⟨⟨Z400,Z4786,Z7598,Z400⟩,⟨(R (R Z1518 u85 85) u89 89),Z5555,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u75 Z2235 75),(R Z6400 u82 82),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3050 u115 115),(R Z7088 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u69 Z659 69),Z5069,(R Z7700 u89 89),(R u69 Z659 69)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5750,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6560,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3260,(R (R Z7209 u82 82) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5245,(R Z7784 u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1951,(R Z5930 u116 116),Z1951,Z1951⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6803 u82 82),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3517,(R Z7406 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z247,Z3848,(R Z7531 u82 82),Z247⟩,⟨Z1375,Z5460,Z1375,Z1375⟩,⟨Z2136,Z6221,Z2136,Z2136⟩,⟨(R u113 Z2930 113),(R Z6974 u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z475,Z4827,(R Z7621 u116 116),Z475⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2280 112),Z6440,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,(R Z7120 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z716,Z5116,(R (R Z7718 u89 89) u116 116),Z716⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5785,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2428 112),(R Z6608 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3333,(R Z7230 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z1119,Z5281,(R Z7805 u116 116),Z1119⟩,⟨Z1973,(R Z6006 u116 116),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6841,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3613,(R Z7429 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z293,Z3874,(R Z7548 u82 82),Z293⟩,⟨(R u32 Z1431 32),Z5492,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,Z6316,Z2170,Z2170⟩,⟨Z2985,Z7002,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4902,(R Z7650 u85 85),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1603 96),Z5658,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2318,(R Z6492 u85 85),Z2318,Z2318⟩,⟨Z3153,Z7142,Z3153,Z3153⟩⟩,⟨⟨Z774,Z5164,Z7739,Z774⟩,⟨Z1851,Z5815,Z1851,Z1851⟩,⟨(R u48 Z2471 48),(R Z6658 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3392,Z7254,Z3392,Z3392⟩⟩,⟨⟨Z1181,Z5308,Z7828,Z1181⟩,⟨Z2006,Z6062,Z2006,Z2006⟩,⟨Z2776,(R Z6872 u116 116),Z2776,Z2776⟩,⟨Z3652,Z7454,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4758,(R Z7578 u89 89),(R u69 Z342 69)⟩,⟨Z1480,Z5520,Z1480,Z1480⟩,⟨Z2200,Z6348,Z2200,Z2200⟩,⟨Z3005,Z7021,Z3005,Z3005⟩⟩,⟨⟨Z621,Z5001,(R Z7670 u85 85),Z621⟩,⟨(R u96 Z1646 96),Z5721,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2343,(R Z6522 u89 89),Z2343,Z2343⟩,⟨Z3191,Z7170,Z3191,Z3191⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5219,Z7766,(R (R Z957 u3 3) u17 17)⟩,⟨Z1905,Z5861,Z1905,Z1905⟩,⟨(R u113 Z2507 113),Z6712,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z7274,Z3458,Z3458⟩⟩,⟨⟨(R u32 Z1219 32),Z5379,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2029,Z6120,Z2029,Z2029⟩,⟨(R u51 Z2804 51),Z6907,(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3703,(R Z7475 u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3816,(R (R Z7510 u82 82) u85 85),Z187⟩,⟨Z1317,Z5430,Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z6188 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R Z6952 u82 82),Z2865,Z2865⟩⟩,⟨⟨Z405,Z4799,Z7603,Z405⟩,⟨(R u32 Z1522 32),Z5564,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2249 48),Z6412,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3074,Z7098,Z3074,Z3074⟩⟩,⟨⟨Z676,Z5075,(R Z7704 u89 89),Z676⟩,⟨Z1752,Z5757,Z1752,Z1752⟩,⟨(R u112 Z2388 112),Z6574,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7213 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1044,Z5257,Z7791,Z1044⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u51 Z2635 51),(R (R Z6818 u85 85) u89 89),(R u51 Z2635 51),(R u51 Z2635 51)⟩,⟨Z3524,(R Z7410 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z267,Z3859,(R Z7535 u82 82),Z267⟩,⟨(R u75 Z1403 75),Z5474,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2150,Z6228,Z2150,Z2150⟩,⟨Z2946,(R Z6983 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4854,(R (R Z7634 u85 85) u89 89),Z501⟩,⟨(R u32 Z1575 32),Z5605,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2287 112),(R (R Z6452 u85 85) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7124 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z723,Z5139,(R (R Z7722 u89 89) u116 116),Z723⟩,⟨Z1821,Z5792,Z1821,Z1821⟩,⟨(R u112 Z2432 112),Z6624,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3341,(R Z7235 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5288,Z7813,(R (R Z1142 u82 82) u85 85)⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨Z2749,(R Z6850 u116 116),Z2749,Z2749⟩,⟨Z3617,(R Z7435 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z309,Z3879,(R (R Z7552 u82 82) u116 116),Z309⟩,⟨(R u96 Z1445 96),Z5497,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2177,Z6324,Z2177,Z2177⟩,⟨Z2989,Z7006,Z2989,Z2989⟩⟩,⟨⟨Z565,Z4914,(R Z7655 u85 85),Z565⟩,⟨(R u96 Z1607 96),Z5679,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2328,(R Z6498 u89 89),Z2328,Z2328⟩,⟨Z3157,(R Z7146 u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5185,Z7746,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1866,Z5832,Z1866,Z1866⟩,⟨(R u112 Z2475 112),(R Z6672 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3397,Z7258,Z3397,Z3397⟩⟩,⟨⟨(R Z1196 u85 85),Z5312,(R Z7837 u116 116),(R Z1196 u85 85)⟩,⟨Z2015,Z6072,Z2015,Z2015⟩,⟨Z2782,(R Z6887 u82 82),Z2782,Z2782⟩,⟨Z3658,Z7459,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z354,Z4769,(R (R Z7582 u89 89) u116 116),Z354⟩,⟨Z1484,Z5528,Z1484,Z1484⟩,⟨(R u75 Z2219 75),(R Z6362 u82 82),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3009,(R Z7025 u116 116),Z3009,Z3009⟩⟩,⟨⟨Z628,Z5012,(R (R Z7675 u85 85) u116 116),Z628⟩,⟨(R u96 Z1650 96),Z5728,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R Z6530 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3210,(R Z7191 u89 89),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5224,Z7772,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u69 Z1913 69),Z5865,(R u69 Z1913 69),(R u69 Z1913 69)⟩,⟨(R u113 Z2553 113),(R Z6737 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,(R Z7279 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u96 Z1235 96),Z5389,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6133,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2821,(R Z6911 u116 116),Z2821,Z2821⟩,⟨Z3712,Z7479,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3827,(R (R (R Z7516 u82 82) u89 89) u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨Z1352,Z5437,Z1352,Z1352⟩,⟨(R (R Z2104 u33 33) u57 57),Z6200,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2876,(R Z6959 u85 85),Z2876,Z2876⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4804,(R Z7612 u116 116),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1533 32),Z5576,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z6420,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,(R Z7109 u85 85),Z3081,Z3081⟩⟩,⟨⟨Z693,Z5092,(R Z7708 u89 89),Z693⟩,⟨(R (R Z1761 u66 66) u97 97),Z5765,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2403 48),Z6584,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7219,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5264,(R Z7797 u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1963,Z5972,Z1963,Z1963⟩,⟨Z2645,(R Z6830 u89 89),Z2645,Z2645⟩,⟨Z3533,Z7416,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3863,(R Z7539 u82 82),(R u69 Z276 69)⟩,⟨(R u32 Z1414 32),Z5478,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2159,Z6298,Z2159,Z2159⟩,⟨Z2965,(R Z6987 u89 89),Z2965,Z2965⟩⟩,⟨⟨(R Z508 u73 73),Z4859,(R (R Z7638 u85 85) u89 89),(R Z508 u73 73)⟩,⟨(R u32 Z1579 32),Z5621,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2306,(R Z6468 u85 85),Z2306,Z2306⟩,⟨Z3134,Z7128,Z3134,Z3134⟩⟩,⟨⟨Z740,Z5145,(R Z7730 u89 89),Z740⟩,⟨Z1834,Z5807,Z1834,Z1834⟩,⟨(R u112 Z2436 112),Z6636,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3359,(R Z7240 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5293,(R Z7819 u116 116),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1989,Z6036,Z1989,Z1989⟩,⟨(R (R Z2759 u50 50) u53 53),Z6861,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3632,(R Z7439 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3885,(R Z7559 u82 82),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5502,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2182,Z6332,Z2182,Z2182⟩,⟨Z2993,Z7011,Z2993,Z2993⟩⟩,⟨⟨Z591,Z4926,(R Z7659 u85 85),Z591⟩,⟨(R u32 Z1629 32),Z5702,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2334,(R Z6504 u89 89),Z2334,Z2334⟩,⟨Z3166,Z7154,Z3166,Z3166⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5191,Z7751,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1873,Z5836,Z1873,Z1873⟩,⟨(R u112 Z2479 112),Z6688,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3436,Z7262,Z3436,Z3436⟩⟩,⟨⟨(R u32 Z1203 32),Z5342,Z7849,(R u32 Z1203 32)⟩,⟨Z2020,(R Z6080 u116 116),Z2020,Z2020⟩,⟨Z2786,Z6894,Z2786,Z2786⟩,⟨Z3665,Z7466,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z360,Z4774,(R Z7586 u89 89),Z360⟩,⟨Z1490,Z5537,Z1490,Z1490⟩,⟨Z2226,(R Z6376 u82 82),Z2226,Z2226⟩,⟨Z3031,Z7034,Z3031,Z3031⟩⟩,⟨⟨(R u9 Z637 9),Z5053,(R Z7690 u89 89),(R u9 Z637 9)⟩,⟨(R u96 Z1654 96),Z5740,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2360 48),Z6540,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3225,(R Z7196 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z993,Z5231,(R Z7776 u116 116),Z993⟩,⟨Z1929,Z5869,Z1929,Z1929⟩,⟨(R u51 (R u49 Z2576 49) 51),Z6761,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3491,Z7288,Z3491,Z3491⟩⟩,⟨⟨(R u96 Z1244 96),Z5402,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6140,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2828,(R Z6932 u82 82),Z2828,Z2828⟩,⟨Z3735,Z7486,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3760,(R (R Z7495 u82 82) u116 116),Z160⟩,⟨(R u9 Z1260 9),Z5414,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2061 112),Z6160,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2836 u115 115),(R Z6940 u116 116),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z391,Z4780,(R Z7591 u116 116),Z391⟩,⟨(R Z1515 u89 89),Z5543,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2232,(R Z6392 u82 82),Z2232,Z2232⟩,⟨(R Z3046 u115 115),Z7050,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u69 Z653 69),Z5062,(R Z7697 u89 89),(R u69 Z653 69)⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨(R u112 Z2375 112),Z6552,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3248,(R Z7206 u82 82),Z3248,Z3248⟩⟩,⟨⟨Z1021,Z5239,Z7781,Z1021⟩,⟨Z1943,Z5895,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2587 49) 51),(R (R Z6795 u82 82) u89 89),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3510,(R Z7402 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3832,(R (R Z7525 u82 82) u116 116),(R u69 (R u65 Z233 65) 69)⟩,⟨(R (R Z1358 u82 82) u89 89),Z5455,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6210 u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),Z6969,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u9 Z469 9),Z4812,Z7617,(R u9 Z469 9)⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z6428 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,(R Z7116 u85 85),Z3105,Z3105⟩⟩,⟨⟨Z703,Z5101,(R Z7715 u89 89),Z703⟩,⟨(R (R Z1787 u3 3) u33 33),Z5782,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2409 48),Z6596,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,(R (R Z7227 u85 85) u89 89),Z3322,Z3322⟩⟩,⟨⟨Z1102,Z5269,Z7802,Z1102⟩,⟨Z1970,Z5994,Z1970,Z1970⟩,⟨(R u113 Z2712 113),(R Z6835 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3575,(R Z7425 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z287,Z3870,(R Z7545 u82 82),Z287⟩,⟨(R u32 Z1425 32),Z5486,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6310,Z2167,Z2167⟩,⟨Z2978,Z6994,Z2978,Z2978⟩⟩,⟨⟨(R u75 Z548 75),Z4885,(R Z7645 u85 85),(R u75 Z548 75)⟩,⟨(R u96 Z1600 96),Z5649,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,(R Z6484 u85 85),Z2313,Z2313⟩,⟨Z3147,Z7137,Z3147,Z3147⟩⟩,⟨⟨(R Z749 u11 11),Z5160,Z7736,(R Z749 u11 11)⟩,⟨Z1845,Z5812,Z1845,Z1845⟩,⟨(R u48 Z2461 48),Z6648,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3380,Z7248,Z3380,Z3380⟩⟩,⟨⟨Z1161,Z5305,Z7824,Z1161⟩,⟨Z1996,(R Z6054 u85 85),Z1996,Z1996⟩,⟨Z2773,Z6867,Z2773,Z2773⟩,⟨Z3641,Z7449,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z336,Z4750,(R Z7571 u85 85),Z336⟩,⟨Z1475,Z5507,Z1475,Z1475⟩,⟨Z2187,Z6342,Z2187,Z2187⟩,⟨Z2998,Z7018,Z2998,Z2998⟩⟩,⟨⟨Z617,Z4951,(R (R Z7667 u85 85) u116 116),Z617⟩,⟨(R u96 Z1643 96),Z5715,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,(R Z6514 u89 89),Z2340,Z2340⟩,⟨Z3184,Z7165,Z3184,Z3184⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5214,(R Z7758 u116 116),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1899,Z5858,Z1899,Z1899⟩,⟨(R u112 Z2484 112),Z6700,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3454,Z7270,Z3454,Z3454⟩⟩,⟨⟨(R u32 Z1215 32),Z5372,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2026,Z6100,Z2026,Z2026⟩,⟨Z2795,(R Z6903 u82 82),Z2795,Z2795⟩,⟨Z3677,Z7472,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3764,(R (R Z7504 u82 82) u85 85),Z184⟩,⟨Z1314,Z5423,Z1314,Z1314⟩,⟨(R u112 Z2070 112),(R Z6178 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2841,(R Z6946 u82 82),Z2841,Z2841⟩⟩,⟨⟨Z401,Z4790,(R Z7599 u116 116),Z401⟩,⟨Z1519,Z5558,Z1519,Z1519⟩,⟨Z2236,(R Z6405 u89 89),Z2236,Z2236⟩,⟨(R Z3051 u115 115),(R (R Z7089 u82 82) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z660,Z5070,(R Z7701 u89 89),Z660⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5751,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z6564,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3261,(R Z7210 u82 82),Z3261,Z3261⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5253,(R Z7785 u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1953,Z5934,Z1953,Z1953⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6804 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3519,(R Z7407 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z261,Z3849,(R Z7532 u82 82),Z261⟩,⟨(R Z1385 u11 11),Z5462,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2144,Z6222,Z2144,Z2144⟩,⟨(R u113 Z2933 113),(R Z6975 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4848,(R Z7622 u116 116),Z478⟩,⟨Z1570,Z5599,Z1570,Z1570⟩,⟨(R u112 Z2281 112),Z6444,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,(R Z7121 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z719,Z5120,(R (R Z7719 u89 89) u116 116),Z719⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5786,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2429 112),Z6612,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3335,(R Z7231 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z1121,Z5283,(R Z7806 u116 116),Z1121⟩,⟨Z1974,(R Z6008 u116 116),Z1974,Z1974⟩,⟨(R u113 Z2724 113),(R Z6842 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3614,(R Z7430 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3875,(R Z7549 u82 82),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5493,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2171,Z6318,Z2171,Z2171⟩,⟨Z2986,(R Z7003 u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4903,(R Z7652 u85 85),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1604 96),Z5661,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,(R Z6494 u89 89),Z2319,Z2319⟩,⟨Z3154,Z7143,Z3154,Z3154⟩⟩,⟨⟨Z777,Z5171,Z7740,Z777⟩,⟨Z1853,Z5816,Z1853,Z1853⟩,⟨(R u112 Z2472 112),(R Z6660 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3393,Z7255,Z3393,Z3393⟩⟩,⟨⟨Z1192,Z5309,Z7829,Z1192⟩,⟨Z2009,Z6064,Z2009,Z2009⟩,⟨Z2777,(R Z6873 u116 116),Z2777,Z2777⟩,⟨Z3653,(R Z7455 u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z346,Z4761,(R Z7579 u89 89),Z346⟩,⟨Z1481,Z5522,Z1481,Z1481⟩,⟨Z2201,(R (R Z6356 u82 82) u85 85),Z2201,Z2201⟩,⟨Z3006,(R Z7022 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z622,Z5007,(R Z7671 u85 85),Z622⟩,⟨(R u96 Z1647 96),Z5723,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2344,(R Z6524 u89 89),Z2344,Z2344⟩,⟨Z3202,Z7172,Z3202,Z3202⟩⟩,⟨⟨Z967,Z5220,Z7768,Z967⟩,⟨(R u69 Z1906 69),Z5862,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u113 Z2508 113),(R Z6720 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z7275,Z3460,Z3460⟩⟩,⟨⟨(R u32 Z1221 32),Z5381,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2030,(R Z6124 u85 85),Z2030,Z2030⟩,⟨(R u51 Z2805 51),Z6908,(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3704,(R Z7476 u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3817,(R (R Z7513 u82 82) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨Z1325,Z5432,Z1325,Z1325⟩,⟨Z2079,(R Z6192 u89 89),Z2079,Z2079⟩,⟨Z2866,(R (R Z6953 u82 82) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4800,Z7604,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1523 32),Z5565,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z6413,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3075,Z7100,Z3075,Z3075⟩⟩,⟨⟨Z678,Z5081,(R Z7705 u89 89),Z678⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R u112 Z2389 112),Z6576,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7215 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5259,Z7792,(R (R Z1064 u17 17) u53 53)⟩,⟨Z1958,Z5962,Z1958,Z1958⟩,⟨(R u51 Z2636 51),(R Z6822 u85 85),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3525,(R Z7412 u89 89),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3860,(R Z7536 u82 82),(R (R Z268 u2 2) u5 5)⟩,⟨(R u75 Z1405 75),Z5475,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2153,Z6232,Z2153,Z2153⟩,⟨Z2958,(R Z6984 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z504,Z4855,(R (R Z7635 u85 85) u89 89),Z504⟩,⟨(R u32 Z1576 32),Z5607,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,(R Z6456 u85 85),Z2295,Z2295⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7125 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z5140,(R Z7723 u89 89),Z724⟩,⟨Z1822,Z5794,Z1822,Z1822⟩,⟨(R u112 Z2433 112),Z6628,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3352,(R Z7236 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5289,Z7815,(R (R Z1143 u82 82) u85 85)⟩,⟨Z1978,Z6024,Z1978,Z1978⟩,⟨Z2750,Z6854,Z2750,Z2750⟩,⟨Z3618,(R Z7436 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z310,Z3880,(R (R Z7553 u82 82) u116 116),Z310⟩,⟨(R u96 Z1446 96),Z5498,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2178,(R Z6326 u116 116),Z2178,Z2178⟩,⟨Z2990,Z7007,Z2990,Z2990⟩⟩,⟨⟨Z581,Z4916,(R Z7656 u85 85),Z581⟩,⟨(R u96 Z1608 96),Z5686,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,(R Z6499 u89 89),Z2329,Z2329⟩,⟨Z3158,Z7148,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5186,(R Z7748 u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1869 u116 116),Z5833,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2476 112),Z6676,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3399,(R Z7259 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R Z1197 u85 85),Z5335,(R Z7838 u116 116),(R Z1197 u85 85)⟩,⟨Z2016,Z6074,Z2016,Z2016⟩,⟨Z2783,(R Z6889 u85 85),Z2783,Z2783⟩,⟨Z3660,Z7460,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z356,Z4770,(R Z7583 u89 89),Z356⟩,⟨Z1485,Z5529,Z1485,Z1485⟩,⟨Z2223,(R Z6364 u82 82),Z2223,Z2223⟩,⟨(R u51 Z3016 51),(R Z7026 u116 116),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u9 Z630 9),Z5022,(R (R Z7676 u85 85) u116 116),(R u9 Z630 9)⟩,⟨(R u96 Z1651 96),Z5730,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R Z6532 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,Z7192,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5225,Z7773,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1918 u97 97),Z5866,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2554 113),(R Z6750 u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3467,(R Z7280 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u96 Z1236 96),Z5393,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z6135,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2822,Z6912,Z2822,Z2822⟩,⟨Z3713,Z7481,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3828,(R (R Z7517 u82 82) u89 89),(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5440,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2110,Z6204,Z2110,Z2110⟩,⟨(R Z2888 u116 116),(R Z6960 u89 89),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4806,Z7613,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1534 32),Z5577,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z6421,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3099 u116 116),(R Z7111 u85 85),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z694,Z5093,(R Z7710 u89 89),Z694⟩,⟨(R (R Z1762 u66 66) u97 97),Z5767,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2404 48),Z6588,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7220,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1095,Z5265,Z7798,Z1095⟩,⟨Z1966,(R Z5982 u85 85),Z1966,Z1966⟩,⟨Z2646,(R Z6831 u89 89),Z2646,Z2646⟩,⟨Z3553,(R Z7417 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3864,(R (R Z7540 u82 82) u116 116),(R u69 Z277 69)⟩,⟨(R u32 Z1418 32),Z5479,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2162,(R Z6302 u85 85),Z2162,Z2162⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6988 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4860,(R (R Z7639 u85 85) u89 89),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1580 32),Z5622,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2307,(R (R Z6470 u85 85) u116 116),Z2307,Z2307⟩,⟨Z3139,Z7130,Z3139,Z3139⟩⟩,⟨⟨(R Z745 u11 11),Z5146,(R Z7732 u89 89),(R Z745 u11 11)⟩,⟨Z1839,Z5808,Z1839,Z1839⟩,⟨(R u112 Z2437 112),Z6640,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3372,(R Z7241 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z1147 u82 82),Z5296,(R Z7820 u116 116),(R Z1147 u82 82)⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨Z2763,(R Z6863 u116 116),Z2763,Z2763⟩,⟨Z3633,(R Z7440 u89 89),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3886,(R Z7562 u82 82),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5503,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6334,Z2183,Z2183⟩,⟨Z2994,Z7012,Z2994,Z2994⟩⟩,⟨⟨(R u75 Z593 75),Z4929,(R Z7660 u85 85),(R u75 Z593 75)⟩,⟨(R u32 Z1631 32),Z5704,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2335,(R Z6506 u89 89),Z2335,Z2335⟩,⟨Z3167,Z7156,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5192,Z7752,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5837,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6692,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3437,Z7263,Z3437,Z3437⟩⟩,⟨⟨(R u32 Z1206 32),Z5343,Z7852,(R u32 Z1206 32)⟩,⟨Z2021,Z6084,Z2021,Z2021⟩,⟨Z2787,Z6896,Z2787,Z2787⟩,⟨Z3666,(R Z7468 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z377,Z4776,(R Z7587 u89 89),Z377⟩,⟨Z1502,Z5538,Z1502,Z1502⟩,⟨(R u75 Z2228 75),(R (R Z6378 u82 82) u116 116),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3032,Z7036,Z3032,Z3032⟩⟩,⟨⟨(R u69 Z646 69),Z5055,(R (R Z7691 u89 89) u116 116),(R u69 Z646 69)⟩,⟨(R u96 Z1655 96),Z5743,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2361 48),Z6541,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3226,Z7197,Z3226,Z3226⟩⟩,⟨⟨Z999,Z5232,Z7777,Z999⟩,⟨Z1930,Z5870,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6762,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3493,Z7290,Z3493,Z3493⟩⟩,⟨⟨(R u96 Z1245 96),Z5410,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6146 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2829,(R Z6934 u85 85),Z2829,Z2829⟩,⟨Z3741,Z7488,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31666 ok31666)
