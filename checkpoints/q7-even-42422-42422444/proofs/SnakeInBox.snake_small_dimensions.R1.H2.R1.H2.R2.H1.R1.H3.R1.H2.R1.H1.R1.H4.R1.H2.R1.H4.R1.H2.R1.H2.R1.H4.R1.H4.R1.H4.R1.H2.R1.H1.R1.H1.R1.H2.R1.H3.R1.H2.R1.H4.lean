import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s23756 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9002758782482003574796) (lf 90117) (lf 90117)) (node (lf 3825639465) (lf 1107976775717699622) (lf 3825639465) (lf 3825639465)) (lf 17114587295) (lf 3539277)) (node (node (lf 50029859676187) (lf 8560036925811680657422) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 134148203888708) (lf 17114325151) (lf 17114325151)) (lf 16175145169) (lf 3473789)) (node (node (lf 1324087980348203042) (lf 8560036932408750424090) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14027432077) (lf 138555311210682) (lf 1080977167783411747)) (node (node (lf 7583703081) (lf 9002812838871671652388) (lf 7583703081) (lf 7583703081)) (lf 5973385289) (lf 3391773) (lf 91270270238758))) (node (node (node (lf 5033287691) (lf 1098955282677530636) (lf 5033287691) (lf 5033287691)) (node (lf 34638576115739) (lf 97862038356018) (lf 34638576115739) (lf 34638576115739)) (lf 9445732885817342951584) (lf 3375457)) (node (node (lf 1286173) (lf 78070829056014) (lf 1286173) (lf 1286173)) (node (lf 1450145) (lf 134148203823174) (lf 1450145) (lf 1450145)) (lf 138554908508340) (lf 11543085080)) (node (node (lf 11879653541) (lf 1044919782925172762) (lf 11879653541) (lf 11879653541)) (lf 130856783577295) (lf 115457138711704186097745982) (lf 8043708243428550230044)) (node (node (lf 102816619602099) (lf 1107975676206039076) (lf 102816619602099) (lf 102816619602099)) (lf 67626341195859) (lf 3227943) (lf 8657715270))) (node (node (node (lf 25840603766799) (lf 1044912086343893004) (lf 25840603766799) (lf 25840603766799)) (node (lf 9224227824150620029082) (lf 1098976173398507570) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1117024664621220008) (lf 3211631)) (node (node (lf 10671579279) (lf 1107963581578166286) (lf 10671579279) (lf 10671579279)) (node (lf 48933166964805) (lf 137447141425226) (lf 48933166964805) (lf 48933166964805)) (lf 2039929) (lf 927828389891694622)) (node (node (lf 11879686285) (lf 1107970178647932954) (lf 11879686285) (lf 11879686285)) (lf 16174948553) (lf 2105593) (lf 78073983172622)) (node (node (lf 134702859460787) (lf 9003083054849314373668) (lf 134702859460787) (lf 134702859460787)) (lf 1810525) (lf 3424567) (lf 8559928838321111941132))) (node (node (node (lf 11879456909) (lf 6125057700878335901710) (lf 11879456909) (lf 11879456909)) (node (lf 12684992669) (lf 9224480020227832070194) (lf 12684992669) (lf 12684992669)) (lf 61030076637231) (lf 3309943)) (node (node (lf 319523) (lf 6125057707475405668378) (lf 319523) (lf 319523)) (node (lf 58829979639883) (lf 1126030756914511954) (lf 58829979639883) (lf 58829979639883)) (lf 9445854496202495295672) (lf 113261777895476)) (node (node (lf 11879702671) (lf 6567788577942053109796) (lf 11879702671) (lf 11879702671)) (lf 12544308438262711230532) (lf 3514795) (lf 1071945232335880218)) (node (node (lf 12416639155) (lf 91264431718438) (lf 12416639155) (lf 12416639155)) (lf 1826911) (lf 3162439) (lf 6567779557548658819084)))) (node (node (node (node (lf 2483134469) (lf 801717704183922700) (lf 2483134469) (lf 2483134469)) (node (lf 8120639529) (lf 1098969576328806438) (lf 8120639529) (lf 8120639529)) (lf 1827037) (lf 3227987)) (node (node (lf 10404368998033204142090) (lf 9224119712466432475150) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 466977) (lf 1099005860212703300) (lf 466977) (lf 466977)) (lf 68727597867061) (lf 9663963152)) (node (node (lf 12215189671) (lf 9224119719063502241818) (lf 12215189671) (lf 12215189671)) (lf 44535523139599) (lf 114852675792889672658288700) (lf 138552693194836)) (node (node (lf 11879702673) (lf 90164920090660) (lf 11879702673) (lf 11879702673)) (lf 5973286937) (lf 3522845) (lf 97867339972658))) (node (node (node (lf 15944059559941) (lf 76971317444620) (lf 15944059559941) (lf 15944059559941)) (node (lf 11585104751532957909018) (lf 1107983372787417138) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 66528037642281) (lf 3490145)) (node (node (lf 10537361549) (lf 1107963581578117134) (lf 10537361549) (lf 10537361549)) (node (lf 46734412128261) (lf 134148203888710) (lf 46734412128261) (lf 46734412128261)) (lf 1684415537923154006) (lf 14630469656)) (node (node (lf 15637881001) (lf 1125984577425801242) (lf 15637881001) (lf 15637881001)) (lf 5436465229) (lf 140204578824383) (lf 9298140911126400680014)) (node (node (lf 12483723443) (lf 1071946878650236964) (lf 12483723443) (lf 12483723443)) (lf 67626072694859) (lf 3424553) (lf 130849266286625))) (node (node (node (lf 9961593105864873598986) (lf 9224470992137856385036) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4094074909) (lf 1071954575231696946) (lf 4094074909) (lf 4094074909)) (lf 16980517069) (lf 3342703)) (node (node (lf 12819095695) (lf 1098956382189273102) (lf 12819095695) (lf 12819095695)) (node (lf 12101460473106039095364) (lf 1126027458379579466) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 113643749955257345633878072) (lf 927833887449874467)) (node (node (lf 1417381) (lf 1098962979259039770) (lf 1417381) (lf 1417381)) (lf 1522266157846528083) (lf 3195139) (lf 78070828769294)) (node (node (lf 134702591025317) (lf 9224471005331995918372) (lf 134702591025317) (lf 134702591025317)) (lf 8389369941) (lf 3375425) (lf 6051225687487578062860))) (node (node (node (lf 1736860) (lf 738668409180684302) (lf 1736860) (lf 1736860)) (node (lf 8523341883) (lf 130849266253892) (lf 8523341883) (lf 8523341883)) (lf 13503584176538449985582) (lf 3449251)) (node (node (lf 29139809902597) (lf 738675006250450970) (lf 29139809902597) (lf 29139809902597)) (node (lf 12175328519692063703115) (lf 9224480053213180903534) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 69827243630683) (lf 927841584031383587)) (node (node (lf 11745419407) (lf 747687703600218148) (lf 11745419407) (lf 11745419407)) (lf 48934106587207) (lf 3211535) (lf 1125988427864424474)) (node (node (lf 16577405111) (lf 1107976775717650470) (lf 16577405111) (lf 16577405111)) (lf 8523604047) (lf 3293511) (lf 8560027917512914272268)))) (node (node (node (node (lf 1376400) (lf 8781451896792614846476) (lf 1376400) (lf 1376400)) (node (lf 16711622839) (lf 9003056034351061729318) (lf 16711622839) (lf 16711622839)) (lf 1810649) (lf 3391829)) (node (node (lf 102815008792731) (lf 801718804500856846) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564861) (lf 1108016358136594500) (lf 1564861) (lf 1564861)) (lf 1675405039931916340) (lf 9663873040)) (node (node (lf 57727112241189) (lf 801725401570623514) (lf 57727112241189) (lf 57727112241189)) (lf 43435743043599) (lf 139105067245789) (lf 702640708586242064)) (node (node (lf 16174686381) (lf 1098968476817063972) (lf 16174686381) (lf 16174686381)) (lf 16711885015) (lf 3522847) (lf 97865192521778))) (node (node (node (lf 81000834017453136196747268) (lf 1107962482066505740) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16845873339) (lf 1044932977064722482) (lf 16845873339) (lf 16845873339)) (lf 1621357445551554600) (lf 3195235)) (node (node (lf 12684861581) (lf 1071934784022298638) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857246212) (lf 1099009158747635782) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 140204444672215) (lf 102265050841116)) (node (node (lf 1425580) (lf 1071941381092065306) (lf 1425580) (lf 1425580)) (lf 7583965261) (lf 9445881521099197104318) (lf 738678858970333196)) (node (node (lf 33538661834789) (lf 1044925280483426340) (lf 33538661834789) (lf 33538661834789)) (lf 104576584825608357357895706) (lf 3359023) (lf 5682236762817187397644))) (node (node (node (lf 113260302041231) (lf 693632412504244238) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107741) (lf 9003056040948131495986) (lf 8389107741) (lf 8389107741)) (lf 16913399980) (lf 3539313)) (node (node (lf 270367) (lf 9003056021156922195982) (lf 270367) (lf 270367)) (node (lf 15638143177) (lf 1108019656671526986) (lf 15638143177) (lf 15638143177)) (lf 136905775456473) (lf 119858310889516)) (node (node (lf 11879686309) (lf 9076843004048964386842) (lf 11879686309) (lf 11879686309)) (lf 1744981) (lf 3260675) (lf 801725404724740122)) (node (node (lf 16443220149) (lf 801731998103519270) (lf 16443220149) (lf 16443220149)) (lf 14832853197) (lf 3522881) (lf 693631313126834188))) (node (node (node (lf 1491102) (lf 9002749776382260445198) (lf 1491102) (lf 1491102)) (node (lf 12819325103) (lf 5503533124) (lf 12819325103) (lf 12819325103)) (lf 131957436039342) (lf 3187075)) (node (node (lf 10773132750418740527108) (lf 9002749782979330211866) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12175328519692063694858) (lf 13946297033705294348346) (lf 116561655005256)) (node (node (lf 16040452239) (lf 9076545771971115532324) (lf 16040452239) (lf 16040452239)) (lf 12618104422856315822150) (lf 3457297) (lf 90164517175329)) (node (node (lf 12819292327) (lf 1071947978161831974) (lf 12819292327) (lf 12819292327)) (lf 14967070927) (lf 3195211) (lf 9224110704167666089996)))) (node (node (node (node (lf 1006739467) (lf 76970780557324) (lf 1006739467) (lf 1006739467)) (node (lf 1116994424628740264) (lf 9076897053841562697766) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1777873) (lf 3473751)) (node (node (lf 119857371906203) (lf 9076599803072016171022) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548473) (lf 1126035154961088580) (lf 1548473) (lf 1548473)) (lf 139104664330421) (lf 138548129792016)) (node (node (lf 128104984289447) (lf 9224173762259030786074) (lf 128104984289447) (lf 128104984289447)) (lf 61028197523471) (lf 9445872513900345000124) (lf 1080943082922508304)) (node (node (lf 32439284441139) (lf 90165456977956) (lf 32439284441139) (lf 32439284441139)) (lf 1794139) (lf 3309861) (lf 134149076582468))) (node (node (node (lf 112161729937549) (lf 1071933684510703628) (lf 112161729937549) (lf 112161729937549)) (node (lf 12550824091) (lf 1125997771565350962) (lf 12550824091) (lf 12550824091)) (lf 136355549880520) (lf 3342691)) (node (node (lf 34636696870927) (lf 78070829105166) (lf 34636696870927) (lf 34636696870927)) (node (lf 179226167279687) (lf 127550328815690) (lf 179226167279687) (lf 179226167279687)) (lf 139654621749462) (lf 117658213859356)) (node (node (lf 26941055082509) (lf 84667898871834) (lf 26941055082509) (lf 26941055082509)) (lf 16174948559) (lf 1056889) (lf 747675606019481614)) (node (node (lf 101716973740197) (lf 1125990074984054820) (lf 101716973740197) (lf 101716973740197)) (lf 122060556427418) (lf 3277107) (lf 639588117464072204))) (node (node (node (lf 10035389090458612408334) (lf 8781343811501069385742) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16980091067) (lf 9076870038840868192306) (lf 16980091067) (lf 16980091067)) (lf 69826572574827) (lf 3342709)) (node (node (lf 1319071) (lf 9224443971639603740686) (lf 1319071) (lf 1319071)) (node (lf 43435877294091) (lf 1099005860212703314) (lf 43435877294091) (lf 43435877294091)) (lf 136905641107641) (lf 927837185984806947)) (node (node (lf 26941189316623) (lf 9224443978236673507354) (lf 26941189316623) (lf 26941189316623)) (lf 64327672045651) (lf 3326211) (lf 88521021407258)) (node (node (lf 31339772796967) (lf 9002812839971183280166) (lf 31339772796967) (lf 31339772796967)) (lf 14832803997) (lf 3227973) (lf 9002704739286475030540))) (node (node (node (lf 1261056277933719577) (lf 747675608032788494) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12819292319) (lf 135247849668676) (lf 12819292319) (lf 12819292319)) (lf 13577380161131920359472) (lf 3309947)) (node (node (lf 1368103) (lf 747682205102555162) (lf 1368103) (lf 1368103)) (lf 42336231399437) (lf 140204578660539) (lf 116561923440716)) (node (node (lf 3288719405) (lf 801730898591891492) (lf 3288719405) (lf 3288719405)) (lf 1777753) (lf 3244315) (lf 90164919828513)) (node (node (lf 9076653869361651925158) (lf 91264968638502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114587351) (lf 3342667) (lf 747674508923813900))))) (node (node (node (node (node (lf 286725) (lf 9076545758776975998988) (lf 286725) (lf 286725)) (node (lf 3825639449) (lf 1125991174495617062) (lf 3825639449) (lf 3825639449)) (lf 761889) (lf 3457359)) (node (node (lf 50031738724379) (lf 8781397854696597929998) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371806279240076607646) (lf 135247849734212) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16175145137) (lf 3506557)) (node (node (lf 100617059377319) (lf 8781397861293667696666) (lf 100617059377319) (lf 100617059377319)) (lf 14832738445) (lf 139654822838458) (lf 138552290541646)) (node (node (lf 7583703057) (lf 9076599815166644076580) (lf 7583703057) (lf 7583703057)) (lf 8120901717) (lf 3440925) (lf 91268122755110))) (node (node (node (lf 5033385995) (lf 1107962482066489356) (lf 5033385995) (lf 5033385995)) (node (lf 67623924949019) (lf 1044932977064706098) (lf 67623924949019) (lf 67623924949019)) (lf 876579) (lf 3408225)) (node (node (lf 10478164998020239958042) (lf 1044913185855406094) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 135247849668678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2023543) (lf 11677319192)) (node (node (lf 12416524453) (lf 1071941381092048922) (lf 12416524453) (lf 12416524453)) (lf 122059751022734) (lf 115457138711701987074490430) (lf 8043708252224643252268)) (node (node (lf 102266796671155) (lf 1125990074983956516) (lf 102266796671155) (lf 102266796671155)) (lf 52232909905947) (lf 3260711) (lf 127552006717510))) (node (node (node (lf 43433863667727) (lf 1125976880844521484) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548349) (lf 1107983372787466290) (lf 1548349) (lf 1548349)) (lf 8255299691) (lf 3244399)) (node (node (lf 12819095707) (lf 1125977980356083726) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 1071984262045827146) (lf 57729259987013) (lf 57729259987013)) (lf 66528440393833) (lf 113260301500446)) (node (node (lf 1450157) (lf 1125984577425850394) (lf 1450157) (lf 1450157)) (lf 14027399313) (lf 2105585) (lf 78073983189006)) (node (node (lf 12148170917) (lf 9076870031144286797860) (lf 12148170917) (lf 12148170917)) (lf 6241869909) (lf 3391803) (lf 9002650696090946486284))) (node (node (node (lf 14026940557) (lf 6567779558648170446862) (lf 14026940557) (lf 14026940557)) (node (lf 16980091053) (lf 4966629444) (lf 16980091053) (lf 16980091053)) (lf 13503584177088541573198) (lf 3342711)) (node (node (lf 417827) (lf 6567779565245240213530) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 1108019656671526994) (lf 50033081278475) (lf 50033081278475)) (lf 2056315) (lf 119858847760436)) (node (node (lf 16040468655) (lf 747687702660694052) (lf 16040468655) (lf 16040468655)) (lf 16443449557) (lf 3547567) (lf 1098966830100152346)) (node (node (lf 135802102669491) (lf 91264968589350) (lf 135802102669491) (lf 135802102669491)) (lf 6376087639) (lf 3211591) (lf 738667309400621068)))) (node (node (node (node (lf 4630618117) (lf 801717704452358156) (lf 4630618117) (lf 4630618117)) (node (lf 8120639513) (lf 1107976775717765158) (lf 8120639513) (lf 8120639513)) (lf 1827033) (lf 3277139)) (node (node (lf 10404369013426501156891) (lf 801718803561332750) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1056825) (lf 1108013059601662020) (lf 1056825) (lf 1056825)) (lf 66528305913909) (lf 10469269532)) (node (node (lf 12215238823) (lf 801725400631099418) (lf 12215238823) (lf 12215238823)) (lf 44535523106831) (lf 14020102025499227422780) (lf 138552827412566)) (node (node (lf 16174686383) (lf 90165456961572) (lf 16174686383) (lf 16174686383)) (lf 8120901657) (lf 3359007) (lf 97865192489010))) (node (node (node (lf 24740957921293) (lf 1044912086343794700) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685107379) (lf 1125997771565334578) (lf 12685107379) (lf 12685107379)) (lf 62129453998121) (lf 3514795)) (node (node (lf 12684861595) (lf 1125977980356034574) (lf 12684861595) (lf 12684861595)) (node (lf 1459212463857270853) (lf 137447141425222) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1684415537923153974) (lf 16912449560)) (node (node (lf 8560118009301034123428) (lf 84667361968154) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436465225) (lf 140204310388959) (lf 9371927887421373104206)) (node (node (lf 12483739827) (lf 1098968476817113124) (lf 12483739827) (lf 12483739827)) (lf 50033349713947) (lf 3440941) (lf 137447141359649))) (node (node (node (lf 96217938927759) (lf 6051225688587089690638) (lf 96217938927759) (lf 96217938927759)) (node (lf 8389107765) (lf 1107983372787531826) (lf 8389107765) (lf 8389107765)) (lf 16980517037) (lf 3457393)) (node (node (lf 14966579343) (lf 1107963581578231822) (lf 14966579343) (lf 14966579343)) (node (lf 12101532535098593321030) (lf 1099009158747635786) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 136905775554793) (lf 119858042454056)) (node (node (lf 12684992653) (lf 1107970178647998490) (lf 12684992653) (lf 12684992653)) (lf 185823237144659) (lf 3219847) (lf 78073983287310)) (node (node (lf 16443187381) (lf 9224480012531250675748) (lf 16443187381) (lf 16443187381)) (lf 6241820701) (lf 3408193) (lf 6125012663782550487052))) (node (node (node (lf 1736884) (lf 738668409717555214) (lf 1736884) (lf 1736884)) (node (lf 4228309039) (lf 134148203790404) (lf 4228309039) (lf 4228309039)) (lf 140203907735759) (lf 3473785)) (node (node (lf 10773132750418941878306) (lf 738675006787321882) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12175256455500821782538) (lf 69827243630651) (lf 119858981978166)) (node (node (lf 16040452263) (lf 8560036937906308562980) (lf 16040452263) (lf 16040452263)) (lf 52232641470535) (lf 3244303) (lf 801730896981164065)) (node (node (lf 12819292339) (lf 1125991174495567910) (lf 12819292339) (lf 12819292339)) (lf 6375989279) (lf 3342663) (lf 8781388846397831544844)))) (node (node (node (node (lf 1638544) (lf 9076599801972504543244) (lf 1638544) (lf 1638544)) (node (lf 12416622761) (lf 9003083055948826001446) (lf 12416622761) (lf 12416622761)) (lf 1810641) (lf 3424597)) (node (node (lf 120407194837147) (lf 8560090969007209201678) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 1126030756914511940) (lf 1564857) (lf 1564857)) (lf 1675407238955171892) (lf 927820693310300176)) (node (node (lf 10920940896786848227364) (lf 8560090975604278968346) (lf 10920940896786848227364) (lf 10920940896786848227364)) (lf 52232104534031) (lf 139105067245757) (lf 756683904919994384)) (node (node (lf 16174686377) (lf 1107975676206022692) (lf 16174686377) (lf 16174686377)) (lf 14564368585) (lf 3178789) (lf 4698177569))) (node (node (node (lf 95118293082253) (lf 1125976880844423180) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325107) (lf 1071954575231598642) (lf 12819325107) (lf 12819325107)) (lf 1621361843598065704) (lf 3228003)) (node (node (lf 14832345229) (lf 1098956382189174798) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 1126030756914511942) (lf 47834058006599) (lf 47834058006599)) (lf 140204444672183) (lf 109961632350236)) (node (node (lf 1523884) (lf 1098962979258941466) (lf 1523884) (lf 1523884)) (lf 7583965257) (lf 9445881518900173848766) (lf 1157515273583230988)) (node (node (lf 64324987412517) (lf 1071946878650302500) (lf 64324987412517) (lf 64324987412517)) (lf 138003542139035) (lf 3162419) (lf 6051171644292049518604))) (node (node (node (lf 113261375783055) (lf 693632412638461966) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685107381) (lf 9076843017243103920178) (lf 12685107381) (lf 12685107381)) (lf 16107798700) (lf 3178869)) (node (node (lf 270365) (lf 9076842997451894620174) (lf 270365) (lf 270365)) (node (lf 127557846040777) (lf 1126034055449444426) (lf 127557846040777) (lf 127557846040777)) (lf 136905775456441) (lf 136350985551916)) (node (node (lf 12684992677) (lf 9224416956638909235226) (lf 12684992677) (lf 12684992677)) (lf 48933972369477) (lf 3285391) (lf 88521021358106)) (node (node (lf 16443154597) (lf 801731998640390182) (lf 16443154597) (lf 16443154597)) (lf 14832853149) (lf 3547567) (lf 693631313395269644))) (node (node (node (lf 1753246) (lf 9076536752677232869390) (lf 1753246) (lf 1753246)) (node (lf 12819325087) (lf 127550328750148) (lf 12819325087) (lf 12819325087)) (lf 139654017433774) (lf 3219847)) (node (node (lf 11544101029) (lf 9076536759274302636058) (lf 11544101029) (lf 11544101029)) (lf 1679437) (lf 13946306040904549089338) (lf 119860189937736)) (node (node (lf 131403384938639) (lf 9224119724561060380708) (lf 131403384938639) (lf 131403384938639)) (lf 16577667287) (lf 3490065) (lf 90168611078180)) (node (node (lf 135802505322663) (lf 1098969576328708134) (lf 135802505322663) (lf 135802505322663)) (lf 17114587355) (lf 3244363) (lf 6567788564747913576460)))) (node (node (node (node (lf 1812045835) (lf 76971317428236) (lf 1812045835) (lf 1812045835)) (node (lf 1531963) (lf 9224471006431507546150) (lf 1531963) (lf 1531963)) (lf 1777825) (lf 3539287)) (node (node (lf 981886983952629915) (lf 9224173755661961019406) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 5503533126) (lf 1548449) (lf 1548449)) (lf 138555110105300) (lf 10469212184)) (node (node (lf 12416524455) (lf 84667093516314) (lf 12416524455) (lf 12416524455)) (lf 100949364644900102929465358) (lf 2089087) (lf 1116971880478343184)) (node (node (lf 1378131176279400482) (lf 1044925280483328036) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 51133398278171) (lf 3326245) (lf 4966629409))) (node (node (node (lf 112161730035853) (lf 1098955282677579788) (lf 112161730035853) (lf 112161730035853)) (node (lf 16845856947) (lf 97862038405170) (lf 16845856947) (lf 16845856947)) (lf 136355549880488) (lf 3178857)) (node (node (lf 52228882915343) (lf 1044913185855455246) (lf 52228882915343) (lf 52228882915343)) (node (lf 179226167328839) (lf 130849266352202) (lf 179226167328839) (lf 179226167328839)) (lf 139654621749430) (lf 119857237147676)) (node (node (lf 1351112876781576228) (lf 1044919782925221914) (lf 1351112876781576228) (lf 1351112876781576228)) (lf 14027448465) (lf 1056881) (lf 747686058359308302)) (node (node (lf 12416622771) (lf 8781695104366632828964) (lf 12416622771) (lf 12416622771)) (lf 1126021967399051418) (lf 3309875) (lf 639588117598289932))) (node (node (node (lf 10035389090458612408332) (lf 9002704740385986658318) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12685058221) (lf 9224443991430813040690) (lf 12685058221) (lf 12685058221)) (lf 62129856929871) (lf 3211639)) (node (node (lf 1319069) (lf 9076897040647423164430) (lf 1319069) (lf 1319069)) (node (lf 58829979623499) (lf 1108013059601662034) (lf 58829979623499) (lf 58829979623499)) (lf 9445854497302812360888) (lf 113261375242286)) (node (node (lf 61026049777679) (lf 9076897047244492931098) (lf 61026049777679) (lf 61026049777679)) (lf 64327135158341) (lf 3350935) (lf 84671052988442)) (node (node (lf 34638307680295) (lf 9076599816266155704358) (lf 34638307680295) (lf 34638307680295)) (lf 16980353229) (lf 3260741) (lf 9076491715581447454732))) (node (node (node (lf 1261056277933719577) (lf 747675608167006222) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 17114325175) (lf 137447141359684) (lf 17114325175) (lf 17114325175)) (lf 16175194345) (lf 3391869)) (node (node (lf 30239724216359) (lf 747682205236772890) (lf 30239724216359) (lf 30239724216359)) (lf 44535388872717) (lf 139654890217690) (lf 963883575726948387)) (node (node (lf 7583703087) (lf 801730899128762404) (lf 7583703087) (lf 7583703087)) (lf 5973401685) (lf 3277083) (lf 90165456699425)) (node (node (lf 1515577) (lf 1044926379994988582) (lf 1515577) (lf 1515577)) (lf 14967038111) (lf 3391821) (lf 747674509460684812))))) (node (node (node (node (node (lf 286731) (lf 9224119711366920847372) (lf 286731) (lf 286731)) (node (lf 8120639541) (lf 1044926379995054118) (lf 8120639541) (lf 8120639541)) (lf 729121) (lf 3162451)) (node (node (lf 50031738740763) (lf 9002758783581515202574) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 137447141425220) (lf 499769) (lf 499769)) (lf 9445818464106941382832) (lf 3359103)) (node (node (lf 100067236446375) (lf 9002758790178584969242) (lf 100067236446375) (lf 100067236446375)) (lf 120960239378572) (lf 2072701) (lf 1144027563506122787)) (node (node (lf 11879702701) (lf 9224173767756588924964) (lf 11879702701) (lf 11879702701)) (lf 5973385241) (lf 3473693) (lf 91264968343585))) (node (node (node (lf 1155085) (lf 1125976880844406796) (lf 1155085) (lf 1155085)) (node (lf 11584834534455804051482) (lf 1071954575231582258) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 23757406242) (lf 3440993)) (node (node (lf 85837127663781805736280076) (lf 1071934784022282254) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 46734412161093) (lf 137447141359686) (lf 46734412161093) (lf 46734412161093)) (lf 66528440148023) (lf 12080021528)) (node (node (lf 15637749925) (lf 1098962979258925082) (lf 15637749925) (lf 15637749925)) (lf 130855844044942) (lf 140204578889967) (lf 8043708259921224646714)) (node (node (lf 102266796671155) (lf 90165457010724) (lf 102266796671155) (lf 102266796671155)) (lf 67626341195851) (lf 3309863) (lf 130850541649990))) (node (node (node (lf 9961593097067841052682) (lf 9224416948942327840780) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 4094124085) (lf 1125997771565383730) (lf 4094124085) (lf 4094124085)) (lf 7449960523) (lf 3285391)) (node (node (lf 14966579355) (lf 1044913185855520782) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 1099005860212703306) (lf 57729796874311) (lf 57729796874311)) (lf 113643749955258445950812216) (lf 119857371365406)) (node (node (lf 12684992677) (lf 1044919782925287450) (lf 12684992677) (lf 12684992677)) (lf 16174948497) (lf 3162371) (lf 78070291898382)) (node (node (lf 134702322573477) (lf 9224443983734231646244) (lf 134702322573477) (lf 134702322573477)) (lf 6241869901) (lf 3440955) (lf 9076437672385918910476))) (node (node (node (lf 7674638256168252850316) (lf 738668408778031118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091037) (lf 5503500356) (lf 16980091037) (lf 16980091037)) (lf 13503521126143666798638) (lf 3375481)) (node (node (lf 1351717) (lf 738675005847797786) (lf 1351717) (lf 1351717)) (node (lf 58829174300683) (lf 9076897093423981297774) (lf 58829174300683) (lf 58829174300683)) (lf 69827377979451) (lf 136351522422836)) (node (node (lf 131403519221927) (lf 747687702794911780) (lf 131403519221927) (lf 131403519221927)) (lf 134155184308437) (lf 3178765) (lf 1107970178647597082)) (node (node (lf 12416639143) (lf 1071947978161815590) (lf 12416639143) (lf 12416639143)) (lf 6376087631) (lf 3227975) (lf 738667309669056524)))) (node (node (node (node (lf 4630814725) (lf 801717704989229068) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 1125991174495682598) (lf 12416639157) (lf 12416639157)) (lf 1827025) (lf 3293523)) (node (node (lf 10404369013426366930954) (lf 801718803695550478) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 401441) (lf 1126027458379579460) (lf 401441) (lf 401441)) (lf 68727329169461) (lf 13690830883)) (node (node (lf 1384489) (lf 801725400765317146) (lf 1384489) (lf 1384489)) (lf 52232104534087) (lf 14020102025498824769596) (lf 136354072559706)) (node (node (lf 11879686313) (lf 1044925280483311652) (lf 11879686313) (lf 11879686313)) (lf 14564384981) (lf 3408159) (lf 97861501337633))) (node (node (node (lf 42333143965709) (lf 1071933684510670860) (lf 42333143965709) (lf 42333143965709)) (node (lf 138001394393267) (lf 97861501501490) (lf 138001394393267) (lf 138001394393267)) (lf 66527500509225) (lf 3539297)) (node (node (lf 14832345243) (lf 78070292201486) (lf 14832345243) (lf 14832345243)) (node (lf 1459208065542299652) (lf 1099005860212703302) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 1684412239320891446) (lf 86871887822876)) (node (node (lf 12550791341) (lf 84667898839066) (lf 12550791341) (lf 12550791341)) (lf 5436465169) (lf 140204310388927) (lf 725157614727577612)) (node (node (lf 1482805) (lf 1107975676206071844) (lf 1482805) (lf 1482805)) (lf 67626072694811) (lf 3457325) (lf 137447611514954))) (node (node (node (lf 113811198828687) (lf 6125012664882062114830) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 1125997771565449266) (lf 4094009373) (lf 4094009373)) (lf 16980222125) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 1125977980356149262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101532535098593321028) (lf 1108016358136594506) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 136905775554777) (lf 136350717116456)) (node (node (lf 1548461) (lf 1125984577425915930) (lf 1548461) (lf 1548461)) (lf 185823505580115) (lf 3227907) (lf 1107963582316724238)) (node (node (lf 12685058213) (lf 801731997700866086) (lf 12685058213) (lf 12685058213)) (lf 8389369885) (lf 3440961) (lf 6567734521552385032204))) (node (node (node (lf 14228553884) (lf 8560027918612425900046) (lf 14228553884) (lf 14228553884)) (node (lf 8523341855) (lf 135247849635908) (lf 8523341855) (lf 8523341855)) (lf 139654084813006) (lf 3506553)) (node (node (lf 10773096719422698307588) (lf 8560027925209495666714) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12175328513094859710474) (lf 69827243499579) (lf 927843783054671907)) (node (node (lf 12819226767) (lf 8781397866791225835556) (lf 12819226767) (lf 12819226767)) (lf 65426781003847) (lf 3293455) (lf 801730904430362660)) (node (node (lf 12282388647) (lf 91264431734822) (lf 12282388647) (lf 12282388647)) (lf 8523603999) (lf 3424585) (lf 9002749775282748817420)))) (node (node (node (node (lf 13423149200) (lf 9224173754562449391628) (lf 13423149200) (lf 13423149200)) (node (lf 16711622837) (lf 9076870032243798425638) (lf 16711622837) (lf 16711622837)) (lf 2105565) (lf 3359063)) (node (node (lf 120409073901723) (lf 8781451897892126474254) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564849) (lf 1108019656671526980) (lf 1564849) (lf 1564849)) (lf 139104933028053) (lf 113259361976336)) (node (node (lf 11342766245) (lf 8781451904489196240922) (lf 11342766245) (lf 11342766245)) (lf 61028197556239) (lf 16980599005) (lf 774698303697911824)) (node (node (lf 16174686353) (lf 1125990074983940132) (lf 16174686353) (lf 16174686353)) (lf 16711885013) (lf 3195173) (lf 4966613025))) (node (node (node (lf 94568470151309) (lf 76971317477388) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819325083) (lf 1098976173398474802) (lf 12819325083) (lf 12819325083)) (lf 136905372803273) (lf 3260771)) (node (node (lf 8117414157133615939724) (lf 1107963581578133518) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468220762757857351) (lf 1126034055449444422) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 136905775308983) (lf 113260167282716)) (node (node (lf 1523886) (lf 1107970178647900186) (lf 1523886) (lf 1523886)) (lf 7583965201) (lf 1056895) (lf 801729253753634828)) (node (node (lf 11363716799950966136882) (lf 1098968476817178660) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 138003676356763) (lf 3195187) (lf 6124958620587021942796))) (node (node (node (lf 113261375897743) (lf 693632413443768334) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107373) (lf 9224416969833048768562) (lf 12685107373) (lf 12685107373)) (lf 16913105068) (lf 3277173)) (node (node (lf 270361) (lf 9224416950041839468558) (lf 270361) (lf 270361)) (node (lf 50033081294923) (lf 1126035154961088586) (lf 50033081294923) (lf 50033081294923)) (lf 136905775325369) (lf 138550008840236)) (node (node (lf 12684992653) (lf 9003083049351756234778) (lf 12684992653) (lf 12684992653)) (lf 64327403610195) (lf 3293443) (lf 88521021374490)) (node (node (lf 9002857885867424759972) (lf 8560090982201348735014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 3178821) (lf 693631313932140556))) (node (node (node (lf 1753270) (lf 9224110705267177717774) (lf 1753270) (lf 1753270)) (node (lf 17114325179) (lf 130849266286660) (lf 17114325179) (lf 17114325179)) (lf 1974385) (lf 3244411)) (node (node (lf 12080971941) (lf 9224110711864247484442) (lf 12080971941) (lf 12080971941)) (lf 44535388921925) (lf 140204713140443) (lf 138551887888456)) (node (node (lf 131404458745999) (lf 801730898189238308) (lf 131404458745999) (lf 131404458745999)) (lf 16577716439) (lf 3408153) (lf 90164651393057)) (node (node (lf 16577454263) (lf 1107976775717666854) (lf 16577454263) (lf 16577454263)) (lf 14967070879) (lf 3260747) (lf 747674508521160716)))) (node (node (node (node (lf 5033271307) (lf 1044912086343778316) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487963) (lf 97861233049650) (lf 33539064487963) (lf 33539064487963)) (lf 2105553) (lf 3391835)) (node (node (lf 119859250954395) (lf 78070023749646) (lf 119859250954395) (lf 119859250954395)) (node (lf 1515697) (lf 127550328750150) (lf 1515697) (lf 1515697)) (lf 138555110105268) (lf 10603446296)) (node (node (lf 128105521160359) (lf 84667361951770) (lf 128105521160359) (lf 128105521160359)) (lf 131405666967695) (lf 69827243729007) (lf 1134986279256260624)) (node (node (lf 1378133375302656034) (lf 1071946878650204196) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 67626206978123) (lf 3162407) (lf 8657649734))) (node (node (node (lf 1171471) (lf 1107962482066538508) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 1044932977064755250) (lf 138001260109979) (lf 138001260109979)) (lf 131957033337000) (lf 3211625)) (node (node (lf 10551960982613844549658) (lf 1071934784022331406) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1646665) (lf 134148203888714) (lf 1646665) (lf 1646665)) (lf 136356019486902) (lf 138548935098396)) (node (node (lf 1351112876781576204) (lf 1071941381092098074) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 14027432137) (lf 2105599) (lf 801729253887852558)) (node (node (lf 134702591025331) (lf 9076843009546522525732) (lf 134702591025331) (lf 134702591025331)) (lf 137453719216282) (lf 3326259) (lf 639588117866725388))) (node (node (node (lf 9731956877) (lf 9076491716680959082510) (lf 9731956877) (lf 9731956877)) (node (lf 12685058205) (lf 9076897060438632464434) (lf 12685058205) (lf 12685058205)) (lf 69826572574767) (lf 3252619)) (node (node (lf 1319057) (lf 9224470993237368012814) (lf 1319057) (lf 1319057)) (node (lf 50032947060747) (lf 1099009158747635794) (lf 50032947060747) (lf 50032947060747)) (lf 9445854497302812229816) (lf 136351119769646)) (node (node (lf 11142328850567662002190) (lf 9224470999834437779482) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 64327672045637) (lf 3449251) (lf 88521021472794)) (node (node (lf 65424633258023) (lf 9224173768856100552742) (lf 65424633258023) (lf 65424633258023)) (lf 14832738461) (lf 3293509) (lf 9224065668171392303116))) (node (node (node (lf 1269787) (lf 747675608435441678) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 127550328815684) (lf 12819226783) (lf 12819226783)) (lf 16175194289) (lf 3416479)) (node (node (lf 1324083581899038754) (lf 747682205505208346) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 12249052440094493458444) (lf 139654890217658) (lf 981897974504865827)) (node (node (lf 3288702993) (lf 8560090981101837107236) (lf 3288702993) (lf 3288702993)) (lf 5973401673) (lf 3293467) (lf 801732003941990438)) (node (node (lf 3825655861) (lf 1071947978161864742) (lf 3825655861) (lf 3825655861)) (lf 17114587343) (lf 3440973) (lf 8560036924712169029644))))) (node (node (node (node (node (lf 141839281766404) (lf 801717704049704972) (lf 141839281766404) (lf 141839281766404)) (node (lf 3825541145) (lf 1071947978161930278) (lf 3825541145) (lf 3825541145)) (lf 106390194915959185433296928) (lf 3195219)) (node (node (lf 50031738707979) (lf 9076545759876487626766) (lf 50031738707979) (lf 50031738707979)) (node (lf 499745) (lf 1071984262045827140) (lf 499745) (lf 499745)) (lf 2007157) (lf 3383707)) (node (node (lf 11678318759) (lf 9076545766473557393434) (lf 11678318759) (lf 11678318759)) (lf 1695823) (lf 14020102025499227619420) (lf 119860995244116)) (node (node (lf 11879702697) (lf 90164651655204) (lf 11879702697) (lf 11879702697)) (lf 8120901705) (lf 3490077) (lf 91268122820646))) (node (node (node (lf 42334217674763) (lf 76970780573708) (lf 42334217674763) (lf 42334217674763)) (node (lf 11585104751533025091634) (lf 1098976173398458418) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1908841) (lf 3473761)) (node (node (lf 10478164998020239958028) (lf 1098956382189158414) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 42336097181701) (lf 130849266352198) (lf 42336097181701) (lf 42336097181701)) (lf 69826975031351) (lf 102258473984024)) (node (node (lf 15637815465) (lf 1107970178647883802) (lf 15637815465) (lf 15637815465)) (lf 130856783569038) (lf 140204578889919) (lf 8043708269816829296716)) (node (node (lf 12215287987) (lf 1044925280483360804) (lf 12215287987) (lf 12215287987)) (lf 52232909840411) (lf 3326247) (lf 127550328750113))) (node (node (node (lf 9961593105863934074890) (lf 9224443970540092112908) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 4094074925) (lf 1044932977064820786) (lf 4094074925) (lf 4094074925)) (lf 8255266891) (lf 3309935)) (node (node (lf 122606218076303) (lf 1071934784022396942) (lf 122606218076303) (lf 122606218076303)) (node (lf 57730333745223) (lf 1108013059601662026) (lf 57730333745223) (lf 57730333745223)) (lf 113643749955258445145505848) (lf 837761893560287267)) (node (node (lf 11611185293) (lf 1071941381092163610) (lf 11611185293) (lf 11611185293)) (lf 50033618231379) (lf 3187075) (lf 78073983221774)) (node (node (lf 16443154611) (lf 9076897052742051069988) (lf 16443154611) (lf 16443154611)) (lf 6241820749) (lf 3350935) (lf 9224011624975863758860))) (node (node (node (lf 1474716) (lf 738668408912248846) (lf 1474716) (lf 1474716)) (node (lf 4228341815) (lf 127550328717380) (lf 4228341815) (lf 4228341815)) (lf 13503584177088541343790) (lf 3424633)) (node (node (lf 29140078370853) (lf 738675005982015514) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979607051) (lf 9224471046013926146158) (lf 58829979607051) (lf 58829979607051)) (lf 68727732002907) (lf 112162400469046)) (node (node (lf 12819226791) (lf 747687703063347236) (lf 12819226791) (lf 12819226791)) (lf 1761367) (lf 3244301) (lf 1107970179386490906)) (node (node (lf 135802102669479) (lf 1098969576328691750) (lf 135802102669479) (lf 135802102669479)) (lf 6376054863) (lf 3260743) (lf 738667310205927436)))) (node (node (node (node (lf 13490266257) (lf 8560090967907697573900) (lf 13490266257) (lf 13490266257)) (node (lf 12416639145) (lf 8781695105466144456742) (lf 12416639145) (lf 12416639145)) (lf 1826977) (lf 3342675)) (node (node (lf 10404369013426501148682) (lf 801718803963985934) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 96718788214909369626001440) (lf 1099009158747635780) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1675407239156768852) (lf 14630469667)) (node (node (lf 26940786663461) (lf 801725401033752602) (lf 26940786663461) (lf 26940786663461)) (lf 61028197556295) (lf 16980599029) (lf 138553095848026)) (node (node (lf 11879686289) (lf 1071946878650187812) (lf 11879686289) (lf 11879686289)) (lf 14564384969) (lf 3490079) (lf 97867340005426))) (node (node (node (lf 81000834017446539126980612) (lf 1098955282677547020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685107355) (lf 97862038372402) (lf 12685107355) (lf 12685107355)) (lf 1621361844068098088) (lf 3162467)) (node (node (lf 121506572230797) (lf 78070829072398) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463588810756) (lf 1126027458379579462) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 1684415537855774774) (lf 94568469331996)) (node (node (lf 12483674284) (lf 1044919782925189146) (lf 12483674284) (lf 12483674284)) (lf 5436448841) (lf 9445881521099733975230) (lf 725164211797442572)) (node (node (lf 31339638579237) (lf 1125990074983989284) (lf 31339638579237) (lf 31339638579237)) (lf 67626072629275) (lf 3522861) (lf 1126027458849489000))) (node (node (node (lf 95668115996815) (lf 6567734522651896659982) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107757) (lf 8781695112063214223410) (lf 8389107757) (lf 8389107757)) (lf 16913400012) (lf 3506545)) (node (node (lf 1318945) (lf 8781695092272004923406) (lf 1318945) (lf 1318945)) (node (lf 15638077641) (lf 1126030756914511946) (lf 15638077641) (lf 15638077641)) (lf 136905775554745) (lf 117659287601196)) (node (node (lf 1417357) (lf 9003056027753991962650) (lf 1417357) (lf 1417357)) (lf 185823505596499) (lf 3252619) (lf 801725399423000602)) (node (node (lf 134702859460773) (lf 801731997835083814) (lf 134702859460773) (lf 134702859460773)) (lf 14832853205) (lf 3506497) (lf 693631312992616460))) (node (node (node (lf 14429905055) (lf 8781388847497343172622) (lf 14429905055) (lf 14429905055)) (node (lf 12819325111) (lf 137447141326916) (lf 12819325111) (lf 12819325111)) (lf 139654084812974) (lf 3539321)) (node (node (lf 10773132748219717271556) (lf 8781388854094412939290) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 12175328519691929477130) (lf 13946306041455445885018) (lf 119859250413626)) (node (node (lf 16040583343) (lf 9002758795676143108132) (lf 16040583343) (lf 16040583343)) (lf 12618104422856315822162) (lf 3326223) (lf 801730902282879012)) (node (node (lf 16577388723) (lf 91264968605734) (lf 16577388723) (lf 16577388723)) (lf 14967070935) (lf 3457353) (lf 9076536751577721241612)))) (node (node (node (node (lf 1638568) (lf 76970512121868) (lf 1638568) (lf 1638568)) (node (lf 16711622825) (lf 9224443984833743274022) (lf 16711622825) (lf 16711622825)) (lf 1810593) (lf 3424599)) (node (node (lf 102265185861787) (lf 9002812826777043746830) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564833) (lf 1126034055449444420) (lf 1564833) (lf 1564833)) (lf 139104933028021) (lf 117657408552976)) (node (node (lf 11879653543) (lf 9002812833374113513498) (lf 11879653543) (lf 11879653543)) (lf 52232104501263) (lf 16980549821) (lf 810727101253746704)) (node (node (lf 1466419) (lf 90164920107044) (lf 1466419) (lf 1466419)) (lf 16711885001) (lf 3260709) (lf 8657649732))) (node (node (node (lf 112160656195725) (lf 1044912086343827468) (lf 112160656195725) (lf 112160656195725)) (node (lf 16845889723) (lf 1107983372787433522) (lf 16845889723) (lf 16845889723)) (lf 136904835670185) (lf 3309923)) (node (node (lf 1302559) (lf 1125977980356050958) (lf 1302559) (lf 1302559)) (node (lf 179225630408775) (lf 1126035154961088582) (lf 179225630408775) (lf 179225630408775)) (lf 140204310192311) (lf 116558702215196)) (node (node (lf 1417261) (lf 1125984577425817626) (lf 1417261) (lf 1417261)) (lf 14027448521) (lf 1056893) (lf 725164211931660302)) (node (node (lf 11363716799950966136868) (lf 1107975676206137380) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 137453853442267) (lf 3227955) (lf 6567680478356856487948))) (node (node (node (lf 1187857) (lf 8559982882616152113166) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 9003083062545895768114) (lf 12685107357) (lf 12685107357)) (lf 1957999) (lf 3309941)) (node (node (lf 270353) (lf 9003083042754686468110) (lf 270353) (lf 270353)) (node (lf 58829174317131) (lf 1071984262045827154) (lf 58829174317131) (lf 58829174317131)) (lf 136905641238713) (lf 100067235512366)) (node (node (lf 1433647) (lf 9076870025646728658970) (lf 1433647) (lf 1433647)) (lf 51132995625029) (lf 3318163) (lf 84667361665050)) (node (node (lf 1499191) (lf 8781451911086266007590) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 3195205) (lf 8559982881516640485388))) (node (node (node (lf 14362787998) (lf 6567788565847425204238) (lf 14362787998) (lf 14362787998)) (node (lf 12819292335) (lf 134148203823172) (lf 12819292335) (lf 12819292335)) (lf 13577380161132323012656) (lf 3277179)) (node (node (lf 12081004709) (lf 6567788572444494970906) (lf 12081004709) (lf 12081004709)) (lf 51132458688581) (lf 140204713140411) (lf 113263388508236)) (node (node (lf 8781505959783715618958) (lf 801730898323456036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 135254830153943) (lf 3490073) (lf 90168611094564)) (node (node (lf 16577388711) (lf 1125991174495584294) (lf 16577388711) (lf 16577388711)) (lf 14967038159) (lf 3293515) (lf 747674508655378444)))) (node (node (node (node (lf 1812062219) (lf 1071933684510654476) (lf 1812062219) (lf 1812062219)) (node (lf 67624059232307) (lf 97861501485106) (lf 67624059232307) (lf 67624059232307)) (lf 1712289) (lf 3318163)) (node (node (lf 119859250970779) (lf 78070292185102) (lf 119859250970779) (lf 119859250970779)) (node (lf 1515681) (lf 130849266286662) (lf 1515681) (lf 1515681)) (lf 136355885252788) (lf 11274616856)) (node (node (lf 15637749927) (lf 84667898822682) (lf 15637749927) (lf 15637749927)) (lf 131406606491791) (lf 115457138711704186634616894) (lf 8043708236831480463376)) (node (node (lf 1378133375436873762) (lf 1098968476817080356) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 51133398212635) (lf 3211559) (lf 5503500321))) (node (node (node (lf 17043571204107) (lf 1125976880844455948) (lf 17043571204107) (lf 17043571204107)) (node (lf 16845856923) (lf 1071954575231631410) (lf 16845856923) (lf 16845856923)) (lf 136355079848104) (lf 3309929)) (node (node (lf 10551960982613844549646) (lf 1098956382189207566) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 44535120453701) (lf 135247849734218) (lf 44535120453701) (lf 44535120453701)) (lf 139654554370230) (lf 102265185058846)) (node (node (lf 11879686309) (lf 1098962979258974234) (lf 11879686309) (lf 11879686309)) (lf 16174948557) (lf 2105597) (lf 78069889245198)) (node (node (lf 12685058227) (lf 9224416962136467374116) (lf 12685058227) (lf 12685058227)) (lf 137453853434010) (lf 3424565) (lf 639588118403596300))) (node (node (node (lf 14026940559) (lf 9224065669270903930894) (lf 14026940559) (lf 14026940559)) (node (lf 16980091061) (lf 9224471013028577312818) (lf 16980091061) (lf 16980091061)) (lf 69826438324303) (lf 3277175)) (node (node (lf 303139) (lf 9224480000436622770190) (lf 303139) (lf 303139)) (node (lf 58829040082955) (lf 1108016358136594514) (lf 58829040082955) (lf 58829040082955)) (lf 9445854497302006923448) (lf 139649654702126)) (node (node (lf 11879702695) (lf 9224480007033692536858) (lf 11879702695) (lf 11879702695)) (lf 12544308438262711230546) (lf 3482023) (lf 141297579606042)) (node (node (lf 11437260579666835947558) (lf 91264163282982) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16980353181) (lf 3342661) (lf 6125057699778824273932))) (node (node (node (lf 32437673631771) (lf 747675608972312590) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 130849266352196) (lf 17114325167) (lf 17114325167)) (lf 132507192074449) (lf 3441021)) (node (node (lf 1324087979945549858) (lf 747682206042079258) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 12249052440094493409292) (lf 1144052860663316666) (lf 119860592590926)) (node (node (lf 7583703085) (lf 8781451909986754379812) (lf 7583703085) (lf 7583703085)) (lf 8120901719) (lf 3326235) (lf 91264431472673)) (node (node (lf 8120639543) (lf 1098969576328740902) (lf 8120639543) (lf 8120639543)) (lf 14966972575) (lf 3457357) (lf 8781397853597086302220))))))
set_option maxRecDepth 524288 in
private def p23756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14dc28445078a6e141a285c5370a1511de29d84768b5f174c2d745898ba616222c7c62b0b1d001e2e380068b7b171c2de457f8b8e15fa2bec61f0af9180e32686028bff19342ff45ad8c9a16b230bc6690c2d184e33486128bdb19a42f645c18cd2170230ec67d0c3917ee33e85fa8b8719f42e146378c8a19522bdc6450af5159e32e85668c5b19cc31e46278ce2194a312c6710c75109631b8424880f18b420346238c4e101a310c625080d173e31184068ab31884203428f8b9e0a3a003c559000d15262a48006817b034405e405981ae016229fc0e316110676071819c81ff038407f40fd81c203f205fc0d1017d060619981808a7b14f45c144998a7e1262032c0dd00c9150e06e8b6c8a830cf45b340b581b602d2242c543090913862a084e08a6714f429944df8a82137a26ec54109b9136e2a084da819b036406645318a7a14c2297c53d0a5d146629f85188b5319a42d445d1851e101c5b285d0978f02a404e45c98b920a3a5e2c28f0ba617425e1c0c100a12ede02e80389637038458d4aef80ba013a321c36d176d0c9e2128aef0c850c96193840d06492e2e2218b8a9783055c09a468786ce2e3a2d8c6870b612efe57885948d0703843414b7183ee192e08f8108866b0cd420386270c9a192c5b84bbd84362eee09b8132977308e409a4bb787522cb25d8c1f7176119e618c8b2e8bef13cc33c85f6976b05a45c44bb383da06aa5d8c1690215153e11f8134883b110c28e854e882b10742a1853f082a113c228814f06092ea60718ba8975f2bc42da4bad84722eae0f781aa975306cc075456f8b8e15ba2b6c61f0ad92e9e1b38076974b130c2564ba38b6a2c4a5d0c2bb095a179c32fc6450cbd2c9e06f8b268cef191433b4b9f829e04ca5cec2390355067e071819e973716d42f1c6730bc60ada5bcc0df16f12e6615d8465172a17925cbcb3915d52cce5998aea97272e4c2f24b958cba190a33acaed0bad153e279854f0ce92c1e0718b06820303840804555800e15542d24b938cba190c2344b91884a001c2aa86368a97055c2a54b4b89e62d2c1a74b8f818201da5c6c2bb000e178c33985488b3f167c07f4b8b8a3a11a25c4c0c100a92e1e2f884690c8319cc32046398c7210925a1c367057511e6060809e885703845a141818a760604215847880cb063c0324b85888a11941768aff0c8d2e0e1f9853296ff0fe41bb4b7b83d606ac139807096db0d0c032449989320f5c28c4571854a0cbc17f424d880e15c405f40a781a6093401580a68d07169c07f459182d204d22c5c3cb00f515ce315857289930f345b6858a80f30354105838b00f22dec26445878d0618ac2c345638ac6164233fc67f0abb15745bf4b81834209025bfc61306bd2df606980a68b9b051c079407b81aa01ea2bbc5cd051d158606a866d0ac215dc03c4b7b8cda18ac2bb458b84a2029a286c4890a1915c62ba86208abf157c2b845758d0e162a03dc07b0aea029a32dc6730cb515462a8800696f30ac45b780ee96ef05a40834af395e610920dbc0d3036d18be0e980f68b0318bc21245758b0219f42ba4b758abe192a2f7c64d0bdd2dce57b85e096e3060c19a84788a1b092c286467b8cfa19ea5b7c5990bbb187c2ee45d5884a1754338862e81470f3412880a316db161c2b086830a1908f611e81aa96d700841764b37869e182e003860b0c8a1542080c59f0201169e2d38b370571173633385cc96c72d8c0534b61880e2d841b0451f880e147c342862096d3036c12b826f05452d9e1ea83048b97172c1474b658ac618b2333c55d0ccd2d8e20385810cfa188a5b0c6230c2319f430846298ac218a42034b5f88160c8a342c6870d092d764dc83ab135d1cce04786090af319742bc47318e661cc4151458384de04d20dbc0a7036e160c2dfc6690b7d2d6e1fa83b896b3070c0334b57862229922b4c5690ce617c25aac5f30c1119e630f867896a705240994b51809215ac2f24b4f8b4215ae32e856a969b149425f4523847604d21f4c53507d2148a2a9c001011e15ec2a985f505e12d2e3048b498cba19d25a3c14f00692d160a380348c2b1a1c30a4b438b3e03f2318c63108492d061d68b2e96672ccc15b45e98c3e17a259fcb0505e115362a680068ab7169c1a7855b0c1d2cf62c9859c8aaf001c2aac5570aa92cee2ad85a69673169c15d8b378ab617aa59ac6730ad1152e070854b02012c5e07081dd162e2c4a599c5e90c3e1692598c0b700ed2cbe1b68b2d85760d3c595c5e30ce6181a2f9c65d0be52ca615885478baa151c2a2c545000d2c9e00680f096270384589459b8ab6166a592caf70c092bd60038af501e12c760708b1c964307741b68b208c1b187c3064635884a0d3431a8b238c8a182a2cfc4250b3e19cc3184b21869e067c58fc60d0c3e16ea58ec15b02012c6e08880fe963303840ee8b07884a2c1c0cf454b8b3e152c2da819e962f040458acaed0b692c4e0ee819e962318d42124b0f8b66164e3388592961b0bcc2274b0b96122c1c2124b09836606722b2c6710ac92c1e31a85b98c8a16e2582c0070be619742a64b0380ba014a580cafb05e12bfe30f85f695fb0bbc57dc54f0be52be657885f095ef19c42ea4af58b2619c42a24af38c622bc633985e28a9f153c319c63308492bbe32e863295db19cc2cf4aeb81c204020cdc0e30335) (q (ReplayFast.packedGroup 6 0x3844b081f7130607940f8836712ee218c0eb876f0ed61a24002842302ae057c0b58103054625fc121831905762e645d085e50ad62e540248047171602e40c1898504620c9437686c9044e08242e546fd862a0bc237dc2f10dd32d541a7462b847e027a2e2c14d0b8308c409945698bb217cc5b543e1820e04c4137820f194d06066548134820b038c06f862b12ee04140c080e301be03844b081f700de260c0efc6fb06da25ea082c0df01c61a240708961020a325c4bf8863062a25e20c0c0df01c61a240708961020a325c4bf8863016e077c1cc818102ae0f844bc44ff829a0a8a1f0c0050846099e18a822985e215a40244181830204d20efc3e10302037c071868901c225840828c9712fe218c4bc83150c561bb437e86e9026a099c06f80e30d1203844b08105192e25fc4318979062a060405b80050846055c0af81671826012403e856d0c8e11a428d84ed130a08a427f85c50266098c2e082a303f6077a315c0df01c61a240708961020a325c192418181be038c4bc80e301be09cc082818107c2033411f8985012a1a240708961192e25fc431831512f60ea419286fc87c3037c071868901c225840828c9712fe218c1ff83fb080225e418a87050df61ba425384bf1305060606f80e30d1203844b08105192e25fc43180b70ede1dac0028423194a055c0818caf07c20ffc1fd83f512f225dc18a80490d921bf437d856b166a15b42f285f10c8e0adc5b5846506fa0cc41e2862b030132be0af8273182608bc656c1e505453296098825504e6037c071868901c232944b04c9782d6325c13981310216041c0f28ca69957052c099410581c6037c07089610b22037c07180e112c2041408d827301be038c34480e112c204140b48ca98262329e0c682550545041607180df01c225840b48689020a160c2c8813104aa32960f28b5982860a8a2c1c58302092d1609f81308e63037408a80108d1b037406c8ca28d130a7c06e80db05360a8414b80df0d121a345a387308d1b037406d80e30d1a2d1439a468d81b62d62345cca105611a2601280dd01b6107c20b86890d160c14016868c994705a40274ca1964a0d3264fc0db00d13276228845304be0f6e1ed851899370b0c21882b70bd218fa64cc451067e121264bc16b0269325629284b89927111c1d782f098ab003462a4c9182fe11da647c3f904f612dc2974c8d871e01d2645c0b100cd32260b58c2e990f04c41388132990b11ec2384c8388f6114a3afc11d03ce042220ac4150ebd2dd620a8b7497bf10545ef4b69882a2da2210c41508410a8e20a82a2990312140c58c7f828604c263ec4150262041c0858143041e0a8a63dc4a7069d31e610d813498ef00642ab4c758c1a195a639c00d055e2dbc0774c71821a03d2637c1370261147e1f6826d0a3d31b61ad864498d331a415845218d0a1482635c05d0025161611f81328abf157c2c24c6981be17522cfc0e10b3d319e2ee82ae98cb164c0774c6387560d32630c02305e12bee57d82e898bf00341564327864e2e2a62ec00d057a0aba62dc35b055d31665888c578b72066a62ac2af16de3092629c157026131460d68c4f815201b2626c239013d2d2e28e8b4a9897164c59345e38622178c5b54c49822a005a623c1dd172d311600682b09887044407e4c41822a03ca611cc23033930fe11f8b9e987b037c0068c2c98772cac15d4c398bd20ada61bc10d026e309261ac67709e530ce0ad80fc9863007c2ab4c2f829e04c2616c5d5055d30ae33d85ce9853038c2124c2787520d3a612c00d01d9116622c842498472c7c1a64c218b2a2bb407f42ed85da178e2f185f0983f04540834c1d8016306e16182ad18332dcc15b44df8422137a60bc0b504ba01aa60ac3d904ae02d2609c27d0199304615e843c981f13042564c0d8c1a0d3a605c30f05d930261b682ba975f2ebc0cd4c0783ae0422602c1dd01fd300e18382ba8ebf096c0c282a28ebb1d7c3ae82a29803130c2194bff86b6124a5fec1dd03352fee1ad849097f311d42184bf7821a075c07f4bf586da0ae25f9c5f305dd07260e480f497e30d441cc834c97df140427e827b0a792fb610884dc97d7055c5754be9825213725f3c2cd0bde188a2a3c54705592f9618885e905752f8e08e81e502112f8657d82ec82cb0bc45aa834c8233059408c810697bf026406d80af08412c261d58b0897bb0d441a64af395e62f6e18782ba97b30c1c5c44bd795f20bc2301c6030c452f5657982b88b97170c2e54bd38366066a5e8c4ad085a03fa5e7c2c3057119363268424979b0ae4595cb2b06952f2e0e9806a979316ec0cd4b838182013a5bac5030a0214a428982a2839b073407b4b6d8c4e16ca5b3c1ad03392d9615e82b896c7146c2394b21821a03b2584c2f116aa18f233ec34b163e066a288c5110a0119ce0d98671833619a658780f08cbb0024076465586b60d2a329c0a900751936306834a8c8b0d2c59282b0891b12340ce44a98a3612a231ec3ab069d18ee18882ba8c572dd4311461f895e0d3c2e9c51b0732140a2e3c0d316c5132606984c8836f09240db458b81c22c821c2c3850b15028e06980a280f314e403c4571878e15c2286c5390a19131e29c84c6814b034c05245218a6a1482262c539098903b606f80ec81e3037c07840ef81be03ba075c0df01d5016e06b805a8a13) (ReplayFast.packedGroup 6 0x31a609b8c528b430b0c2d0458d969a0eec2c68c9485bb0b741a64c59847206a2616c157185d2e5608881b301dd19d633a82ae96eb33c431c4b4585b60b7c3054b3f82ae310a59bc1b316092cae1618c2c96170ea42238634960b04441618c728ed32cec5838763999a2baa3b0c1d709791d761b381d7098212f23acc133190e09022e0c2f3188913ce0cf84f303ae146c25f43bb82961702014c3bb00511d5663a84908ea7183c0a9473784762e7a397c14102c604c2305c60b06991cb62228b3e81c7038c62c43358a760cd2395c0e3166d08a622282288e530084658472781be2c2a28fc0d10a3d1c961958cf68e47038c67a4705822a1c12390c00d18d1040e01181028e3f00a45ba44c984a213222c1c1670b051b160af8b44814714dc0514081892e020203fc38b00fd1afe1e68cc08307060c0b946b18046324a235c3fd08d51ab61408ce48b430d6c272cbf506da2caa20fc14901ed102623d843a87db0b0c62f43bf8456338a1dec3c705f90a861df840907790a7e5ca85a0810b07dc085408383de069a040c25f042a146420884e080ff082c263402980fe00a406c80850102020c35f4085810a01fe06d807f0d75026e1f680be80ff036401486ef00fe1b12042c08501b61ac2042c02901b2036c04180850d5900b658a80fe8053036406d809b00522e7c3974029883e105c012830501b2036c04d8759005233bc3b1841b082e1d4c1b282f90df20a7c14d82a1052e0d6c3ae402981b2036c04d876919fa036406d809b0ed200b43ac8447026a05c439b8b9f0e5a1cbc344840f01ba107c3aa832306221c7c39082f100522c12016c0d901b6026c3ac80d901b6026c3b0840f052e14c4683802d060e1da4221813502ae2e7c3978689003a0bc42f88aff0c8211a422c8464805b036406d809b173e1cbc3b48759005a0c3c3aa402d81ba036c38f872b0e4a1c84272802b005a1ca4391844d0e4d341e06c80db013633f43b44d0588f611ba67ec29f05360a8414b8cfc8a3b1474257455f838e06a202dc55f00b5340e26584389a03132c21d46e98dd20bba67fc36d188d33f63ae83a90eb1185e310861706dd17de222802304460ebc649851d0bed33ee67885eb056d14461e8851097ab0b0c5ea4cf98012003417f4cf786fa0f9c2034cf5803e001a679c171026933c607080069613008c5844229862a056c1144cef8a1e14022cac62d0b292cfe18a8b3e99db17e41784ceb8472070c0d445b78b6e18240ce834d035a33a61a8806c99cf08e40994ce5880214ba671c16d02c20a8a670c1a9041a06aa66fc0f119bb2ef40ce4cdb80460c3c5ed8af91925336615682d7056d335e02e801099ab16f46674437886e0b4a669c36716591cb63968019003e1cba396c72d00361cda668c52508d9333e575819f199b055c63c4b4b88862d2a665c0010289332615e810d087d331e15e8012967b2cf40764cc5800219a6334819c9987132c24e4b4781b603745a34afb888e2bea660c2510a1132fe265843e997b04dc0784cbb842608340844cb9838603d265bc3cf07de0ee265ac3ad069d32ce008801706860192658c311171932be00b8011071e0d0c2104cad86320b0c15b4c0b888a302a654c187031610ea235c46b06720c82652c49b093e097c10982a2992f104420982d298930e3c1bb4c13866e0c8a206c40d08160b4a5ccc2f505ee18820a9c3ad069905460a9815105452d561a589dd964a0aba24cc25f093118fe2ee863e8edf0614151476b83e2042a382c0110a863122363c6c70e031c0418a831914591c0651f831114651bee140840101991bb61a8806a8db301ac60a80668d8f2254446830f111d089e0a382268d830494353c14901e5163610882a2844f04c40998c87044d108e16182ac828b0d6c3454005800a05240a280050d12108c2c680f28d2709fc13a81348b9b0ff413d852e8b970be415645c38752277222ec3fb1825089e0a385cd044e117407b4165875205922c7c3a906991176129845c8b1b04cc098827108bb061c1514423800a0f8607b821301e5089e0a385cd042603da0e6c3fb0199051600281450399089608a822482e705cc085422581e6096c07a4209828a04ca082c3fd0a610016002810500e1081e1d486fa800b037c071868901c225840028169040e041c0c0826f0b21081e07180df01c207944b041df85860aba0c1c16907c21642002c0e301be03844b0868903e20794002816b044d040e1b68b08800b037c071897710c625fc18c80e112c207dc4c18005064a077a05ec13504aa04c205cc14d026502ae11780418156025a002c0df01c625dc43180e112c20014211836704120aec2f2856b172a01040ab815f02ce05ac0818049008e25fc5cc846903060fb413680b901be038c471876f0ed603844b08689017a07942c6858f0546170c121822f044a0a3c36382070d4d010606f80e312ee0d9c10482bb0bce197c2e580e112c21a24020846f026a04c41378255032232b2020c0df01c625dc1b382090576179c32f85cb064a038c06f8863020a03844b086c10db21c14020869308e625fc22e8701068a065424286c9823e041a2e5c36703ae037c071851b096e12bc4c1420981be038c4bb8863062225e205cc0df01c603844b081f103ca02e410442278302041a104c0df01c603844b081070d12060205cc0df01c6))) (q (ReplayFast.packedGroup 6 0x13ba711c20d04221272710c35b0449387e0eb80749c3b025c1fa809c9c37055c5dc455581c200642aa4e19830a384a70bc13719cd32e60928cb89b2b06b46114b798042365219ac0d7066908a601082288a3f14d428f4705853a1c12264c53709911a360068b7883071a340c1401580ba005270ac54b0fd5384e04f827d02ed30de0b88c84976f30dc5db4e1182c60a8a27dc50f09f5317e15e8c5e9c1f0444610412f826e086c0974e0d82ae0c1c64240038756111c001475d86b606cc248834b0eba066a3b0c3670ec1382e006819b0ce216ec09b8e098bba170422a4cd583ba33526e0cdc116ed381e28784549c0b11ec21c4e0386da0892700c50f029e11526f3c50f08a131c62228de698830b0c2724c1186da31c25bbcaf115da0adc60880fc96ab0d6c5e645838d1a05a42c88b77026208dc08e8ca6844b00345aa4115844a1cc408a8c41027e160a66accd50bd537fe21282dd172137f64ce8445132d37ee0a485848007000c000863505522bf210cc129043137e60af8c7e98e32c7c1a586070c1e2bb42de8c7117f937de22f84ae9beb130421f4c71835a06646384b1f86da2c7c5894df3871a12f22c1c583054537c61b6834a91b3236422288c298cf0b0c6338d5a9bdf0a9415982ea8aeb008c1d5872a817f15d405f4d6b801635aa6f6c4cb093537ae2dc8677033a3674278469382e233cc05e86931a0936e61d580230c6a36e457e4de9875a0eac5524c69967631a26f3c36d061e2c226f2c30f0c85378e1d68aa49bc331a45294ddf8a1e113a6eecaed0b2631a26edc9af088626a26eccdb5088e25626ebc0210032202a52dc445088e296a6eac14d045e04ca6e9c2f308a937460868cbe9b9f0eac6304dcd826e36366c681329b9711ec21e4c11821a30426e4cb9f185e086c0ab8b169b8f2e7c3f347638ec62c4a6e2c20f03f1370e14085328e77110c39d4dc188ea11922aac555163936fe28784a09b7b077458e4dbb82ae3212317c1490c5d36e61548b909b6f269422389b88fbb008c00f88b88fa71f4c22387dc9b6b111422189429b6724fc010885a9abb06b46ae849e99bf06cc66f8d76994318541b849dd86b618d214dc3ad19410a5e1ad89dd1aed00a614b841705360904014472d80421cb26d8c3ab1405308661080ec8aef15dc2624daf9a92148c6d6c13702ae2cf2634c11118d136ae1fc85309b532bac0cc80f09b4f14142784105820a12e26b3c00b1acd1cee588865f0a39089e39d82270f69369600e87ca81eb1cc407a4da3804200743da4da18996127a0a3c1470c5d307e26584b88ed303843b440f5844a307c08a8c41021203d40c2827719760a8a638cc7101fd367e65d84148f031e0411387f89a77089c0a38d3a839f073c07b4d5f81c2357a6cec505035a12826cdc137025d347e0f28d1e8a9730bc2a58b9e9b33002c3f34d93857a0d441574303801a364a180c301060531960868c649b2f111431c4c5f85e6317a553c315154d0b7600085dd0c1a0b7415845d98bb20ac26cac445062a2c026c9c0df1721364622284249a47057c69144678a36119a193c443064d343e687853e8f7b006c3de4d2382ce348a6c7c5a501fd00de02e80369b1b04c42a5c21b0a95362e30686608e671ccc1a64105897a09ec0824d0b8046342a676c023062233d46764d8984221382171c2e3069d361e11b81349b0b05c45474d838bfe188a58ac21b02ae14fc58a8c429b0314ec29c842e9aff0b841a74d7d86b619326bdc56100fd35e60b88c2e9aef0d6c6314d758e460c442fc8b6a9ae717e46054d71801a002c3f24d6f8bba0fb266acb3b19a92d0e1838b429adb14942814b3d82222cf46214d6b8036001a6b4c0110a86005a667c5a50b76333a587cb0f0339077e1ad81de9acf006c2ab4d658b7606725a8cb51056d1da63b486389ac706cc5f545d58baa108a6b0cc2101dd357e00f8b909abb13042194d5b822216642d28c6981da31a462146938d26090266fc6050c1e164c66f4d5980ba00d26abc52508dd35560868c049aa707743414d5186e632526a7c59b19bf16f466f4d4d843633ca6a5c213025532861ad8ca098ab0d6c62a4d49847604ca305c3ab0046182a60cc2c318320fb26a3c17102612fce0a78bb68bb32fcc2ec4cbd8b3232f26a2c16b0215350e0a0813286070c0c210445d80ea11740384d41815201a269fc22b04b604ca63ac34b05e631d212ec1d504ba01a269ec21509c12bce2228af29a77036c06e80349a7302840464bbb8b26086c5dd80f0885b00342164d3784a604ca5f5c19b0ce216d409b8aed17d604c258fcb1f069534d613b84149a670c04031803881670c0c059803a9a6317ac2ef8cd89a5f17ac15c4b9b97360672696c0b1029600d2695c167021534a613782a29a4f22ec22288ce9a4b09c40854d238546079c68f4d218a4a13ea68fc11b021117de18785f69a3b003462bc0ef18ae165a68dc27f0a6134660b580bc9a2f05540a082a29a2b166c2de8d069a2702cc1b24d118366341a650cca1055d343e10d8b9e885b164c57b862701de0abc216849096db2db42494d0d8a4a12ea685c3ab05dd34262cc85bb1a0f03bc0868c07033533f608f801699ef05ac0834b3f967e30ba672c36d0c9933060c5817698e706cc6394cb183662ff2649cc19055d2dce1578b73057131d63028af71889) (q (ReplayFast.packedGroup 6 0x16a217ec02905f90c0601483009a2f00a4691458d80521632671c0291a2d0efe01483be994b00a4652415180520542657c029195d332e0148ce2830300a40c04ca78052329a63ec02918f910560148414884300a421042a380520a8a2eccccb06b617626b3c021000d1ba622383a90dd1354e1588d4995ee160269fc1ef00ed34f622283ab0e2934d622287169a5f0c445b54d29861e1ac267ac3a905dd33b6161854699cb04dc7034c7780161a42103c447040d2d1e1a88c3a8f1f166c31c478980122bd23bec3ab0c691db62ab8d5a8e7b08ec0d54735822203aa20dc367193500a620d8c770051169e2d38aea81b3327c07e4029805203645a387348e630c5406ec4451b9d036606c802919ca1df4039836701ba328c39e878f003a1e2418887310eda002434e4ce5805203643c4807100e6075c1b38ce4993f2bb42a44bc996461c425b2caf10c612d3e00680ee8b5f33ac1a744b7835a155c5e440298052327a20bc047169e03f2207c36716c90bb62d780ee8133111418782ec8053026420d80d9032e00a40388073096e103c20b83b909f5106e20d840f01b20ddc0394ceb800e183a64fc41b082e0d9464f4029881e00a2672c0dd0022004c08682bd0d05326e0038d2e98ef03640f7807098630adc00385ea982b0e6438b40db86220ada04cc40f01b2036c20b8099012e08fc1db45af8aae1662002c0050b5d2fb60028c7697c300146724af3800a2bca5eac0051af92e460028dfe971b00146b5473b800a1cea5bcc0051acd2dd60028b74961700145854b73800a36e25a2c0051b2d277600289dc965300145bc4b11800a3642580c00519d9175600285d495eb001457a4afd800a30c257dc00519e9182e002860a8e5b00145ea4729800a2d1238ec00517211c6e00287288e3300143964635800a18d238bc00516011936002864c864f00141934715800a2bf220ec0050839116600284588e2700145f04549800a15222a2c0050a891536002854c8aa300142a84639800a18e2388c0051621160600285808c6700143194425800a1092318c0050c61155e0028556800f0014003469d800a2e3234dc1dd0ce5151e00285468d2300145944681800a2bea30ec62717fd16b61ca806a8b5310a4085827d054514361618b7288930e5c5f644298212061c0854413872234f2201c38f05a50f761c683d708410ec613c8074836b07f40cc81b4851308b40d4428784c224ac6f18a9a84c3098455583af125909861d583a9126d04ee16a83c50227173c30e83b081ab0acc16540b5830e0042032c45108aa0f7419f8304806709840198065082602d2032c03300c9033e06a80d70d3a09e40898b9f026a04cc0a68185019e0a8c1078691009632ca089c69d019e044c0a6814f02862d7409d8091182a01aa09dc0d301aa1a6a089c69d01aa034c0988c9b02261a6c025827901222da40668211041e079400b817708121032089c403051a0a2414380d501a6033c06b87110e2a024412b8b6916ba084410787170e361c4c073813b0b5616b42d4868102261434214871d0e320f7c22480390169326e06a80d703121a4234ec0d501a21a725e8c3f3076d2d661d580888a6314c425c4601846a04d22d7cc771b1d0cc613c8dc485fb09845ac40df8222037c00682c31832326c15b8c930bc22bc41e3859301de091c67d802705fa0b7c31842fd866205fc17e86010b5e04f25aec20d1a51148e1068d491a6a148a5a9c50f19de13f41f983cf07711dbe32d8aed15e20db40ee8bd117e9078e0f181bb034d1b160d381a9041e2da2344c1f70211140e033806b07b202d2104c36d1aa5069642a88b9075e2332070c16f1c21010602080b981720eac1d68a7a81732a141d78a70808324a448f83a91239001605c80e100820e64002823b0a061a243628209034a09ec099876f026908260708e2b0d8a03840208399000a08ec281868904fe0822362c0e1000a06e611d8ce081c3010406f80e10372107e20f88f511d60ea4474441f96ba0ebc1d689a48173001411580b8837301041cc80050d1231340dc841f1a7e09e4362841519cd1b165dc8004883f00140dd81b9800a08e40208399013a313434481a304f22ee4099818504c238ca070c00501c206e420f40e1800a1a246758b53045608cc15186c501c107160e2841e81c30104070868e99d733ac0024d3f800a01041cc8c4d04721a240d18bb9026609f420a468f8d1e283447f83af13f11a3e34783ad075223f2347cdb11211070e0e1808289ff07bc25f413f8426069a020c005008208ec11c82a10d1d0106347813509fe04fc69f816f02c61a2471d82a30082138c1504d3f826a34fc71c80051c6a38bc0bb4e359c6a04d209fc135027e037c0708e39000a1a244b981ab035209dc1068209882a352209fc0051c6e068c13b8133027e082271bc1c3000934fe69f813489ff04d427f8d3f800a1a2469f8ce119c534fe0028d3f035113fe09a827d0d1238dc0b1813309fe38ee6708004841300143448209054606e40f081a29c6f38dc71ccbb3000938de09a827d02ee38d60c28132840309141004e3383c20a8a718c3df016938be13b81aa9c5b0f7c5cf80b49c57148c0024e2984720272100c2010b912cae00680df1655389e23d8453089e098c1eb85189c4b007417c82ee89b3136403a807304f207e2277c3a9088e) (ReplayFast.packedGroup 6 0x3440698088850b0a14102850b0925092e248848f0496142a29bc5370a72123a381c0b700e11bd61a382ea8dab075c59846cf961e2c9a138c2711c8d1af6250845506a21702144c23303c60a8a0dcc28903720a8a35cc1dd199d1ade0ee87628d6b1ad452683af14751ad61d583ad14891ace6b38b44805b077401646af8b72343a355c64108c91a9e2cd8c68805b00b45e9469980ba34b234bc3a90781137e24e84a1072a137a301c1350776332a2c6c1f700ed15760e5806a8ab30d6c6b542d586f60b5229ec0231a7914465a9802a83e711140f9450980461a9a133c02104cd141e18a8b5e89f3111c7174165888e059224dc72f0b1911f60118b5884db3464715409b84da026a235c00d055d100e19b84028803083c653433d87260cf21fcc4cb0936097c6d043f5897a0fe425d411d823a135c21d43f38312321c0bb43eb84fa09dc03843c987ee0fe423943c197920d3a1c2c33908e50686028831f03410de61ad850c867f07746bd432d86c600aa16ac3c307d50b4e287849c84172efc076407f841601fa06ac37d01a90a2e16a83c50c0509fe2ab8c28849f32842ac4243876a10820d0c31d0841065613f827109f9033e0a182a2814b14041f984fc814706845f7826f03f102561e1855c805736fc015850f0936085402dc25b02860a8c11b84fd026a09fc20a4053978a1c92015c50f093636fc10a848709c6381c228833f16fe33a404a846b08020a0401585010a220c1421083b9004a0de41cb84cd00fa024c03a853d08fa0a8c067824300a6029437a87090e061c2c355838507960f9c195828b0b8d014e35b86bd0d721acc35a85370792141c1f3832b185500ae6748e07012a0a04200850f08a211ac24d833f16fe36fc10a848709c6094c27c82a3090611f40c5819505a6370c02984cd019a108403e8091078200ac02d86bb0d6e1abc35e86b3068e0e04127850880b7028c38186d50d320cb402d402b8d9e1c2c34b802b0d71025628784fd09f60f441fa8095077133a6287849b1c0e114419f807316ff0e4426484fb09622dfa264c3d107de1082169c39705a500ae01584c88ac30744151407f80fe0e2c2b04bd78632110c5b282ba96db002c67641f3861e2f5c5ed41e783e6079c15146ef837a070415145ad83662db429f45a9847e35b22b2c2390345138600e82f90e25136e14c814b1c9506460c88d00896707b42d44497815200d224ac56515ee00c415880a119d10f5e1378d24810302042d683d7010201aa1ebc49507ae0d92242c6e30dde0664375408184be0854040849709b613841c8844b090a03cc0ea84b301e638e2259c4b309ee06aa71cc4ff03a912160c98485054607d45a644db842a125c26d4571842e03dc0954521865e0f1c71c426992c625ac1618964840314d41348521040102962b880a49ce7007438a4e7182223582737c2c3193539b625e84bb04ea36aa214c429021632ec71a4289837e0a220bec0a900cd016e0be805a9cd70bcc7034e69899612f4733c37306ea1082246c505164616e42928d2109fa0e6410d848d06992d6606980d116b1363e2238d8e9ccb111c1888d8e9cc701ac0e881cb0b5316a40384e59838e020a1a2c4cb1a0612ec1a2828108420a8c0e88e58975f071c0d34ba186b62c2a245c36d17420aec61d848b175d17f616185fc9cc30b0c5fa4e5f855218d25c3cb8916862e3a5afc445170e1bf220cc41916bd1bf601084450df9099e22282669cbb02dc5d34b5d84a62d7272dc187053a0a540c04e59899636841eb849c9caf0f3403d4df3872a37ca675cceb0695371611d81a91b8a06aa5b5c315088a0be45b54dc5841a371409a4e55841a07e414881d4834306845f746a7888e0ebc38a43e182921a9c099813101ee0f840c38e349ca703842a74dad8b0a36b42a7445b88b610c271bc76b03e238da1a1c01700220d0c169425d84ba01aa725c133026208d41178e4a9ca308fc6794c39861e30e45884e4f82222d3a726c99903662aa2725c15f0545305e60b806896af2d5c450423d847a148c62c4b818326083c15140a784a609bc5c0405b814e00ac02d40a5879a09440524e4984fe14ba653c26f194d391e12c82a29c8b0ffc1fb80729c87002c00e86909c8310f421c81871c7f085c1514e3d846e0a8a71dc24104e230ba71cc381054a2d8233fc0210e2d184e1fa80cc87070e0c30943eb868e0f8c30b424d87d6093219ec3d5067a1082284c67f0a1138de13e80709c6b094c13882a29c670be460c4e2f87521c52715c16b026a35141378c7c88db11ec2364e11835a1bb2633c00d18cd37fe5b28bf4809b0324060804d026a02f41204c35986a1c426f1c31902b6105a122c0c100e106d612281b496df0fec1bb46bf87f601c2309c48b040a13122fecb65056d161e3188af116ea0b6415b43b1801a03c45b782ae86370ec406642d586520b5418d45718b0e1afa1b0c2a50ae20d8430985fc8abb0f8c1a3837b0aba188209dc3e5065204ea6e7cb9d18b208e45dc81bb1b8b04cc13b84149b7303040394db19c0a304c6424d9f822e046c1514d978532084c2814d91871a0dda6c7c3a90e2d35f60338069035a0d4433e4d6b862230ea155c2c30555081e0108311040d348e59c80fc86830cdc1a08cd0805300a46cf40e1805203821eec02907b9148e014852296bb00a45ae45a98052)))) (q (q (ReplayFast.packedGroup 6 0x6e617c8c76821307742cf40f7896603dc08481b903ee189a0dcc91d127206e449f835b11d2042449580f712760b0c34481bf021a31cc48741b9821203dc0fb88e9123a03dc08586ed001a03dc0dc81c2821324e448e88e901ee250408481d708fe24fc1ad892b06da2dfc6f88b0f057a181c49d811f0cb637d223fc941021223a448e800d125611fc49c81d70a1a24ec0868667121e31047088d1c8ccf07b407b46458c5e310223fc93906da03dc23f81068c5f0d44015450d92720db400680f7023e1b2423fc47f037306e449c8db5005614441a8812d1cd61912084c91d11d203dc49c81090c5e24fc4958b7f05861432317c939123a03dc313893b125631041a88e628c4f192c07b4109821203da0dcc1b9096703d407b41bf810606ec0df84b28387351449e41b991d224740e181b883a714b425d41c381ee24e40e181d3127e0d6c4958b2b0a1b047c49d41d39256070c08681d312760b0c1efc6390b0230f42cd862506a235745a741d38386047c07b41c38d1203da0dcc8e907be06e449f80f70c72166c5a781ad0366243c0f681a6837323a41ef8941001a06e44a181d3127a070c49d86390b02166c3128c25026e24ac2ea82c30a19070e07b811f0385074e49c81d31281143621882f31a3111266e5844908110f7e49c894107be24fc1ad810d068a30f21efc10d01ee06e44a183df08ff33dc49e43df9272074e07b81d3127624ac1b68b2b0e760d440eb8e6283a703dc49c864b03ae1cec1b6892a8387372c15e89391bfe24aa0dcc939005624ac1a88be0833706b4281413b877e08cc5af40f791fa06e40e98939123a1d5c3ad86c112760f7c0e1890f12560b0c317893f16aa0d9c1b4807503ea07a409d81ad00ce0bf407b413b86b60b0c071819b0b6a16ec2d98af10bba183431382b705560d345ff84e70275070e0e181d287bf1b0449d893903ae01d41b3892b05862f345aa8351179624fa0e9c91d11d224ac0e9893f001a143423f808307be06b4738893a87bf07bc1ef450d9272074c49f835b001a075c333893b0a1a1bb61b380748ccf075c0e9893f001a24e41ef890f036601d41b38b5507f7195415e860518ca005a1efc93903a624fc0f18ca100ea2dec1b382a316aa049c1a2c2bd002d074e72c890f001a074c5f581ad068a24ec08886ed0ce90d1649c8e59121e00340e98beb035a330c0c9806703ea07a41328ced05460184093801083a724e400681d700ea0d9c0c9893b0a1a2f3c1a885e100d6164c0d68e4e832701d41b3807103260af416782251cd20d446f683df00d1064e03a83fb06e6340c00b8013032604a41a241b9923a23f449c89410372243c333892b03a624fc1ad8c1083a7250449c88fd0372199c495890f03a618fa333c8e9123a00344a088fd0372243c0ee89391256197e5f581ad0c7f1bb41b68df1179a181c15e8aed1aaa005a2d0c07100ea2dbc1fd8411071a32bc035810d0ccd06e64a0891d1272373449f81b9197224ec2d0892a8373373449f8941123a23f449c88e9001a06e449d81110c7e0b0c495463f98b618fc60041b9923a24e46e6893f128223f44958b7f057a38bc0eb893906da005c0f5810d024e06e407f8b390b3e36d42d18307127a197c2544e2f802e069c0388129024e06fc1518273035537366e681c511d13736717891d11fa373449d8111001a38c433a892a9c63075c0d381ad160a24aa6e6c94111fa3734717c3511c57071c0354dcd975e075c495893906da0d2c303865b095a13046644c2183ba37346104e03847614422cacc010b2a2d3a664caf11991358e21286310bd2332657682b9199203fa23fcd63121d1106167847f088137d66fa84ac9b87075c5d74c9f993e2c7269ec3511a792e4e5ed830f1725149e28784cb1a061444661843f09062d7412982130976149c1514dbf860e12a4477830f11d112a6702846d098212a26d8c2c30e5a2f345aa844706a223c401588f48de32d541b38d8b192a12e41cb86f09b3310942ee871116460d6c326834d055617f41b4813a9b17149464a8395097110a621481a69b1336245d689089b1308ec5d54d839afe109233ac0ff058619d208bc061022e004221cc4d105a210e26bdc2c30e1535ae0ee88a89853111c1d48e7289b30c3c27040c7818e01421c8c391099a13622bbcc2913c114e629c81b3036215da59ccb3901fd359e42e8311128134f615e8c3c9a4b0d443054495835a12525adccb7079e2d6c03b4d1988ea114a25cc4b91b1212fa676c2651c6133a618d80728ac7088c0ce409b8ac6026a653cd3900d92be66058af917b532860d58253034d31a60068d988a5714ac0708c1389a604a4204452b9a0a14ac2968c131b620a8c10b8dca8a27144c24e4c57831a38fa615c36d0c7530a64f583a913c505860b0816d082a38d409947b1804600843d8475586b61d5432a4413882612ea5f7c50517fd2efe12a82a2974b0f3c0344b99888e18e25bfc35b1c052d7e1158b5998fe0a8a5a9c1ef09792d162238302961f19546c58ba48ec700842ab43bd8bbe17ac16182b705720fb466c846b07ce0ca41de83c706f6360a392cdcd1c1d1c2e010831118611c261b38bce8cf7042408581671b3d199e0d68c568a6f07dc03a450b847233ca263c36d084a183465a42858622190a125c53705ea2e642e786670cf6092c14284c68927) (q (ReplayFast.packedGroup 6 0x18342de86370eae0d6c3ae8c5b0e420af417c80170f9a04a4093814f190e0a8a3abc0f7001a0c0c30e801d1b660d443ec805d04ba1d5609480108ea300ac69e85268e9f2edc00a46758cea239239dc1d70dd919d66e288e30cea002c3e486ad829e1a5e2a580b31a66075c341ce6700e919d631f86458c3a03da31fc35106b600ac47845d98982123a2d0c0f70b42247c4758945001a24b416186a71ab617ac2ef8557056e0b641f64413810607bc20984fe8b9b0b0c1f68c190bae0c1c3168bf919a1169e3c786668b4300b407b891f125a171429189470a5714942368d0502c605c42954523888a0c3c31884e10a3230b43ea45198c82370225bc3510c690cfe1c5833e8387372c5f48e048147181c6bf402d81ee00b405189271252111c0e187111646165448d41c3923e028e01680f7014612dc4af88f3120e111c006893503862544170c2c305c10b065cf821b1bd5070e483895f088e160457b83a9084a2bfc71287db0e2219dc3188aed173e30bc0a78c870436055c27880fd0a0a043422881c319ae0b0225bc02d014603dc25b890909be23ea25bc523005a028c07b84b70a32137c223892f0b02164c72781ad0b0f01ac1a88b0a8a33254c49b811105860db45bf82090d0625746e18918896f03dc25b844707522e642de84df0a32243431a8e1117f914661d484470e22137c2128aff1c4a19dc2c08af70fa20ea4223800d0b0e053c5cf8933016608ac2ec85191ba5137e22384de8b2b0db461345878fa2157c0e3814f0436369c35e44b7801a03dc49b85870b2a24640ee854b0fa618fc00e84b68b2b161c6ec836d0b2a25745aa8559057a217c6e58cf3025204ea2cac47b175e157c0eb826f0456165464285cd1a0916560ab8e41057a169a2c3c36d0c6237fc578865b057a0aec5ed830709522562291c02d014603dc47a844711ce137e1b686968967111c4ee40a38146252a1a2c2c3001a0b862c385d48147028c47f428b826e070e6e58c5f1905028e01680f70516075c475894d088e070c2238b99167624b457581570c62196c0518c2f128e13643ea40558d5a0152145c02d01ee0a2c4758945129a04445cc859b1676393c1708c0512210b860d681a6851700b407b894d088e2e6459d892d0c62196c01c82e1122207740518aeb128e055c1878c2f051500e62128aff10aa0c4469784e105e61f540a78c2f0072320c1f942e1835604ec094801700ea1afc62442c1890605da145c4e10fa9070e23f8944837f04dc59340a395d603fc0ab810d1a0a102428d84c1095500b616081c3037e249c49088e511f20444051802d124906fe0e182c103ae0a2c0df88f3120e254400681110146256c1ad8675126906fe14581c3058203dc05181bf120a24041ad8c4111f506fe2d080a3001a075c0df82e1022203fc2d2859d0bd2164c730866685c3075c11d81a9035a39c20dfc00d129e0d6c29181bf09650a2e4a588ff0582070c47580a30a461652051c50f09be388c291805b014607e40b78130845b0be400e8b6c83870b041a281c311ca23e449381d701ee08b4492828b088a248c224810d005b00b4291890a851718c432d891b06da303c6b141c3838623cc00680f7045a1bac4ad41c38c8a03dc11685231caa070c47b88fb05c20db457989028387070c31f828a8dd70d6c30e464591c208b4473852311c6395431f4345923e23fc16088eb001a075c07b892d045a25242918911036635840868449128e111418784250bd20d1415b45238476148c0d4422d8056143c288826f1c4607e411682a30906379c227840119c6150421e42c181ee0b044798927001a252c30e835106b6189e015895a8c3b2e44394869105ce1a2a160c0f70582238447c88fb0c3a240416188ff16fe1914482461d91c223fc1b6873d11ee2bcc48182e186da11ec170890503662dfc3aa82bd06f3130470242e18056143c1a88c75089d0b0607b861d05c2168439e82c11242246c48581110c4e00b449242c1801a1bac1b6873b0582244c1bc89168e7700ac313835118ce244a375c92f121a044401689330056144410d86ea8d13043400b45a191ca23b4473836d1b610b8630e868901ee168448d836d0e7a242c0ee8627124a32c40d9848b0b76038c1708c0c8b4303dc006873d0e76070c14582c183ba1682145c36d0ea21d3c48b835b16fe156415e82bf0582213c1458445122a33cc7028dcb02e208dc10b8180851718c4388872115e22c8c5ed82bb05160d220e1c933121a0d6c0e1428b861a0a2a39dc0f7005614441a8821b0dd60db43138bcd057a1cec3908c45088a175c48a8af10cb6300c254473b85e60be470087cc8dd70d4407b890d03ba2c1c0cf85bb16b6177437582db18891b9e1798ce48d132394473836d0e7a238c0ee862711e22d542458655057a181c32d8dbe8c4f00ac288835104362c7a30ec91f0c3a23ac313873d0b2b24b44a289491222044416181b30b29199e4978933121a06cc7274627801a00ac1a8892d128a2c1408881ad0cea069c0ee89108c3b247c475873d001a24440ee861d129206cc6b0810d002e0b440388b6f00e91876015835103ba03dc28686e70e42311422285d7128e2bb423d8c051bce04340a785411b95143617982f91c021f52259c9131962253a23fc1110b3d070e0ee81b31962382c2d985050c3906fe2dd82dd0aad) (ReplayFast.packedGroup 6 0x3dc2df89510e3a00842c1885c8b7f1d9c3b284e3165636641a886268b5700341b685bf0e3618fc0e08857058631045bf85aa8c7f11142c1826d10b116fe1b684250bd218340e08c2b06962f542d5c3510056216a2d3c36d15e5146e03f8039005a03dc47288f30a36137c47a451b8c7e0db4620834b11da181c2c18af11856212a03fc8e700fe246a286c2f91ce501fe01680f704da24c4222807f0382214a277c3a9165112ce18a8d8e89530ea438c4039805a03dc01c891f11d600342548945125a0b0c3858bb110a912a621480f7129a2ec442a8021168910a62e28df90ebe0a8c0f38d2a87af0c3c60c42d7858600341818c3105ae151a0e9cb6517b500e601680f70072247c475894503a625144a68447084a17a448f892d0586036c0e0885483a724b41eb8445128e060c644885503a61f521ebc00d07ae244459582e706a206cc015894887af07b42148bb285cf1c4431c85b90b36341a0e0c1690ed602f463e411983ae2c1a03fc021060500e601680f70072252c48f894d088e24b42128aff00fe251c35781830231047618382bd095101fe187832702ae1b2201cc8eb007201fc48f41199a5e215203fc02d00fe251c0b586c880ff252449680f7005a371448881b30b0621541888457088a0c9427086e10faa32ec1dd81d4807323ac016891f01ee14441eb8039128e11ec08c811d177e379a01cc02b06a211142868720805b03dc01c81c11212111c47088f9005a23fc1d484b311f2003422388fb0586175431882f915e21f2c06d83df109a043466b402d807223e407b81c11212111c01682e707520a8403f84b393ba241203fc90907522404265870d094601fc3544483995231fa211c30f1b1d0706173803911c2070401684e311f20034211890511f6077c2ef85db1b1216f459186370eba23da211c8f911f60b0c07b802b0a1e0d4423585db0bba2c8c588834d0f1e240a173c03911fd074e1888e32838300e4480802d11c223e407b800d11fe07043758904838303dc3a8852b088a240a0decaed15e2149407f80fd03ae055c5a68b4308e506d60ad842a83030bc409ec5f30a99029e2ab8d64807303dc1738039014e060409e81b511ca24a44858925088e074a0dac0f7038200343e681b5088e160431c85a715ee33c42fe82d9084506d6088891912ba24dc1ad81b30fa21a3209ec03905ce029c07b813d11ca24a449084470c621c445768b23184e0d9c70f8b1a827b00b401c82e70302029c07b81bd0906111c1d485810e22164c59184b30222393c6128c2706ce091c0888447084a2bfc712863115da121c621859f02f2075c09e84bf0b56146c2df81b5186912ce22383a9084a2bfc7128711001a187448987d706a20b02241c00d01ee254c088893705860f7c3538d30837b03dc47a841f11c6111c31a8711084a0d4457f8deb1c4a086c5cf87c88303029c1738039005a03dc0c088e5008224a449084470e222c8c3188aed1636309c0eb8367097e146c61a821b0355060601680a700720b9c07b8181038206f422383a91756104c10d851b1869070607b88f5083e12cc47841819cb200b2053c2e7007200b407b80a711ca24a422381811216070449281d383661094071860d03ae1bb461341c1838224a20c0c1e3175607bc119807100ea0dd409d80cc820b0d9c5a940a785ce00e401680f7020a060405381bd01ee0ea422389dd0ead029e05381c1888e1094319860d16922c2c613835106ce37b460f85050a3613ba053c4cb001a246449b861d06a20fe46d081ad03961d844ac80e1026a029c0e98240837f06cc1ad8c228303041407b8181037a111c0418bab04a616042c981bf09060a220dec00d0dd62572082c2a101ee23d420f844711ce277447884cb037a04140e0884b0b9b008473241c199e605c405e8d050a5a0902082c8ef061e2cb437f8367020906f647a844713ba23c40c0c4cb0b9a10240418bab038206f411980e10301148e5ee8dea807300e448f434599e235ca01cc2e7005a03dc01c88eb129a25142238345125900e64a6892d088e148c33a8693007119d64a684470ce91abe17982f91906053c3ea4675807233cc609813a8a4724b429189468b9b2eac0f78e6c837f06b40df8c9c8b4311ac00385de85cf00b42d085cd05cd165e0948cd685cf19d407b875b124204443e9890b05ce24942cb80090f9e2e7c58a8c2e8b2f06cc17680ef003a165c35787ce85cf19d43ad80f712421f4c485802b0a220d4411882e700121f3c1b1814f185e38042a58de71a660c040eb8c8107ea133c07042e78d4e356c30786390aae0b9c1a647d384762e7c3e780091b5d1d6e07b891b1b8a14ac4858923088a0c3c3ad89250e4e18c410d8bc10a311d6e28785270a22330c15e821b035a2e6a333c5190c6119163188ddd0b0117363ad802d0b4219d400680f70c8a37143e681110fa6199c16185cd05f21f441ad87d90e1630bc0b8885a8fa30b0c00687d105ae324a333c90d0cce24cc2cc85970c1a16e431b875c8fa700343e687d306b624cc4aa87db858630e23e9c7d1088a255448a8b3712611f4659585a68f9b1bac4a7464580560d4400686448eb700b42d0875b0ce91d862228af30ec2038a3c7c3991a411d6e00680f70eb61114295861d06a20d6c01589548a571714295475b8b8a371400680f7084a18e438887510bba))) (q (ReplayFast.packedGroup 6 0xd44222802b112a1a3446b449581f6008c07ec5570b4a03f21dec0fb004633c430783ab0cea182c1a883bd0056236a1decd77115103ee07d88bb0eda006c35386390e8e1d141de889e8927075c0f481f51b1a08ee0a082a281f7371444780fb118201f411d87bd185e152c1a9c1d708b908ee44f807d19e2155c30786590b761d7445f85110a1e124a07dcdc5111e077432f40d5800a007c57e8afb0a9216642dd85eb0bf208ec07d80d50e360c44615870b07561cc41e5836705d61ca41a882a5092a00ac1a985ed037a2d3408881d717a62a222f6ca87172a2a3a1a9ca2506a6288a24ac5a50b3237840158a8b172a2a5206acafd003e152406a8545092a17640de810d022217b43468ac48bdb17b464a84cd899a0d0a2f6c373068517666ad8ac2892b28f451f8353822206f206acafd09c60d4c06a8d5b158d035600f85490ede1e9c06a43539ab628f207dc0050476007c57d85f90bd62bf42dd84950e360c44615870b07561cc41e5836b057a0bac394832f06a20a941e380fb00fa149c29583530d1a289207dc54900562a545148a9103662f4c23d82ed01f62dda21ac2bd1862326c183836719a210d464a45d18bb232522c4c68d15a1125611d801f092a16242958467147e1a34565446795fa191c00f85490632056c3af869d16ee075c1b3847508ce12fa2c4cafb0c1e2bf42dd85a5003e162434686b715a116265218a410fa2287a2a2c01f0a922cd418c815b0ebe1a74024850183ae397224acafd0b76007c03e85110a1e00ac10d84950a4e330c29582bd035a30c40ce8700892b2bec30783511be22bf42dd8a43033e1cec1a540d595fa19842dd85a5003e0db433a83a301a9124e10d8b67198508ee57e85a5003e03f611d873d0352075c0d68aeb02ae03f21e5c3ab160102ee18c815b0a31001605d88af017600143ee8737145e1c8c34685df1552380401582f306a23114532435d80461c7205dc0bb06ba00121b8cd7711a10d7645683ab113a1cdc4468b9f043606fc4598e0100560bcc1a8868a86a715442bd847d0756289c3cc872b0c160dec5b04247990e126a05dc0050176007c2ab85a5048e1544591854515ee16ec39b814f173e1d5c3c7821b146235dc0ce87c9035a1f32123cb3f153902ee00f80070bf21544591857b0aae16ec0128737048e0eac398814f173e086c046808f01760d4c395819d1626182c1bd81b107960dc430d858916f90d4e50e8a331aee11ec6f38a34848f1cdc00f854515ee155c2dd807d14c628b412382bd173e1a3410d8aa11626149c551424798b611ac3178aa0800b00141238a64859729fc135c4450e39091e0028817000a227400287bd048d05ce0888172848f2fb42dd8a630756371450e872b0c160d9c1a8802b14d606d670f8bd2834f11140da41399b96315c70240ff892a151207ecd9b15e903560ee8dbd180a2c4c5fe84af021e0802029c445060500163de85570aa2001c2cc857b0bf214042498005105222bc54d87a105f21a442a382eb06a20e04195831300562aa41ae86210bda010c0d681b3145e08ec0d440439c9e0b2a002c7bd0aa22c8c00288271aee20bc692802a800b1ef42a8857b0926001c2fc8b230aae16942cc88ed05f23894721854705d611141a983570656360c1f380d5034e0bb461280fd048e04e400280ff0e8609ac0fe8052800b124c002826b03fa010c2e8808f03321e2a06ac3e706560af4086811101aa17bc31187a31b961e92476c7bd0aa22c8c1a6835106b600ac55045018f7a14044148a9b05f21a442a382bd1b8a28bc3178e4d0d120bb2280c3990f7a1544591854515ee155c32b85bb07560e8c1cd879d0f36140451688f115420d6c32a8cb118b623b462248f1805633bc1a8821b188a11ac1a58b1311db0cbc475c37d049d140611d81a90abe14040d68bef15411ef6011801f0f7923a60058e6e91c7002c38e485d81c603a42cf462b83ba122a1ffc3ff0c5521660ee876890af17141518ccb18fd21561a8802b133d214e18c815b16662d440eb8702909b075c66747d990ca002c3d947d79326002c3f747d39b5e1d5c448434786a20d1c653468d8aae16ec0d9868d0a7d1f461ad8df0892b125457a43f387e604c225bc399096d1f3e006800910391f3628786bc834f00340d347c991661d5c556478983661e223c7c89d0eae299a3b5c111034f155c17685a5035a03fc0eb81a68ecf06b457a476580361ae23b0cdc5145d1d7e00f8c9e8d73155c35c475b989616023abc01f0ed91d4600e80090301028e1b6876f03ba028c59c471984361442172cb4700550b7e17282df18351b8620a81348d5f056c5c541d386da074a253c4a717b51a4e2f58bda8d1b2ef457a467586da16ba31fc2710c4f11ec22845bf97ca10922d5c30f0042363a01cc039005a2ec42c1c1f708ba021228dc0090e3905ce0d982ec80ff001c2f5854515ee0b0c66c871c807300e407b807f0a36160c493836d02e60104494834f088e2f220b9c02d007201fc28d8583124e03dc6e2890b06da05cc22289230382322442887cf00121c6a0b9c36d084a18e45f085e90b7a0d44615802b10a224945e981d702e62f6c4914583801a03dc01685830b56257c22383a9038203dc42e8d67004206022d5c00d06da137c579871b12b2060c42f4583805a03dc2d58583088a09b44ab4583801a) (q (ReplayFast.packedGroup 6 0xdb419bc3a31a450bde0ca800500720c6c4478a3d187e356c5f6880a84430d9c2ac4195863608840028039032a11ec1da82f7112208fc2a78585187e37540ab816f02720af41cd833708da14ac1b842f78a560f22125c2f704950f2623d823f0a9e161461f8dd502ae05bc09c82bd07360cdc23683711132225c1b68b5511150dc623d802106222d441b880b70be2027c1cc84f5161a0baa1dac31b145e001401c82210636065423d8c3f0a9e05bc2c28dd502720e6c15e8a35143a04dc62a83a3821a32ca1cdc02b0a1e15042274337866e0c8c1da83fe832b065444686c7112a111407c888b0a9e30fc1ac81570f6e0e6428c85f11c490d8e22281d3113106561b1832503290d6611f854f1c3216120cac31101f20d64512854f0b0a30fc0c2881102ee0be40ca844d0ded0d661888021088a056c28c8548814b143c11f854f014a13f41ac8532870b08fc2a785850e2e06141cc8e1286c7008407c823f0a9e16140c2817704fa027c1cc86c71a6a28ca1acc50f03290d561b68558849b2d946154221800a00e41268221000a00e418d8a3b0a9e0d540b78585187e3754295880b0272290c00c82bd06da326a1aac54f0b0a061407c83eb02ed0c6e002823d0071093611e888e8443001401c823d145908761d5802304170c3c69a4173804609aa06ec30f01b903f629283851aad03ee59d85bd0d6d03a618882c301be082c06d4089857a106a040c12b1ad10016002800d0102228407d8081000a03f4004800d0002227c3a0873f075602244518111014603a43938ccd0855028e088800d00121ee422280a3114a22a45cf8363037a086c45385b50a7d022644f83ab0e7e1d043dc8173114e09e439387150c7218d438b8221043a0ca42bf835906aa0c342e3824d011109e644f8445114a14ac6b5854a82e71cfc3a0889f090e03a422288a508f6053c6f340fd81020014006889c81f70204002800d1b8a222a074c7150e2e18c431a8329061a2bc41e3852105720da45b0408181d202040028009001a0004538881b077629945ab8173150603ec53e811104f229fc616811101fa348a13ccde300ae331c42940fb8a5603ea123c21b0e4d05ce00680091b92206a07dca7116ae299407c8a7f064a056c42986db057a0fac6608e4081d30014040800d1b8a2882040c00501f6020418883ab165a0d9c03e807300ea09e418d8e450c261bfa040c0810012003440c83bb02e603a453c8247073214ac5398111037a181c1a7836709262d32123c525001a002440c872f077635b4690821b046e126c1518367048e29cc08881bd0b6a181c29f834b14ee0b361a8855c848f134c09484bb0882075c5ae8d8d00d604b41e483dc81d3003400488190e5e0eec3ca879706da07740748df1069e0d441cc83a30736091c53b8cb109160d542da830b15e2196c31182b9095a17bc26182cc848f157471e871e82e701f41928a750632056c67f8a790926117436d4081801200346e28a1f100e0c441d58081165e28945148b2d01fb053c1b3824681f703f407d8dc502e600121d3c0e11b0e0a8a0b9c3ab0012003440b8a1d02e629b45cf836304360cd453543638a4a152c0a78e01005613ec0eb8d3306c613245a640e98c1e16f43038aed180a03a45fe43358366000429f8c230b760d442be8d3900d105ce004800d1b92205a07ec0bf000903ee002800d017e020453440bf801a298a040c3ab0e62056c18a84450be22bfc283864108b21192002c07d000a02fc3ee8081117203f444885510a9216e407d88cb02e6231c0de81110a5623120b9ccf10bd61d243a5830f088a0d145ed8cfb03020df419783a7073e185a07dcb1303ba2f4c10d8511119102066e28173000a02fc07d87dd0a921c6c576836708ce0cd42928b4d192a075c57581571aae11cc19c808106460fc469043358e161c6c1be8549166a33c432485f906221d5c56b815b088a1bf42328047074e0e7c19a446781f61c2c15e87dd0516109c38582bd08fa01f429384670d1a2b7223ec70b0e360df42a48b3519e219242fc8311144229240ad8445068a1bf4232804705ee0e9c19a437186222bc41b88435857a036a0b9c0fd000a02fc07d87dd02e610d423e875715b511f600280bf01fa1f742a48aed01f605cc21a85510b7201f423e8b13180a077410d81110a222f4c56c447d800a02fc07e87dd01f605cc21a87d3148d10d638583bd857a0a2a1b8cdcb1c0a11ec10b84dd16ee10646dd428b9b96381472d82170b8a0a8c07085291a0905ce2a48aed166a15442dc871b062201f427181730e361c2c1be8549166a33c432485f906222b7c0ad8445068a1bf40248469065e0e7c28f417382e6056c52481dd16262f4c10d851115b905ce1b38aeb0daa012207ec0bf0fba03f207dc7dd01f62ae40888173157e15242ab8545037a17620b9c0fb15721f7408885490ed62bb46028a3a81f71f746e28a3b0aa215242dc8aed0d6e2afc3468abd08ce2aec21a8dd103790356086828a817f001406a80fb077a02fc23e802319e2183c2a4860b16ea0d44222802b02e606f40888371114505ce467889502e6235a23ec00501aa125205fc0230aa215ec23e85570b4a1664678860f075619d4469874d02221dac58d8c4305da03b444c81d903b605e40d881990c7a1724047836b017d0ef607d83bd092a14ac011860b16ea) (ReplayFast.packedGroup 6 0x371a03fc23f0072008c03f4015987226ca002c005002a03e41da8c6b00ba103464b80111cb604ac107821300d632341b2833d1c010ed61e08e5b07690f061a1801708220e3c1c98db9182d0ed60958d97041e09121cfc1e900e10df61b683c0868b08fc01c4243804633c432485eb088a0c3c1a28bdb030230c419783e3073e0df430b853b0a6a118a04fc30f165d005600280150a9e05b411f885702520d2400882d1059e012c04b809f015a090a1a4c129002d0cd6222830f0ccd09e61b38db8810f111426c4015800a021c00a8009001a0e8c40d4087810e005401c8dc504f229c451080230d1a155c54085a50b761adc5418a710a56149c53f82bd061e33ea13cc039000a0054043833504f10266605809915f217c415e836715da0eca19ac0390046001400a85570b7616946e2833506921a3435b8ae30a5609ac56e434986920d142a383bd14910d2617982f917e6203219ac2b3005606b41a8833515e909e66e28a3b04f2006c1d1883484f3155c003868d0b4a16ec2ef8abd0d6e00ac13c8abe866b1b9c34840d5800e177c57a80d505d9021e04380150ec200e40028023066a144415982370396215a19ac68d155109e66c98526810f2a6c00ac039010e0d2400a83b50756001413c843f19e6086c1d18009001a0cd4410443f8012003400083a30416207a1dac0870012003400283a3102d0d260438005001a00241da4087802a00e40438023075610fc30585750aae19d42cc85a50b761124245835100560d242958a948917008c67885df0bf217ac1d58b751bde3362152c2a505d511260118cf10bf203742ab85bb0b4a16643058351005611245478349869214fa224c02319e2155c2d2857506ce177c2f58b750916336221fc087002a00e4002843f095a33cc11b8171017a04c42958c850272215c18f81291892112403a44ad807209e4002443f804609e421f868d14d510fe66f8ab10a7a0be41d1882e84f30eac015851105660d4410d8d94810f005401c8005010e09e400d83b58746206213cc5570d1a16642d285bb14ee1adc53c84cb074609e41a4819c84f306b42898502810f005401c8279000a0ed400d84b7095a137410d8087099204d40b68133026e2e7c42b883b107a04a426981b306b610fc15e83b0895b0e8c2dd860d0bba16d457684ad1075137629f83a3107512de0028015076a1c6425b44c98d6e0db42ad44b780560acc1a881ad033a33142dd81370bba170470343b58aae16642d285bb069206740d683a30b8a140a1a4c21b026604d409b81571b510ace2878511093a08dc26b885684f3298c00280390746209c00d8015000a09e41d181971542171428181d5042a08346cb8075056610fa13cc0250aae16942dd86b706922a8a0c8c127032100560028015001a00246e283a3100d005601c8005002a008c1d58dc504f2287467886750bf228a406e852b144909e61d58023076a33c433a82790bf20d441ad80dd0056295c2958a5c876b12dc1da44c385f205121dac3b5146912de1d5802b06a21a2c17982f91c0220221dac35b0c1500566e28a1f002a29041da8cf10aae183c2ef85a5095b195462d849586ce122e15e83b2802b00541dac01b10160e8e02e80111cb604a40ca4015802a290c50f8cf10bbe0ed440583a318d60d4462e43b5804a0d262e2802b0a1e149c281854108aa072c02d4015945a0d2400d880b077600541a883a380ba15740088e5b03290d261b6862f19d50ace1b382bd1c4109e63458cf10e52060430785df06920acc2354195877638f4301401586da139461d82bd060e2c0c00a81291995028e0068009103502060108019103100160028039032a0e8c04083b5001a227c450889d04f2228c088854f0146055c2154279801a2284054823f04f22f1c25b8068876b02041d181a7801200343dc408181020e8c004800d000a12b401c4081800a00e461f819509160ed41d18009001a001401c80f90f9e206424a81110a9e16141888823034e055c0c28d23103e0d9c5a681e9010112b661f881a892b20642a7831102ae33fa245c3a3001200340028039187e205a233cc3f0f7d11360ad83190ccd0e8e1d18005007211341da84671b5a228a233c0050072119c30e83511a8216146d681370f8211f600e80fe88cf153c2c28157026e2cf446243b5800a00e461f83b4889b0e8c0028039113e08fc2c288b91b5a22ec1da844d08cb06b40be43a38746001422ccc3f0071113609b800500722c9c2cc860d08832f1c1cc834d08370d446a041138bba1834622846b0696044c1a643ff989e2fc45e3411387c60f141be832f02250e8e0028039074636b41da8837103a21041e4882a876b16141da854e87930c44010861d000e1c2c38d85f9054a1bd21daccb307d604a417e841500cd0e8e00283a3007103fe17c80fe8767005c5fb8074874700642a7858502ae0e8c06c431b8a1e330a0cac0050072065418d8009001a30fc40342f7873206020cac195000a00e418d82f71b5a224a1b8ce071bce0bcc23a8b8485ef0c6c17b819500420dc43b68a4686e30bdc010876d06e20c6c17b8195000a00e407c823f0b0a30fc40783b50a4a35b427e83b31446143c226844b05f22944668835b0df210641b243b58042293c1ac8445062a30521b8c2f700420c6c0ca800500721db4529854f0b0a30fc0ab8a310622))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac0f9c27917b505a60608bb519460cec19083f707e22e3c23c81f103ca08bc08ccdf905450196114806502d207cc08c897883e725e4222830f13060db40818039047e153c2c8815712c21abc5cb416992f2111418785f1130a0ea44ee898116e617f401c897d0996120c0b6408b879e0eda032c169011608a40328119888a0c3c5b98687007101965d8822912ce04642e280cf00ca06dc3768c3a836f0d441ad802b135501965d889670b8a033c122803908be118403289a705861bb45aa858d17990196032836700ee12f406484d310ad019612281f300ea17145d8896706e60dd40db8ccb09a612ec09684f708aa1144180848100ca0c140fec3d500d107ce2888b9f13561f9432a8b8d0c1d06de21386df0dae12c435181ff0db904665d889670452046401c842516f21f941dd84930e2216e45cf821b033a06b4376803917aa07cc15989aa811705a4245822901162dcc01c80c101562bcc1b38b8f03ae07a43178b06819f075c0f481f5019e3632045c48b045226bc21287110afa18342dc81190072107c1118b79196a054c2b189dd160e0d9c1ab81fd036e075c598808a823310942f480c1015609f46658135170e086c08c427d81820e7a0b6cdd502da04d4736823503d20a8a0b6c16d199607a45c78dab097505a61148169038209f422289ad12ce0db40ee80fb0bd6198c6fb82ba84fb180c1878b73007208fc23c839904f9180e4d6885912cd14765b989ac83e707cc39689a682d308a424581690c0614744d6830f07522cb41b38db90072000c03f451d9bca259c0ee80fb0cc61472301c9af12e6272c1b680fb0d2505a60b4859104362c1c21281d70bd22bfc5c3803901ba180a317cccb18f108a6114898e8aa7335461541f3804607ca114c229131625d44c48445061e37144ca8de50752264c0f78bab173a086c01c8cdb00fe39742a945f1930a260c6f289788ba72f8c2f6458d8c5e26aa2b4c30f0ad1148e67885510c1e148a04fc9cb013e26ba114c5d313162624187876110ca00842c689950be200e439883ab045207ca2f8c54f0b8a345c0c2458d93160ea410386fd04530d9c2f88aed0b1a258c11486d516391636042858d02ae02dc133476193120c3c3b08687043a00e23c5c5530daa067a343c23f0a9e030423c80ab0732332c59681e90d0d1d864c4830f132a0ea459683671b721d8213ec279165906162c2854f06b206141cc8177165a09f40fa8ba68ed7006405d85488ec300e401184228e8b0dcc6dc4679861e0c6443445d38ec2262c3a2899313120c3c222810311ca08fc2a78157188e258c2c888650cf2174c5c9475f8ebe26b4439844507951d7e1b6874b18e221a234ec30f088a01fa256c69d0ebe12b4434469d8e961a7418788688ec326544c9898b1bca26222fbc9b9136e17dc4d2472b90e61cac434475f8e361d7600c87e48eaf218400c87de8d5f075c12241f3875607ca09ec13d16d50a7e6de829f0d5d1d362fe886c867b0d441ad833c8133026415388528e970c6434e474996e2269a2c6c3670b1a1d123a3c1d70a391d164c5836d13251cae6f288748a3b0db428e46af86321aba381c3191811020e0418996853708e45cf40838e0625e44d389890e8a37144d282c3135e1cac4d68dcf01ee020c5d581c7051226ac3978d7105351cae730836d0bce2c8c65a872a8e8b3714245471f80361c7a2b2c1d70ac91d0e11c8bb91baa3384070473d81c22d62395cdcf00711c7e1d686748e0726944cb89790e06269c4c482c31bfe26b46e2841f13ba1c5672c89aa8e07269c4c482c31bfe2eb44d646f99792163a37bcc8108a51bd63078c268dcf057c0b38dd517c60a8a333c01d11c5198601185568cbf007418146498b76337457a46478d662892264c0e31c221322279c4f30e39171e1d485c68c43332c09a461b85f213e230bc00b0c39184e010801d0f7d180e03e841f135e26b4111871116462c1c63d8c348a772e3441f416b9a8a33dc0b581d7021a155c29d45ed9c6e0a8a1e8c015000a26c201bc3d107a600da2e5c00b0b950aa631a84250e2a0aa42ab45d98756008c38a8e5f1abd15a62b483ae8b93111c2228ae08b8f111c72f84f88b6b35140b58cf703ae04343b1853a8ad30d9c58444c38016130a08bce37022e0a8a2adc447088a2a4a284c00d00161f7a245c48b1bb511b61da89fd0886280a090cc851c9211b2079c12101e513ae17c8508895713ac2554545803220fa2a0c9950a7b002c3f8453b8b3216ec076812f033d14d66a786388a67110c18145299ae2206400489888a4f21f400288688a43259c28fc00d13c1146644f800d10d1144e439800d1151141e4b180090fe913d6430800d10f1069e0d387d889e7077442e44dd8a96211a26cc009104513266a482ae896f11142238ae8895b00743d9448b888a111c4e24463888e2362224c157064d0ebe1d786b1044617d42dc867709e50ab62b482ac851308ac144426584ca38b221fc01d0f6100160728004867f0be472141ff83fe0cfa1f1c1b30b022eec39343c18d1a279a1dac447088a285a19ec02b138101fe01183ab03010056002899913160b0c00a8005131601fc63480011b8a25ec4cc82c3077635e4435831101b617ac61780fb02ae03844db8b5103d21c0a03fc0051332262c1618015000a262c4cc807f19e621ac1888c1b05f2) (q (ReplayFast.packedGroup 6 0xbdc51c8a2d004209b43808d8e817f0bdc05f88af116e22b422383a9083a227428687bb022f136c08b441d915e22b41d48039044609b4458841d0b0622d220ac57b0b7211320b5c5170d7902fe0b580be866b136c68b416b822e052c69b8c8a817f0bdc05f816b088e105441480090b6a20a419a84e114c910561cf82f7017e16d417b80bf02d60084277882d0c3629a20b5c2f7017e05ac0fbc00d14dd05ae13686b3156502fe5528a9b02d602fc20a8aa114c602140fb44158642045a0b5c827001200640b58a9f0886105441344919bf21162230c01f0a9a15e41d68169068e16ba22fc5570c91116668f85ec889b2c8c224c223075a32d40cf8501011d105600c851a87e327744c343d38cb22fbc705439f801a002440b4357931a002c3f4433d8c8e287a19dc01b0d190cd655388ae8643074464540298a9e161405481670052019a17bcd1f1c6e04662e28118822f347c08b41f7954606cc1ad8d150c1e196432a8bff092214142528e0a810b02140fb8d1f02ce1174725841505ed0c162a7858502ce00a417bcd1f05fa019a171c00d00122092170c00d0012201a169c00d09b10ace032899c812f030404b42a780ca265a14fcabd088a2b72121c1cb05a508a61b6861e83e7088c0df41f185f2007437441b78b922b042218aba823732ec08d801700d60e4c1a14189875619d20b6c6ab0c6101fe18a807e82d32bec3a9413d85ee0d6205dc3d3076d02ae2848962813f032412040999a3604d2032c22900ca26cc4d480991b8a271424583a913ba27040e38586813301944d489b3045225fc04f896d013202ac000800b0fd60cf45cf854b187e086c0eb88ef00e20eac05b87328157026403289b3135208a419e861c813301944d989a90452271404c80010b8d02660328099138626cc4bf89a9138a0ea404f896d0452122c4ee89c105c226ec2658483015623bc6ea816d019e21bc25e8367040d02ae1d482230046148a04fc0650132270c114809f0156002c0c287ea815701944d480991386027c5d8886f062200841148c31058610a44dd409f80ca02644e189a90452122c5d8886f062217f45b889ba813301944bf8229013e25b40ee80990016385204cc09900ca26cc1b689a90aea23bc2a780fb0d72055c30782e3188d027e03289a9013e0c440e0886e813f026403289b306da08a419e8c3a813301944d989a909be2712032c09900ca26946e289b9013e26dc0f78b9d00721bb466d409f934a1114187809f0072008c20f8716813f0c3c11e89b908922ee204cc06504523714245809903de2e7401c841f13ba2dcc38a40999b8a0264395867902d2090c2128bd70ec607ca04ccdc50156026401c841f013e2d0428e40999b8a08e40608479012e0e641e989dd076e0fc404c89ab138e37944e440ab9b8a0c1c18789af135a0db45ea89ab013200e420f8cb51696181c10d865b0e8e06aa04ccb9d18b22f0c5c481eb03121bba032c22900ca02644bd886b01562694435813d12d202ec1e841858776345c09a823718f904f64d2844510d60c6411485fd13622f8c32586c903e2057c15183bb1baa31a43f3803905f235d2055c97b0632269422285fd136202ac05d8b7112d102ee0ad8334815726e44db85f7053e00e405589688133019411480bb0cf204f4431818512f211145b985fd007225f461f84290fc2258404c876a830b25e4010844504861c7209ec6790452061409e82a7088a06dc61d83670566324c0008529077630bc4298d1712cd0ace161874912ce17140678074854f19e40c285fd027a0a9c1598099060a2dcc22c4305934e113429040998002142404c8d70856717f43a48b730072153c6ea8d16854f19e42fe83c90e92259c1538c3f1abe00e2153c3c90fca006413f413d8cf204f422289ad06da06dc61d413d830a19e4121813d0792180a121c001084a17a438182b7135a0a9c389413d827a19e42fe82430072007c3af4243877608fc6a185d30792269a09ec243095a0db44d687ef004204f2121c529049a1f5a0c2c24310d2111433c82b316e6061401c42b390d2111433c808502be0acc1dd85d30e990ace4348445034e0c12121c8690b4e21ca0c5c0850b8a345a05dc0650176218c4c285ab12f102ee0328679091608a412182b3031602ec0008321084a18e42f48b3b056e0aec15e82a706ce1c4c1d989668643000424585fd084a17a415b82a70e261d2205dc48b0bfa0c8431883c9134e02ec4b34321891617f41e48748831719e4245886910ea0ea44ee8871029e2e7c6178c87064205dc2fe818703163404436432183ee15a47368039099e392a159c2b3000214a42118540856719e415985fd06420f243f289a70ed6259a190c86910ea1ecc1d4801d03010ace12182b3060b21a43d982f90baa2dc443642b387921d7438e42438e5605a415980010846090a159c3c904872f5c0f9c36d135905a64d785a7139502ae37386c880cb01941148169134a1dec0f984a3176225a405583d10072090c1d18c68815703042a780ab04fa332a0f9c97b134a26dc0e0896903ba07cc01c802303ff1ae42a58c6883e707040ff89a482d301944d2830f1372110c4bd877b02d2128c5d8896903e600e420f82231a52336c12185f506ce16e43c541f39372110c21285e903e505a603289a512f617dc01c816903ff25a44db897b01f6) (ReplayFast.packedGroup 6 0x26241ad877909c6019422b81e5135a0db40ee8b1f1be230ec33e8607062e2bb432d8c0515d612bc0ac820083cb2624032852b00ca14944d5835b134e0b0c37841d38e22193431b848d06ce17420d2c31102160db461585e7164618f401c85850a9e055c19b41859b8a260a090c7ed0c561fba085c10b00a604844d28967135626bc0c28065173e053c2a581d7034a269c23d81d2834b26ac4d2898905861bb45aa418593120d6c03285290fca00645f6871d000e195c30785df069a316c0ef84e7057a269c1bc848e82430c440108185034a046c0908d8f0ab20d9c03a81d70a9625ca0e9cc8308a209641ed41a580420c4408d8d8f0a7a0f220c5c1e904b90616032898b1b6e17f438989b102d70bcc17c8c83029e1f9a090c9c90b9a26aa085c10b024205ac08d8065010626ac4bc847b06b6373c20f82a10e0e389c1ea843906c90486085816b02360c440108d8f130a27242ac8dcf06ce13fc37d8d3e823726542e68988821705ac08d806502160db40c2898901062d5415e81c308161064090418586da0a142ac899482d725ec4d2815f9b6e0c440108717023f373c20f411b935a04662e689ca8217042c4d5411795d6075c0d1410b936a0a144e4404780420c4402384170ad604342f284350879041e1888447137e0b0c06d8b330bc2055c57b8c2f0b961fc2081c55f133d014e0298dcf03da117408540bf8886111c54f4053817e00a413680648053041c02980bf0a32003445080291156079c000842280530034450826d0a32069c00688a5020600a401c4103861e11140d38103030a144a083c053001a041c510810700a6003450f8001017e09b45128117084628aa08bc0bf00a6003408382e1143e045c0c2824d1451045e222826d1449041e02980bf020e09b400681170146000453f8a71150a111c188820b0e260e6402082f3178e194c1178235025a31f208bc26d022e0c440008d8f001a156c54981d315e6161c54c4117801a29ec136800d14ea2f5c1b3836d0a6e29e2083c0bf00a6041c64480bf00a6041c0c280bf00a6041c0068001022e0c4408c8a7f088a053c6178b9f02ae086c1b887271501046605f8311029e30bc61f83bb190e057c01c82a307562cb41b381e500e9045e5388a7514f2164418c836d0bce30ec2dc83510056343c53b410780120034051810704da207a083c0090a5200342d3818b1045014e02981071122046405f826d112a223c0b58362820f09b408c811700a602fc0d28173020e233445c88c7061e13843df811b0d92055c19383351195046e46388c507ae0bcc2be814f1a65041e0b98107023e192c0eb871105ce2c1c59181ad043604cc1ff8cb2820f05cc31c87110b362c8c08d8e4b026e03b40868107025a110465941a58232045c02980bf034a22e44638445061e138423341a5822e02fc0298119034a161409b86390b3603b40868029196506962c2813702d6029410e81b306b619cc1d881d70586192c46788bb0b4e234a08cc053017e0464136884f112a069444d844306ba223a0d2c84f1122225444786c7088a040c0c58898823309b402980bf023200e40b9826b118e22e43ee81a5041509ae3888b230b720d7446185631c22054a0b9c46311b2110c45e4119822e014c05f803902e6231c45c844504d61444015850f046e0d4459588c50232192a135c44507c623220b9c26b02e6192c36482770a1e0466711811882e709ac288802b043608dc11883511b3e0a7c45d8173119d0a7e161846b0bbe16f4603819e84d709ac32581d7053e22fc10e8b72853f06cc1ad8d1507a509ae14f835d117609ac45f429f843a349c135c1b303be34542ef421d917e111446b4117817e014c08b88511142079c10e889e83cf09b4452416b9baa05aa029c26d00a5059e23a816c80a7014c05f86c703ce0cf46fc8dd504d6059c2b4426b860617f401085d31479059e6fc8dd50a9e30fc0b38dd705462f8c13541e780a602fc01c801f0d8e079c135801f15f617ac5b8829e84d730c41618a3d04d6293a14fc4d904d628ec3818a4283cf287c510869d144905ae6fc81e6822f3754248405384da045c05f8053003e37e401c8dd508b1014e2ab80070b3216ec68485df1a2206b414f816b08520b5c02983c915ae0b2c3854429800e177c2f5830308522aec0db8cad014a143c2888ab90d7a04b43644429800e17ac2148acd17ea398415e8cfd158510a600385eb063232b43818c31158e0b2e15e8cfc853f001c2f5829f0596014c1e48adc85972b2c2998cad15a610a4562429f89b6001c2f5851b053e302456e416b9bf2079c0a6816a822f02fc2c681170aae0b2c68481ad1bf2079c0a6851708aa330c64c41e783ce19ea165c0070bd616ac1658a708b5716441358c2b1521164653a870314f116362c68117803e020408b80388b1b155c2cc85bb1a2229dc1358a8e8b0f0d9c29b45839482111c52f456994b615a22bec14f0ded15a651f84431489148e1b385be8a4300743dc451d80321d2a08ec36d181204745fa451b8a922bc414f8ae48a03008418884f78752111c0c044db86320c4456544d9949228fc6158a5889630c3c38944ad8366158a252c13704361b3a226c137043619a214fc4570e3a111414f870315a10bde18886b0817f02fc43382f7134609b4159899909de265a20ec2bd027102fe05f8a2f111a))) (q (ReplayFast.packedGroup 6 0x340415e810d056e383406c428387c225d20bac17504e6013a127c3a9049d017e210805f034109de0b1863e824713ec13a8cee81e7048c07941cf888e33d20a8c3671991031e02e831f018d03ce0a881cf01e5072611f847906b1048e09181c884d70074135426d8c721c745c6801d01ed09ae01187d484cf06e4419424f875a03da079c2a302a203ca114c21508110886039840f002d08766ec80f6840f0c4433f4205804200743e242018f7a10fc07b41ff8c020a8a0f6c2f9185102b623c80c1012e02b41db83ef00e5079622284b08383008400e87c0837b020429041a58c622bb421285e90b7e125406d418b86b6185a07ec52501fa11cc20c832307ee12e20c2c301007505ae728806482cb0384239415f861e13da0acc00900362dd209ecdd7111d049e64283fd1a09047e086842a823b1f3c1ab411985c61502085c05309e904260298526820f142428341058e0a014a06ac08d12d100a60728028811b0704029407f801611f2036c00d01a900b610285388007000c435800310ca01b4016802b06a2219c032807f10e6310427283bd10d901fe001886500da00b401583510a1e014c43380650a4e1494690833f09fa1ecc11b823f196e126a036c06d000621c4432886700ca00b4439836d16aa0af4161828b10d901b6001887110ca219c032802d0a56149443682c316aa0d9c64a8b4d1b1613fc108825c805b000c43a802d00da01fa044c36d01f61bd2036c00310d2000c432806500a621841d4844716e6137c2128639109621cc57f85bd1b9e389443187b30c6a1cbc09080a906a201b40d681cb033a0a8c07084930436030c296828280ff000c433402d800621a40018875088e0ea4001886513ba21c2001c02d133200b40298965011200b40018997011a2674222807f130e002c2ec87e3187e239a03fc02d0112014c001808d133a265c2228315004201fa046c02d0112000c4cb8021130e041400587e307761cbc1d3855d03960d440be806711ce02841d58c630c1215e438c808c820b265c003860f00560d44305834d11ce0e640834003800626744cb89a3020a000425941058952265a001c9a3020a25dc4cb80210212261c00587e3088e0ea40018e5f11ce0bbc0548b9f0be6086c2db4109888e0ea401087750eee153400385af09ee17cc307831306120bbc2c783c706f6216412741059346157c5d781c70436373c4738987020a1cbc3f1800b08c10416115826f03c20a8a044c02d132e04144ce815b088a0c5404488e707562c241338367016e01ca044c02d011204144ce8997062a11140298021070901fe03f813d11cd04160828089005a37144bb898700161f8c1dd872f1b920e9c4d08293093630fc0f48375019a01c2082c02d132e00844cf898706b61a44394871c8113022401689a3088e0ea41f8899e8113265c016c053021600b44b48089134a0f4403280ab8a1e11ec228814f07360a2a044c969134a02240af897a811301944c589a51b6e0c442fe89b1011205ac2f14089862201942fe89b108f60af46818dcb136e0434084402d81560c44044802d0216014c082811f12e10416029802d0216022405580650a4a0c4401584fb06a20e6461d834d06ce181c60f8af104d2036a044c02d0216014c4b980ab0622008414283a9088e25c417885f50cee02244b089630bfa25ac2af81c70436369c66140898156111c188802107520bc42fc8053005a0a144b8820702ca0d9c1a883af11c2350404440ab80a600b44b3408980a602ac3ab8006805b042c0168089020a0464188811d023f0db4172411d9306046e11e8e0282330c4408c8b2f165a264c1b383c90fae387c2a5411987320eac01c8107847e33ba082c065021600b4044831103ce334c64a84cf169a07d42e2873c81130224082831102320a14597811f130904160448311020e132c2e689851b9e107c0828b2c820f0c442e68985132a26fc2fe8dc3020d022604485530231022608d85cd07921ab42a0402d821600b40f28065011226b41b681dd199e03ec6c685e90c1a198c6048229095e0c1c0968b62811301942928989023a1f9429480190a9206f40ac810d134e32fc0448c1e823b149439783bb074e133c0f484ba805b014c0938065030a020c4d789ad12f20db46e7802d196a181c578865b023906164d789ad06da077407d860f0cc60d3c25784e909da2c1a093c0650216014c0938083099625e46e7802d083e007c0c285290e5e0a242af4185820a16ba093c10b0d5a049a059c0b31a661a0a093c98900ca1f94294801917da001c3078159134e132c66781d7097a12ec1b3852d19360d2c15e8351197e049c65241598fca00645f688e906ce213403a4121845e32aa085c053021604844b4898b134a00840ac89b71b8a25ec0ee81fe82b325a403289a50a560f42090c10b00a604844b7896712c6061403283c902b202aa0c2c35512e105661dd872f074e0a4c110849a824306140f6810b02b204841b681a50ab21cdc4c0418582b2042c090818b030907b608581590242062c4ba89930e6e06920c5c0650a560194292841300ca26044ba855906ce2d346c5818a8243056418881ed0402042c1e4800b0242152c6178c3f06a508064c8862b132507b60ac8311021601940f38b2d06ce2d342e280ce83cf0e641d583451ad90566085815903cb37144bc41599356) (q (ReplayFast.packedGroup 6 0x118c2ae806b03a205840678135048a027c038405780421512023c47b1baa015c0238157026a04c463f8c2f046a150c09c40d182e2351c6798b83017a08d40c7827d0545011608880e90856055c31c85bd0b3601140ce812f0e69011622b811101d211fc21581db03b209ec19b8645000203ac00481570c6218b421285e90c7215bc0bd8045085e10cc23a8333058e11c41838d8f0e2e1c4c15d839d074a0dbc17f85ff0c3101160d9802d01a2035c20284c50cca16c40ae8311008900b6016817906fe0ae20bdc0e908fe115c088842b03b6076413d83370c8a000407586390b7a087c318862d1b0210943068793178a19bc328817b08660e0c2c78a6482f718c4316845702f210bc199847682f30e1c01640eb8c6218b46c086390b360a340bd8179085e10c40758ba9070e066426286650cd619b434286150bde0b14164832b065e1c4a162c4250bd20b141868d8f0e2e0cec15d430d861a0fa4314839d1869087e10f81b103390cee1d2836e866f044421581570c72166c19b427b822210ac0ab86390b3611fc0eb827b066f31bc612427b884a183400283e1150a09ec12280390dda18f213dc00500ea22ac291829e81d300141f08447063603a413d8a99066b046419a869684f7001419d88aa81d3111c0888005001a0cdc46680e904f50cde0068447000a0cdc45b833b80421db219bc00d0dd6111c00283c9045a237c46e87c70642053c24980b28637351c09b800507c20c6c19ac447029e046218dc11107c2383c07681d70b32155c011824500710bd63b78ba285d32abc2238a9c85ab33cc2268d46856b0c44597429f87c2261c0028a6e84f72aac2238a9a802b0f8400a89a4848f08ac119873c84870f844cd8005155d08966e780f68393111c5b94029844a06d45d88028836b016c4e6800d13ae27444e7822513a606d44ea81c90dd627620e4c9d7139a072404387f28393132c2418b9f029e30bc64381771ab2095c2cb82a2836b00341eb82c305e60be438587f317e621da0a2cb9f029e0fcc69684971c75016e06e89fd01ba05144f6822513c206d44fc800d0f061dfc271805b13fe06cc1ad8167039201f42c28113197907263fc89ff001a039419d803882cf2e7c0a7821b0b5a14fc2828e090b75016e28784cb02ce330c121805b0b0906d64f089fb13f20b0c0e489ff03660d6c710842d06ce16cc0da41c9858600ac1a8846b0bae176c5788b23195a0d3443e83990246215c0b6c4cf0485051606e89ed01ba0894236814513c200344fc8535035a06cc4ff8cc31b42145c1a8864d187a0d9c15e8c1f00ea340c65f827b170105164fd89e1001a0b0c59583510a6a06b40d989ff07be127c08684cc81bb0a7c06e89f113ca281c0068225028a283c1e482c3110617140e4816d120507260068297142600ac1a8846b164a318a0a2ca07001a08942e283c9110605140b6c23f048a07a43104145801a240c1d58167142605146bb829709860bcc30282bd0ffe164c3a740dd844a0a7c06e89df044a0a7c06e844509c605b44f7872106a20d6c180416d85e60be43fb8b9f1c02091a0b3c5c50996144424182431c790376251816701ca0c3c2228631084a2bc457f816d0072008c06e8c610e26278c3c28787140a0bd41618b2b05aa0ad20b6c445084a2bfc18780e5187e153c0e4810702ae0e6429a816d04160ba40d98475003a0bcc6ef880082cf11140728167000200740118535007206b40d98c3f063620020b3c445084a2bfc18780e50e261c5c179839902ce072401c80dd066e278a123c24713e50c9e2fe82d90ba9059e0a78c2f08a6055c0b3429f853e279450b83b5001a281c32f8b0b16e614d43ff835118a2240a14fc3b5053e109457f833513ee0ea437e887b064e277a19ac42515fe039406e8039066a27ac00680870a6a11944024335884a0c3c306863115e2108c1d48b0b184e000400e868106d214d415b83c703660d8214fc3b513de2834072842515fe34a401c89e3001a021c29a84650ff50896072808d044a273c4e889d713b6169c4e9422581ca023414f833513da11b44f08a0113f20db4006822513fe06cc1fd8b7e844b003450089f906da029401580f70a220d4411b8df11882089430789fb057a2bec43e834910ad0cf601589fe866b0394046829f088a27c4072808d053e111423689e5142a281c1b6800d0792220c19a8a1306b631b462082f9141e0e8c3ff4335801a2854503836d014a15d448143098036112214fc0e5011a0c244fa89e901ca023450a800d1402039421280870ec6200c443829f06a2282c5b98d4100710c26072808d0612281c072808d13de039404689e301ca023421285e90c62190419a8b9f185e086c0ab8b0713f20c3c2538468866b03940468335066f021c3fd4335811a27e2184c0e5011a0c244f889fd13ca2f8426f8b7306b6285c01c80a514250c26072808d084a2bfc18489ed13be0c9c43d8b2909de1cc41cc89f706b200e2193c00d084a177429a81ad036627cc19387f7029e2e7c10d8b070d7a075c12c850f048a38ea193c2f918521c84189c35106010c2631c85bd01ca2f841a8806b035a067410d8b9f020e14d2180c9f3005627da177c7f7003221ea173cb9f185e08ac07042e5815200e2171c3a9137d0b2e1f08994853f18e42cd8721187a0bcc15e874e8513001c2f5847b1a06) (ReplayFast.packedGroup 6 0x2a9207ec0a701d630bc245808d08da036c2b48131026e04d410d80bd002a14a43928d5b0eda075c2f48cc5170e066a02ccd0504ea1cf4094840909a60162075cd4702e233cc05380eb171236e41228c8f08023414201801681d733cc06d80a702e202f412080c904de01c2074c05d03c204fc00840db81ae0a7406c805d029e00d466b81bb0d89036606b82991b9e06ec28140d7827604d40b081a881a708c471e40ab822a34ec08240a787c2035c05580a7000a000c0b8854f01f9029e05580e90072036c075810901d200e407580d301b603f406c83ab014e003408582b513bd029e074803901b603ac07e80d90046034c053818913bd029e074803901b6371407580fd01b2034c08783ab0046036c27180a7173e086c0df802303120c4c30540a78b8a04bc099821b0a0606b4053412f8b8a04dc3b3850281d7036c001826912c6259c06a8d4719e617140a1814f046e0e9c08380eb052e25ba069c0db01d200e4069810993de27e450289e300460b5a069c0e901a603f66a385c50286053c1d38d97002e0d0c1c98c97182d034e06d80e90072034c06cc9ed13f604244f080d90586007c00685a081a7034c29280fd09f6143c0158511196e08c411b8b4d1c461cf207ec0fd02c617141d3812783d21172069c9f513d2034c443412583660b52087c9d513a2273c6bd887681d330fc06d854f02e237142c281371baa394c0748da3000605bc075810f13e6273c3c487f6821f37142c28dd50a9e05bc72980eb01b630fc09b81710006043c44288770f6a220443f81b3001203c42cc85dd03be21e2087cdc50b0a37542a7816f1ca603ac61f80db02e204dc001810f13b227544e98cb3139a04341618c54821f30fc06d854f02e237142c2813701d2368c001810f14121e243fd410f987e036c2a781711b8a161409b80e91b46000c08383c9078103ae287832d0396127462b834281d3000c4e887f90212002400c85570d1a16644ff865d065a04341a140db8306014a055c0ab01af035c6e280050051035e0328dfc81a700341e440ab815614ac6e2847b01a60b4406b825d00d604a411440d786ca0f5406b40d986a20d6c19e40d39b9638140e1812502520e5412e40c780ba03045e180c703420c7401b8bde814b0b0c06d85e10bce2bdc591834d05b60aaa03fc015005e00141f08065000605c42a78039014a149468283d1075601fa052c00507c2019400181710a9e00e41ae800507c201940018cf31a8e053c10d8b190fad00be00a83e1000a00bc271829f133202944cf89dd075600e461f86670fc5029600283e11332000c2e280d30a2218840b680a481a700ac1a883e1047e1df401c402f89c6034a00ac02f002a111422383e1000a0acc069c3e1000a000c6a38171053e053c2a787e30072266417c800b07561a2c2618854802b034c01783e1000a019400181710a9e00e40118d47029e005406c828b190a0af418387e71316002c67d40d987c226c200ac0050029034e01780d301b200141f08065000605c4679854f043600e41d5858b132614ac4c640d981a600bc00283e100ca000c0b88cf30a9e086c01c82f5075601fc4c940d381a600ba06bc515089d034e00283e100ca000c6a3817119e605340a7854f043608dc01c80230756162c03f87ef0fae08b417c89bd083a151a03fc1710a9e351c2928d570a5611cc2258307063e348459683b906ce10441e7802b097100be06b802f00fd027e6b78d5a812b189c1ed8c8280b3049c2978d04805f027c22383e1005e000c0758d4702e233cc005822d003a0be40a689bf0a8e341415e8275027100be04f80e9035a111c00681b3012a351c0b88cf3029e00bc424831b1086211430e81271a0a0d4413a8da10a5d00be04a8d47026e00f407481b1035e0034223822d003a0be42ab854d0a8e16646678567057a0afc07681db006200bc086810f01a601646e585730f5e0a3a04ac0e903660034097822d003a0be40dc8cf10aae15342a385f90b32159c15e82bf012a04dc0738c5301b1025600e84470cba00c408680d31b961ebc46a83110e360254175412f81d200340d68447025e33c42f585df19b20af40ae87c70792210a0aec00d185e055c34480d8825f111c01080230f8e05f442f40e9888e0f8407480010042008c00e82df01d604bc46a885f0f8e11ec6ea854b185e053c229845101c207741ed81291a02237a097cd47094a33ca075c0031af21fc2074c44707c203a40018d4719e6053c10d8119014d03a6006845e81670084059407f80fe035a059c01d116e35e4419407f87c2111c4d1800d013e02cc03f82ed00da0444557407f804201fc45b40b387c2111c4d1800d035a03a449b802301d620cc2a5814f0d72075c0598ab681d70f8422389a3001a06cc55a81ad03720d441f089a30eda1ae41748da1156d03a61f084471346027c03f88b7004201ac0be835104cd01fe6a38137029e01fc41940d7888e29bc04f844701ae008400e88ab1af2209206bc447013e035c1f0899515320114546844701d62a5c074828881d7111c1f089950d1a03a622383e10669035e0ee84470d720b2c004854b1049027e22284471566027c25b81dd01d2035c54940e9888a111c00e84dc81af11141f08447138a003404f86b9096d027e0db8445088e2a4c22283e1088e27140cb800d0dd618741e48ae706a2)))) (q (q (ReplayFast.packedGroup 6 0x373c01c80ef0046062412381e311bd030e05380bf07c200b404f8447000627ac006809f014e02fc2238a0d017e027c22380a713ee0f840168889079227aa04fc0bf013e03143fc83e1005a000c06189d1014e11b44f089f901be27fc1ad816681bf30bc5cf83211c7603840e5817c818b027c05f83e1005a21f400180c3001200644e880a714061544591857b0aae16ec2cc802513f20c2401c8091026604dc5908cb28123086c0ce819f035a075c033809100e1030e04f80bf0a3e027c05f80a708da1d0c05f809f014e11b4061887d018a037a077c1350212033a06fc0e5017e029c2368039003e2bd40d680df020a033a06fc0bf014e11b40828246818b027c05f80a708da30bc08482e6818704dc098813319ce0424123409f87c200b406180c5013e04cc09b813502ae2e7c29480df00062cf445d88370032155c57a85a5035a045a06fc3e100062cf451e409f818a030c1f0803f08ae00b400180f50262055c07787910f1a223c5168a3d188616942ce85e90b26189450f8111001a319c1618c2501be027c5e7837b078e10c418b830b0c52193c64840ef87c200b407780f5026208e4084c1e108b903d609b814f01ea08e41f0802d040214a4077800315ea06b4082c2990a0503d61f0814f0a520314061802d000603d451e40ef818a030c1f0802d000600fc0678247147a03bc0708c2f0a5203d609e876c81df0f8401680030186031401f80cf048e28f4516814d017a09640ab8c430b4a11542ee82f307da287a062c3e1007e029c06280cf01d6053412c862681d7038407d40cf826604d40a680e0818b0f8401f80a7053204a407d840909ae08541088095025a068c05383e1007e04a46e5840909ae304c15e80c3005a000c5218a2d143e160c5bf8a3a81870f840168003007e029c06780391baa031406180fb01c2304c094840909ae02540a785290d721622061c3e1019e00e40168003018600342948b9f185e086c0ab8a731886168c2dc84650339030e06283e1007e033c01c8dd5005a000c2a885570d1a1db45918ccf158a075c55c807100ea030c1b3873d059a0d2a062c3e1007e033c01c8dd5005a000c053800101d6006407a810503ae03146178108818b04140ee81d7014e0f8401f802d0006033c01c8dd5000203ac00c80f502ae04245cf814f01de2b1c0388075018a02441b9818481df0f8401c8111188616742c9846501dd042600c8001106e209c6ad85e900ea1c240404105814e0f8401f802d0006033c01c8dd5000203ac00c80f50a961c9441b40f581f6038460981290812135c04a8137029e20f434d883a81d70f8401f80cf0072375401680a701d622ec07a80fb80b204d207ac3e1005a03ac45d80a7118600fc06780391baa055c0708c130252230420481dd01f62c5c2608663095503ae1f0802d115a000400187251ab6075c2f4889f0dda2f3a067c3e1005a065c001803f014e01f407580cf0f7a007c5cf814f185e38ec456829904ae00ec1798277113e027c45d40cf81d60f840168003007e1ae4346876d019e22b445f88c1051222ea067c3e1007e03ac067847b005a155c66781d700061a3435c8551014e03d403681ad0332041456984151579041605380fd157e118456a40fd899636846618d0307ea12f416783dc81eb29dc531828914f103ae03e819707c2029c2948b9f1c76094c64540cf87c200b400180a70e4615443b6860f0af616e45648449157103260d68564817f03d40464057900a002c4f5404b903e0064452403f814e00fc22384451566029c016804b0ad2373c10e803f02e6015c1b3863b0bce2c8c31e85c880af029c0168173007e00842238445009615a40018075152607bc00684b7031206da01fc0a7009615a4046846d005a05cc02b8acf02b60c9405f8319007e1b6c5bd885302ee0af40c3801680af029c0258569005a05cc001844314ea0c9405f800d088629d405381b71b9e093c10e82a1003e19d40b486ff159a0d6c72c84da80970234053846d005a000c0cb80150096110c02b81450a52029c00a8a750aae1db434686b9199e2b0c5658acd03ae064c0db40578096110c04680a708da00540cb802d02e600640a28838807f015c00f8b9f029e0fcc01a80f701221a5401f86c280970234053846d002a00b40b98acf032e02fc0a2883f0a52155439d851c805b023405380db01d611b42458569002a00b40258ac9002a029c06785a50b76195c66786b703ae2b540db807100ea29ec0648dab032612ec56984c103662fea067c0a7036e029c00a8a7b001a18343d587ad019e152c6c6883f026e2de43388e110225033e53d81d703ba01d456a836703261954569404b814e15a400a84431586033c2f4804a819f029c22180150b4a16ec66786b703ae2b340db8a75048a064c10e824f03e62b2a025c0a70ad2005405f80cf021a110c07e81311b1a075c038804b002103f60a788390012155c00d80f701820882067c4430bba00540538a75036e00342ab80fd057a033c6108acc819f00546358839003603dc6ea80cf048903f600a8a75001a082462d846b159a2b2c1a8819307f2033a016c08d014e03ac23680db0ad2005405f848b022203f40ab8c430b4a16742f485930c4a041422187a914ea06dc00682c31cc2393c6128725086210cc0ed817f005904165678a7b0586116c15b40bf817e) (q (ReplayFast.packedGroup 6 0xfdc03b403b824200ec39780e103fd00ee090803b054601840a084968077033c05f8013046a04d407a81b5000500b600980cf017e00b4001803b036a00fe1dd872f074d00ee01680030026033c01f803b005100fe0168003007e083c108820d002e00440be806300d6019c21382d107b200cc1b28487009a013c07386e500f21a92027c69f00f21b32026c6a100f21b4a01fc29300ea01c45b786bf071a3504066403b83d20414686402d8026033c05f8cd718d600b472d819503d232340288037836a007e03289648027033c0098037003e00144bb806519e61cbc06980c5020200b46a88050803f01340b8801f005900de00980cf007600dc01f801f80ba013407a81e9020a007c68d84ba809b0174581804d009d00fe01b803b00260174067805f1a8e33cc0a5803e80bf1d140634037800a01cc01d8013006e31ac1cb8d50806f00ec04481f50026126c02e837500de335c027805f030e00dc0628d6c811300ec009807501120dcc028ccd700a231aa044c00500e7019401782a680a314941a08437097500ee00980cf0059007e065801e805b017405f8cd718d601cc1c78b6f06ee007e72280508027033c01d80690006004c00f802d146e292c52185cd14c100b600a802d145a28ec52284c717c2106c01c402d802a00841818a1d14560a14510401f911e2234448889b09be2262009c03b0162007c00988c0803f0054034800301120c0c00f802d007102c600a8003011200342128661014a00e2009c0150006022400681dd1632038c264821b035a0af40be8067002600cc0994089807601a405a80b11152228444e8089115502c600a80b50076000c01080b1034a29b205ac03b000629e4531889f14e202c40ee836d003e0b946be40b1802a13ca057c0bd026a09cc1514063819e02fc0318073015e1afc206820f0026018409540af817e31246c8801300d601846a5407380ea0cc403940638686005c205838f07263504674403b819e02fc01d829105260a540fa806303aa01d40388373050212ec265812b0685018e01d81f500c602fc01d8293052a02bc09580cf016202d424f40b1817e00ec1498295025607d46f98342815f00ec0fa80af0996330c6d080fd097a0fd424083dc815f00ec0fa806380d6019c6f98d12807702bc03180fb00c602bc03480b10546096c01d40b180c601a40f48105042601d425d843b08f636aa01dc0cf05320c84058825f04ba00ec1ea8365081613441b986270a6103ee64582a303d2041410c406380c604c40578155054607a408284bd07ea01c41b980cd01260d0a05ac391068502be03080af031a0042057c0630261027600a859e80c7018c03080b480c7018c0ab80690006033c1518121029632ac01c82a10436094c04e80af021603ba057c01500d2010435a800d0e4e357c029409d817e0a8c0a58cab04a6096404e8cc3072215c41a1409d854632ac12c82530939024e109817c80c704140f484bd06e601a4038812707ea018c07d80931749018e0ab806302160042031c063084202bc04e812d03fa00ea085c10d021300542154105842e135426983428203085c66b40fb876e2f441f784be81eb1a6466540f3826a02f4098826f047503be37186cb01ce1b42074c0150201033e6e780cf01d203d2067c0cf035606a40f586e1026503ae00a835c81bf005418140cf846608ac1518061028202d409840c5818a083c66b40c584de2da415182551ab102ce00a8b7280f7092403d40ab802a18c2015c01510fe1ce443e8879015621dc05988890056014c1ad887b17c2221c5ea81d30e2218cc212836b06d2220c31b85f305ba302c3ed824a80570054059888900560d4443f887910fa0314067812307320d3430485f31c4a089a067c0f3018b02cc444802b06a221fc43c887d02161872059c87d10f202cc43f887d015621dc43c80c506a20d6c029801507520b0438840c5802a21fc37c887c815721e443e887f0156014c6e28ba1111102ae43e811b01562222061c0150b0102ce3da887f1b46186a055c87f1cb2221c26f887a814f005421240a5814a005438885b9012204d40998157023e32ca052c3e1000601a4016409f802a0562042c0150a19014e4598053013e0214442409f914e00541f0800300d210940528897013e1f0c32f88be813f003445f8661005a216a029c09f00d222140558052813f237446d809f1191029646e88c9014a216c0e488be814b08e45d588db013f137c45f4095802a1d6a045c0150e5901a61f080050005011e00a871c807f05d4120402d815201a40be8351035a00b410d809d1c3a022a016c19d0d9e16ec09b85dd0b82194a00ac0a707c200b404f803f088e030c00a804714720f8400180b3012a090c0fb876c812b033c14c80fb0252102426b82150422025409681a2808f03bc6ea80a7013e111c0618015020a28ac062831107c200fc01680a50b06037c40a82f9183a2954023875501d5029604f8447014e0414061801514560f8452680ef1baa031401f855906b60d9c1b680a500ea298452a81e901d503be1f0802d0006029c04f8447018600540828a2b001a031401c80ef149904161f0803f005a033c6e780f5852603d2067c247019d03d60f08075039a01c2077c31100420eac57d860b0e1617e415240c58186027c00a844707c200fc0168003014e226c455800d119a) (ReplayFast.packedGroup 6 0xfac0fc82448127024c29d409980220f8404c8a791452264c6e782d3022d02660088099148620f40828dcf019d02661f080b30072373c00a8812812f0db42f4860d17ea0aec6f8834f07020cac1f283c317cd0236008811880db075c5c340698436009202dc01d00c5015e0718006806b2e3c23c809706ea02ea015c011102100a61fa84bb1cda026200fc011101d003e1278034800f0f84046800f0226007c00383e101e6000400e8021005600443f987f500b603847288cf302e21ff41178058800f001c1f080fa800f001c00780470046039c0a38038803f001c0e28dcf032e007c00780bd007237140e48056803f001c00f802900d2051c3fd40698016278a014c01f01aa00344f1401f801e011c00e8106800f007c4f1801f07c203540348007005101a600f81130152042a003c01f020e001c00f83e101aa274c0d9800d0226003c00e82f900ba01b4502401f80d202d400f800701ca043c089800f1a76046c48187cb11f20be40f2411b801e0eac089800f04161ffc26189e4821f003c00080230dd623e205ac0e500d2001c05a800311c2351c4b1800f0756130c08740b581ca34ec08d88f90f96002c05a411b801e0eac08981491a8e033401540e5801e039400e80f387c203ec02340e580d2001c079800f021e16145d0805680d3039407d80e5001e01a408bc0eb007101a6034800f00ae001c08981170a0200aa08bc00f075203940308117024a33cc05e82391399045e072805b0052373c05e411393be00443fb800b001e0be4089848713de030c57b82b106a230a41804115835a0d1a089c9ef001e001c00887f70316277a087c14f02921f7a085cdc500ad02f605e88f880b7016c00f410780221fea02bc00f0022201400e8057008d016e0cb805a820b0f84294410187c200e201ec03d000503fe1f0899881fb1d8c05340e1814e03842ab40f380221fd205ec9cd13be003c079802b017a03ee008810681e7003c4ef80f31b8a27aa063c3ab018d03ce01180f308462792079cd47029e041c07540b5808e039c007407586b601d2034c305047a01a407983e1000a25dc017c02f132d01a618280b507c200140b5806881eb288451d8a4705f2017205ac0111bf603d411e810701f61fec3ef800f036a39440158da3062202fc05a81e7100503ee007801d020e011a07ac30501e703cc1f0896481e7003c4ef800d047a06d461f85851ca21fdc09b82ef01fd03c600e80468153278c00780a715fe02a43fd829b11fe34a417b8a071af200aa054c0a715fe0be4275801d0152302c47f802b0a16281a077c3a901db021440440e78046369200ac0150ccd038e00a864481c3005419340dd802a197a069c0150551033e00a826c819b005410340cb802a2162063c01506f9031600a827e817f005412640bd802a0f2a05ac015030102c600a8c3c815f00542fe40a9802a34ba049c015098d024600a8e7281130054712407b802a138203cc0151bfd01de00a8c3480eb00546a94073802a1da2037c0151bd5018e00a8b7480c300544ee405f802a342a02ec0150ba9014600a8720809f0054393404d802a18d201fc0150e2100ee00a8632806f00541784035802a13c2012c015160d006600a8b18800f27cc4f38015000e284c012802b001e0c5400c89d90bfa284406e86c112dd001e50489f3002a003c012802b004200d400385eb0622140461583cb0302286c50c8905073216a201ac03513ce002c69d8800806b00540078025005600d450c824d13e500d600a8037100200d450d803f05260094015800f187e126c482836716120c444f9403792de002401a8a1b001e00940158021000e17ac01b81e7010a279a01bc0250056003c50c8c2b13e500d64b789f3002a003c1d4802500560c443a880111001009600a89e7004a2004333800e804b34ec4b780191af200a200cc9f30032241411e8a1b001e282426f8bad143100664f3800f141207246e28a1a801f27841f08967001e006401289ec801f27b4014801b001a003c6a38025001a003c0b88cf3017a00d44e880198032089201ac00d0022166c09b80f1035a16f40488502801f003c003402593f200544ff835b006a009409b800d17c21c74500800f1756078c1df8130806b27fc4e8803383660034016c0150a69009600a89ff001a27e41ad8c3d0c720af42cd868901d9006e00a86388033004403e81c70db2157a007c02b00321fe43c0800e802703dc00d8046802334ec007c013019e02fc01b80250022003c019801702fa35040e58393079e0d92012c013017e35e40158003002200b406780250aee00340198017057a00ec2328034807700544f789f9062217f41568a0505e6053c6414035801a106c15783b10bbe04dc2de8133043606742e189d08067003c0498010804b004400781fb005a0094354817d1a8202a410a84990d761c34387838b04a2395a008c00f05320a4c0168013019e02fc150868f048233cc09a845d002208343714011802600b400780cf035a019c0d682990eb20a4c12080bf0d1e0a84019826500221c3c10b820f093a1c34242848913b1003e00980cf017e00dc39780bf019e004c01d8037005a1a3c1508025009a052c05e8699026609c4001825704a61c3c01a86bb0dc603bc1e6800f0de61aa41c4820300f5013615180e1026a03cc057827502ca11bc19c8aef0646))) (q (q (ReplayFast.packedGroup 6 0xf840d388a50f7222ac017889e8043005400380030042006c00882e10d4d008600a8003001a242c0038005145600745118a1f00160ea406680ab004e222a00fc00700ae0114082400387c2007400688e500160f8400180d100c9007600a800d000e0f8400e80031316264c4ba898900fe26541d4800b00ca35342c5401d801a005400e801f0042222c0068015000e00145158a21143e0a1450e4021802a001c0068005143e002c00a800d14560154510401f800e032c00ec011001a29e4169800d01e2208a00ac0db001637140068015014e15b457f801d150a2d5c45082f7004203340808399189a02dc70d8048803b3714006800b014e183400a80db003a22ac00f85951151007e0058015003a036c1f08bad002204040d380ea803b371400680cd0b9a02fc0208bad1531005e006801110410056006801b01b6227c6e7810115f60044082400d87c2003400a8dcf0022040463480b31ae100566e2819707c20054001800b00ca021c00b801f0105005e1f08dc5175a107c0808011016602143f34015832e005400b8086802b005405385570022080200bc1e301ad00560038ce7177204dc0ab8095019203a2006c017002a002c0068a4914760c3c03d80111019003600380150016029c00d85e91676003436382b7092a0aea006c015000e007401280ab0036002c006801100f2202c3538a3d019e009e1228db903ae12d40a84025804a001c00a800b003a003400283e10d3a00fc01c827915e5009600a801d147e0374015401d87c201944bb4017802a0f8400b80650015005e008801d0016001c06f801b1676030c2c980a70bd2003401681ad00d60d440588051057a0ecc00b8367021a0aec61282d9004e20d200ec00d004a033c00e8006804b0094003801b1676029c3068031016212541a54031801a001c1a8835b107600b402b80cb035a20dc6d0883c804b001c1f080b3007200760528007000a004a00ac015003a00c400880430016003400380a70ec617a41f0805701660314019861d019600e41a8802d035a011c6798171043601b40124047838208146d080528087001c00a801d0062004400680430c26018a021c01d001a001c0028063002609aa018c015003a00c4008800701be02941004031802a0074003800d00ae00140088061106e004c067401d800e0f8400181710016007400885290fca00c4682801f1ca2149401c8765135900c61f08003134e033c5ec80ae803b001c1f080031a8e33cc12a800b02e201fc00e80110fce31a417c805d00b226c200ec00700fe0f840058011003e00c417c801d16da0b8c04240318fe21fa41d480e10002034a00fc3e1000633cc6a3825502e2016200ac3e1002a00440188978802b001c021800d00361a9c0238015003e01860038d4719e609540b8800500b1011e0218d4719e609540b88007000a016451e40438086223c06f80111bad010e005800d000e001401f80fd112100fe00a803f00221eda01fc0150b9a004440a4031802a1f82009c0c1015a004c038402f803a057a00cc03f16462c2c27c8d8f184e0f1c1f3832906f6173c2fd8cf9008d004e0eb806880170044049802f00160f843f1800d104e004c07e87ba8027002c413801910123714045400b8026002c00c83e1006225dc4cb823905f201d408140318032001c002803b0be600c45168099147100c66e78013800e00c40028287001600ec2f98089002500c600c83e112ee239c4cb8dc51bd20212017ca9b1052024c1f08c69003228bc00e82f9000e03fc0028aab07c213ac01d80910072159c1cc8e290142385c0184019800e006407f87a10f3e20a40028aab0076029c00d85f30bba166c54d82f90b9601ec044805107020f94195839d0b9e188c30885ef06be06cc021401980c2025c01780a70c1a003400c84a3104e1e743cd802d035a01ac1a8834b069a014405883c507420bec4754061812e00bc01d85f3014e00341d487631616022403083510f7620bc01f855d005a01bc0d6821b094204d409982631995025e003802f000a20cc00a8aa4805f001c1f08097005e268a04bc3e10fc607b44cb4019800e0f8404b807f0032000c3f189a305f207c400e8367039e36e42fa841511cd0066003809700fe003401d80a70be61d8c0548019116e02643dd40a9956e20c404cc3a901110066003803b0be6025c03f8019043602644198089015a098204cc0a70c1a025c613822306ce36e40804097800e0f8441381051546265c0028aa5014e00645f6821b044622b405680f68127298c1f0898700220e7c0788816810f001c03cc07907c2036c517897b14760044170880d144203d403d8087060e30dc524407987c2026403c809314c626243cb87950022041405380e3012d024e03c809907c2024c054805512ea0014515405589c6190c6f28307144a05c402a84728153371426f80c7020208e467985a71525024e03c801101b2287203cc01101320f8403c809306da02cc01c80a919e608e472884df002a2052054caf3002a373c40840938126022e045828701b203b2049c3e11b8a00144bb408b9b9e03bc51c407980f228b46e28dcf014e1834552828701ee054c03083511c562a8203cc10507c201e44bc80650fca371467989af04721c7c080407986da022c07c80050036029c03c85e9057a0aec183809301ee373c51e8b890692) (ReplayFast.packedGroup 4 0x4c00183ad0446006c053804d0afe16f4306819d022a0d3a009c0150026005c00882e0802f005400682828027000c00a800d01d6287a005c00d000e0f844c580030022027c40d40038022002c0068007000629c4051805b1035002e0058021000e000c002801d003e075c009804f0436040401a80170042003444f8011001a009200bc0070006001400680a707c2005c00c85cd011a1d8a00cc74111561cfc00881bd0031005e08080210006001c009804f0436007c0eb8005006a0072009c01f03ae001c0098003000a00344928a97002e014c5c7836714ee0ea45968307061e36145c440178026003400b80070006001454b850114ed005e0018009002d007e0108073000d004e00e80130996001c0108003000a007c01481d703d207d46c682fd03221584033401f803a04040088021001a034400f889f004b041404080c4803f003400881bd0016001c0108003000a0f84062808d0b9a069a009c00b0202004c00880210006007425183e1004a007c08e4025800600340538011003a015c40e8bed01a2228a009c011000e00840018005001a0f84053802502222a34543881d023a00bc5f68013113d009600380ab15e2042404e815703ae2e1c0038003001a00840558aed00220094619804b103e002406240258022001c0018005001a)) (q (ReplayFast.packedGroup 2 0x43b987710026002c053860d15fe006c2bf803d000601fc01183ab00be00dc31e8c63132a0ca41e383e706f6088c20380770136023a000c00b00260004003800301d600ec5a4801b0b7a001403e800d017229ec0268223095a158c00783511b3a29da000c009000e0014006800100222092000c0010016) (ReplayFast.packedGroup 0 0x800d07c22624006800707c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23756 : (runProg 6 (evenMask 217) (s23756,get4 s23756 0) p23756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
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
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h69 h74 h75 h85 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u4 := (R u68 Z141 68)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u76 := (R u75 (R u74 (R u68 Z593 68) 74) 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have good : Claims4 f s23756 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z6968,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1424 32),(R Z7610 u101 101),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2437 112),Z3679⟩,⟨⟨Z622,Z7101,Z622,Z622⟩,⟨(R u96 Z1608 96),(R (R Z7751 u98 98) u105 105),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u118 Z2878 118),Z3877⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7417,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u118 Z1966 118),(R (R Z3156 u117 117) u121 121),Z4633⟩,⟨⟨(R u32 Z1219 32),Z7519,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2253 48),Z3452,(R Z6418 u101 101)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6998 u98 98),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1478,(R (R Z7690 u98 98) u105 105),Z1478,Z1478⟩,(R u112 Z2487 112),Z3758⟩,⟨⟨Z671,(R (R Z7130 u98 98) u105 105),Z671,Z671⟩,⟨(R u96 Z1655 96),(R (R Z7773 u99 99) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2997 u114 114) u121 121),(R u97 (R Z4064 u76 76) 97)⟩,⟨⟨(R u68 Z1027 68),(R Z7447 u98 98),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R (R Z2024 u99 99) u101 101),Z3235,Z5167⟩,⟨⟨Z1281,(R Z7537 u99 99),Z1281,Z1281⟩,Z2307,Z3501,(R (R Z6575 u99 99) u105 105)⟩⟩,⟨⟨⟨Z308,(R Z7016 u105 105),Z308,Z308⟩,⟨Z1515,(R Z7709 u101 101),Z1515,Z1515⟩,(R Z2680 u114 114),Z3820⟩,⟨⟨(R u75 Z761 75),(R Z7150 u101 101),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1820,(R (R Z7802 u101 101) u105 105),Z1820,Z1820⟩,Z3052,Z4221⟩,⟨⟨(R u85 Z1124 85),(R Z7466 u101 101),(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2073 112),(R u112 (R u96 Z3309 96) 112),(R Z6131 u98 98)⟩,⟨⟨Z1340,Z7561,Z1340,Z1340⟩,Z2348,Z3575,Z6895⟩⟩,⟨⟨⟨(R u68 Z391 68),Z7082,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1559 96),Z7732,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2803,Z3856⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7398,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R Z7829 u105 105),Z1885,Z1885⟩,Z3104,(R u97 Z4440 97)⟩,⟨⟨(R u85 Z1177 85),Z7490,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2162 u10 10),Z3337,Z6334⟩,⟨⟨(R u75 Z1389 75),(R (R Z7589 u98 98) u101 101),(R u75 Z1389 75),(R u75 Z1389 75)⟩,Z2401,Z3642,Z6948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6983 u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1431 32),(R Z7615 u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2472 112),Z3701⟩,⟨⟨(R Z640 u9 9),Z7106,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1637 32),(R Z7756 u98 98),(R u32 Z1637 32),(R u32 Z1637 32)⟩,Z2959,(R u97 Z3894 97)⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7422,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1981,Z3181,(R u97 Z4668 97)⟩,⟨⟨(R u96 Z1235 96),(R (R Z7523 u98 98) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2260 48),Z3458,(R Z6498 u99 99)⟩⟩,⟨⟨⟨Z258,(R (R Z7002 u99 99) u105 105),Z258,Z258⟩,⟨(R Z1492 u21 21),(R Z7695 u98 98),(R Z1492 u21 21),(R Z1492 u21 21)⟩,Z2646,Z3762⟩,⟨⟨(R u74 Z702 74),(R Z7135 u98 98),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1730,(R (R Z7779 u99 99) u105 105),Z1730,Z1730⟩,(R (R Z3020 u51 51) u57 57),(R u97 (R Z4104 u76 76) 97)⟩,⟨⟨(R u68 Z1035 68),(R Z7452 u98 98),(R u68 Z1035 68),(R u68 Z1035 68)⟩,(R u48 Z2032 48),Z3252,Z5830⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z7542 u101 101),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2312,Z3510,(R Z6613 u101 101)⟩⟩,⟨⟨⟨(R Z326 u3 3),Z7035,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1531 32),(R Z7714 u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u118 Z2774 118),Z3825⟩,⟨⟨(R u75 Z767 75),(R Z7155 u105 105),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1840 u4 4),(R Z7807 u101 101),(R Z1840 u4 4),(R Z1840 u4 4)⟩,Z3078,Z4281⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),(R Z7471 u105 105),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R (R Z2105 u9 9) u33 33),Z3319,(R Z6141 u105 105)⟩,⟨⟨Z1348,Z7565,Z1348,Z1348⟩,(R u48 Z2360 48),Z3614,Z6932⟩⟩,⟨⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R Z7087 u101 101),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76)⟩,⟨(R u32 Z1576 32),(R (R Z7737 u98 98) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2813 u51 51),Z3861⟩,⟨⟨Z897,(R Z7403 u101 101),Z897,Z897⟩,⟨(R Z1892 u33 33),Z7851,(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z3119,Z4481⟩,⟨⟨(R u85 Z1186 85),(R Z7494 u105 105),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2191,Z3384,Z6346⟩,⟨⟨(R u75 Z1396 75),(R Z7595 u98 98),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u48 Z2409 48),Z3649,Z6953⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76),Z6988,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76)⟩,⟨(R u96 Z1446 96),Z7620,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2477 112),Z3708⟩,⟨⟨Z647,(R Z7121 u105 105),Z647,Z647⟩,⟨(R u96 Z1643 96),(R Z7764 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2970 u50 50) u57 57),(R u97 (R Z3976 u76 76) 97)⟩,⟨⟨Z993,(R Z7437 u105 105),Z993,Z993⟩,Z1990,Z3190,(R Z4733 u76 76)⟩,⟨⟨(R u96 Z1242 96),(R Z7528 u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2274 112),Z3467,(R Z6503 u101 101)⟩⟩,⟨⟨⟨Z272,(R Z7007 u99 99),Z272,Z272⟩,⟨(R u85 Z1501 85),(R Z7699 u99 99),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R (R Z2651 u50 50) u51 51),Z3767⟩,⟨⟨(R u74 Z714 74),(R Z7141 u99 99),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7791 u99 99),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,Z3031,(R u97 Z4148 97)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z7457 u99 99),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2044 48),Z3261,Z6046⟩,⟨⟨Z1312,(R Z7546 u105 105),Z1312,Z1312⟩,Z2319,Z3536,Z6886⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7072 u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),Z7720,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3832⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7160,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1864 68),(R Z7815 u101 101),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3086,(R u97 Z4352 97)⟩,⟨⟨(R u118 Z1134 118),Z7477,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2136,Z3323,Z6307⟩,⟨⟨(R u74 Z1352 74),(R Z7580 u101 101),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2376 112),Z3619,(R Z6937 u99 99)⟩⟩,⟨⟨⟨(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76),Z7092,(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76),(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76)⟩,⟨(R u96 Z1600 96),(R (R (R Z7741 u98 98) u101 101) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2836 u115 115) u117 117),Z3866⟩,⟨⟨(R Z908 u50 50),Z7408,(R Z908 u50 50),(R Z908 u50 50)⟩,(R Z1897 u33 33),(R Z3130 u57 57),(R u97 Z4564 97)⟩,⟨⟨(R u85 Z1190 85),Z7499,(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2214 u11 11),Z3395,(R Z6361 u98 98)⟩,⟨⟨(R u75 Z1403 75),(R Z7601 u99 99),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2429 112),Z3663,Z6958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),(R (R Z6993 u98 98) u101 101),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1463 u76 76),Z7630,(R Z1463 u76 76),(R Z1463 u76 76)⟩,(R u112 Z2481 112),Z3721⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z7126,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1648 96),(R Z7768 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2991,(R u97 Z4044 97)⟩,⟨⟨Z1022,Z7443,Z1022,Z1022⟩,Z1996,Z3207,(R Z4747 u76 76)⟩,⟨⟨Z1255,(R (R Z7532 u99 99) u105 105),Z1255,Z1255⟩,Z2295,Z3495,(R Z6559 u98 98)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7012 u101 101),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1509 85),(R Z7704 u99 99),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R (R Z2675 u114 114) u115 115),Z3774⟩,⟨⟨Z738,(R (R Z7145 u101 101) u105 105),Z738,Z738⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7797 u101 101) u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z3046 u115 115) u121 121),(R u97 Z4168 97)⟩,⟨⟨Z1107,(R (R Z7461 u101 101) u105 105),Z1107,Z1107⟩,(R u112 Z2064 112),(R u48 (R u32 Z3283 32) 48),Z6117⟩,⟨⟨Z1335,(R Z7551 u105 105),Z1335,Z1335⟩,(R (R Z2343 u101 101) u105 105),Z3559,(R Z6891 u98 98)⟩⟩,⟨⟨⟨(R Z378 u4 4),Z7078,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1549 96),Z7728,(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2789,Z3849⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7169,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1875,(R Z7820 u105 105),Z1875,Z1875⟩,Z3094,Z4389⟩,⟨⟨Z1154,Z7485,Z1154,Z1154⟩,Z2142,Z3327,(R Z6318 u101 101)⟩,⟨⟨Z1362,Z7585,Z1362,Z1362⟩,(R u112 Z2387 112),Z3635,Z6943⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),(R Z7097 u98 98),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1604 96),(R (R Z7746 u98 98) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2866 u54 54),Z3871⟩,⟨⟨Z936,(R Z7413 u98 98),Z936,Z936⟩,Z1931,Z3147,(R u97 Z4596 97)⟩,⟨⟨(R u32 Z1203 32),(R Z7514 u101 101),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2242,Z3445,(R Z6369 u101 101)⟩,⟨⟨Z1408,(R (R Z7605 u101 101) u105 105),Z1408,Z1408⟩,(R u112 Z2433 112),Z3670,(R Z6963 u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6969,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u32 Z1425 32),(R Z7611 u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2464 48),Z3684⟩,⟨⟨Z628,Z7103,Z628,Z628⟩,⟨Z1624,(R (R Z7752 u98 98) u105 105),Z1624,Z1624⟩,(R u118 Z2879 118),Z3878⟩,⟨⟨Z967,Z7419,Z967,Z967⟩,(R u118 Z1970 118),(R (R Z3157 u117 117) u121 121),(R u97 Z4644 97)⟩,⟨⟨(R u32 Z1221 32),Z7520,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2254 48),Z3454,(R Z6419 u101 101)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6999 u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1485,(R Z7691 u98 98),Z1485,Z1485⟩,(R u49 Z2501 49),Z3759⟩,⟨⟨(R Z694 u10 10),(R Z7131 u98 98),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),(R (R Z7774 u99 99) u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2999,(R u97 (R Z4068 u76 76) 97)⟩,⟨⟨(R u68 Z1029 68),(R Z7449 u98 98),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R (R Z2025 u99 99) u101 101),Z3236,Z5483⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7538 u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2308,Z3503,(R Z6579 u99 99)⟩⟩,⟨⟨⟨Z320,(R Z7021 u105 105),Z320,Z320⟩,⟨Z1519,(R Z7710 u101 101),Z1519,Z1519⟩,(R u49 Z2692 49),Z3821⟩,⟨⟨(R u75 Z762 75),(R Z7151 u101 101),(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1821,(R Z7804 u101 101),Z1821,Z1821⟩,Z3054,(R u97 Z4224 97)⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),(R Z7467 u101 101),(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u112 Z2074 112),(R u112 (R u96 Z3310 96) 112),(R Z6135 u99 99)⟩,⟨⟨(R u74 Z1341 74),Z7562,(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2349 48),Z3591,Z6898⟩⟩,⟨⟨⟨(R u68 Z392 68),Z7084,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1560 96),(R (R (R Z7733 u98 98) u99 99) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R Z2808 u51 51),Z3857⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7400,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1886,(R Z7830 u105 105),Z1886,Z1886⟩,Z3105,(R u97 Z4452 97)⟩,⟨⟨(R u85 Z1178 85),(R Z7491 u98 98),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u74 Z2178 74),Z3339,Z6338⟩,⟨⟨Z1390,(R (R Z7590 u98 98) u105 105),Z1390,Z1390⟩,(R u48 Z2402 48),Z3644,(R Z6950 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6984 u101 101),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1432 32),(R Z7616 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2473 112),Z3703⟩,⟨⟨(R Z641 u9 9),(R Z7118 u98 98),(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1638 32),(R Z7757 u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2962,(R u97 Z3902 97)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7434 u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1984,(R Z3182 u54 54),(R u97 Z4688 97)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7524 u98 98) u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2261 48),Z3460,(R Z6499 u99 99)⟩⟩,⟨⟨⟨Z261,(R Z7003 u99 99),Z261,Z261⟩,⟨(R u85 Z1497 85),(R Z7696 u98 98),(R u85 Z1497 85),(R u85 Z1497 85)⟩,Z2647,Z3763⟩,⟨⟨(R u74 Z703 74),(R Z7136 u98 98),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7781 u99 99) u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,(R (R Z3021 u51 51) u57 57),(R u97 (R Z4116 u76 76) 97)⟩,⟨⟨Z1037,(R (R Z7453 u99 99) u101 101),Z1037,Z1037⟩,(R u48 Z2035 48),Z3254,Z5831⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z7543 u101 101),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,Z2313,Z3530,(R Z6625 u101 101)⟩⟩,⟨⟨⟨Z334,Z7068,Z334,Z334⟩,⟨(R u32 Z1532 32),(R Z7716 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u118 Z2775 118),Z3829⟩,⟨⟨(R u75 Z768 75),(R Z7156 u105 105),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1843 u4 4),(R Z7812 u101 101),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z3080,(R u97 Z4296 97)⟩,⟨⟨(R u85 Z1129 85),(R Z7472 u105 105),(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3320,(R Z6143 u105 105)⟩,⟨⟨(R u74 Z1349 74),Z7566,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2361 48),Z3615,Z6933⟩⟩,⟨⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R Z7088 u105 105),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76)⟩,⟨(R u32 Z1577 32),(R (R Z7738 u98 98) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2821,Z3862⟩,⟨⟨(R Z905 u50 50),(R Z7404 u105 105),(R Z905 u50 50),(R Z905 u50 50)⟩,(R Z1893 u33 33),Z3120,(R u97 Z4496 97)⟩,⟨⟨(R u85 Z1187 85),Z7495,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2200,Z3385,Z6357⟩,⟨⟨(R u75 Z1398 75),(R Z7596 u98 98),(R u75 Z1398 75),(R u75 Z1398 75)⟩,(R u48 Z2410 48),Z3651,Z6955⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76),Z6990,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76)⟩,⟨(R u96 Z1450 96),Z7627,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2478 112),Z3710⟩,⟨⟨Z648,Z7122,Z648,Z648⟩,⟨(R u96 Z1644 96),(R Z7765 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2971 u50 50) u57 57),Z4017⟩,⟨⟨(R Z1015 u4 4),Z7438,(R Z1015 u4 4),(R Z1015 u4 4)⟩,Z1992,Z3191,(R Z4735 u76 76)⟩,⟨⟨(R u96 Z1245 96),(R Z7529 u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2279 112),Z3488,(R (R Z6533 u98 98) u99 99)⟩⟩,⟨⟨⟨Z287,(R Z7008 u99 99),Z287,Z287⟩,⟨(R u85 Z1503 85),(R Z7701 u99 99),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R (R Z2652 u50 50) u51 51),Z3769⟩,⟨⟨(R u74 Z715 74),(R Z7142 u99 99),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1770,(R Z7793 u99 99),Z1770,Z1770⟩,Z3032,(R u97 Z4152 97)⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7458 u99 99),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2047 48),Z3262,Z6048⟩,⟨⟨Z1316,(R Z7548 u105 105),Z1316,Z1316⟩,Z2331,Z3553,Z6887⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7073 u99 99),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),Z7721,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3842⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7161,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1865 u98 98) u99 99),(R Z7816 u101 101),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,Z3087,(R u97 Z4360 97)⟩,⟨⟨(R u118 Z1139 118),Z7478,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2138,Z3324,(R Z6310 u98 98)⟩,⟨⟨(R u74 Z1353 74),(R Z7581 u105 105),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2378 112),Z3620,(R Z6938 u101 101)⟩⟩,⟨⟨⟨(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76),Z7093,(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76),(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76)⟩,⟨(R u96 Z1601 96),(R (R Z7742 u98 98) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2839 u115 115) u117 117),Z3868⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7409,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1924,(R Z3131 u57 57),(R u97 Z4572 97)⟩,⟨⟨Z1193,Z7500,Z1193,Z1193⟩,(R u75 Z2225 75),Z3397,(R Z6363 u98 98)⟩,⟨⟨Z1404,(R Z7602 u99 99),Z1404,Z1404⟩,(R u112 Z2430 112),Z3665,Z6960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),(R (R Z6994 u98 98) u105 105),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1466,Z7631,Z1466,Z1466⟩,(R u112 Z2483 112),Z3724⟩,⟨⟨(R Z668 u69 69),Z7127,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1650 96),(R (R (R Z7769 u99 99) u101 101) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2993 u114 114) u121 121),(R u97 (R Z4052 u76 76) 97)⟩,⟨⟨(R u68 Z1023 68),(R (R Z7444 u98 98) u99 99),(R u68 Z1023 68),(R u68 Z1023 68)⟩,Z2001,Z3211,(R Z4748 u76 76)⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z7533 u99 99),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,Z2302,Z3496,(R (R Z6569 u99 99) u101 101)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7013 u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1510 85),(R (R Z7705 u101 101) u105 105),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R (R Z2676 u114 114) u115 115),Z3793⟩,⟨⟨Z739,(R Z7146 u101 101),Z739,Z739⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7799 u101 101) u105 105),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z3047 u115 115) u121 121),(R u97 Z4172 97)⟩,⟨⟨(R (R Z1117 u21 21) u54 54),(R Z7462 u101 101),(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3284 32) 48),Z6118⟩,⟨⟨(R u74 Z1336 74),Z7553,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R Z2344 u105 105),Z3560,(R Z6892 u99 99)⟩⟩,⟨⟨⟨(R Z379 u4 4),Z7079,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1556 96),Z7729,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2790,Z3852⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7170,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1879,(R Z7821 u105 105),Z1879,Z1879⟩,Z3100,(R u97 Z4392 97)⟩,⟨⟨Z1167,Z7486,Z1167,Z1167⟩,Z2144,Z3328,(R Z6319 u101 101)⟩,⟨⟨Z1371,Z7586,Z1371,Z1371⟩,(R u112 Z2388 112),Z3637,Z6944⟩⟩,⟨⟨⟨(R (R Z591 u4 4) u10 10),(R Z7098 u99 99),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1605 96),(R (R Z7747 u98 98) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 Z2867 118),Z3874⟩,⟨⟨Z941,(R Z7414 u99 99),Z941,Z941⟩,Z1937,(R (R Z3152 u117 117) u121 121),Z4625⟩,⟨⟨(R u32 Z1210 32),(R Z7515 u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2243 48),Z3446,(R Z6373 u105 105)⟩,⟨⟨Z1413,(R Z7606 u101 101),Z1413,Z1413⟩,(R u112 Z2434 112),Z3672,(R Z6964 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z6970,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1426 32),(R Z7612 u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2467 48),Z3697⟩,⟨⟨Z634,Z7104,Z634,Z634⟩,⟨(R u32 Z1632 32),(R (R Z7753 u98 98) u105 105),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2891,Z3880⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7420,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R (R Z1972 u98 98) u101 101),Z3158,Z4645⟩,⟨⟨(R u96 Z1229 96),Z7521,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2255 48),Z3455,(R Z6421 u105 105)⟩⟩,⟨⟨⟨Z247,(R Z7000 u98 98),Z247,Z247⟩,⟨(R Z1487 u21 21),(R Z7693 u98 98),(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3760⟩,⟨⟨Z695,(R Z7133 u98 98),Z695,Z695⟩,⟨Z1723,(R (R Z7775 u99 99) u101 101),Z1723,Z1723⟩,Z3009,(R u97 (R Z4072 u76 76) 97)⟩,⟨⟨(R u68 Z1031 68),(R Z7450 u98 98),(R u68 Z1031 68),(R u68 Z1031 68)⟩,(R (R Z2026 u99 99) u101 101),Z3248,Z5727⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R Z7539 u101 101) u105 105),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2309,Z3505,(R Z6587 u99 99)⟩⟩,⟨⟨⟨(R Z322 u3 3),Z7026,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1520 32),(R Z7711 u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u49 Z2693 49),Z3823⟩,⟨⟨(R u75 Z763 75),(R Z7152 u105 105),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1824,(R Z7805 u101 101),Z1824,Z1824⟩,Z3075,(R u97 Z4236 97)⟩,⟨⟨(R u85 Z1126 85),(R Z7468 u105 105),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2076 112),Z3317,(R Z6137 u101 101)⟩,⟨⟨Z1342,Z7563,Z1342,Z1342⟩,(R u48 Z2350 48),Z3593,Z6899⟩⟩,⟨⟨⟨Z403,(R Z7085 u98 98),Z403,Z403⟩,⟨(R u96 Z1561 96),(R (R (R Z7734 u98 98) u99 99) u105 105),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R Z2810 u51 51),Z3858⟩,⟨⟨Z883,(R Z7401 u98 98),Z883,Z883⟩,⟨Z1887,Z7849,Z1887,Z1887⟩,Z3109,(R u97 Z4460 97)⟩,⟨⟨Z1181,(R Z7492 u99 99),Z1181,Z1181⟩,(R (R Z2183 u98 98) u105 105),Z3372,Z6341⟩,⟨⟨(R u75 Z1394 75),(R Z7593 u98 98),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u48 Z2403 48),Z3645,(R Z6951 u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6985 u105 105),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1440 96),(R Z7617 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2474 112),Z3704⟩,⟨⟨(R Z643 u9 9),(R Z7119 u99 99),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1639 32),(R Z7758 u98 98),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2965,(R u97 Z3938 97)⟩,⟨⟨Z989,(R Z7435 u99 99),Z989,Z989⟩,Z1988,(R Z3184 u54 54),(R u97 Z4700 97)⟩,⟨⟨(R u96 Z1238 96),(R Z7525 u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2269 112),Z3462,(R Z6501 u101 101)⟩⟩,⟨⟨⟨Z262,(R Z7005 u99 99),Z262,Z262⟩,⟨Z1499,(R (R Z7697 u99 99) u101 101),Z1499,Z1499⟩,Z2648,Z3764⟩,⟨⟨(R u74 Z704 74),(R (R Z7137 u99 99) u101 101),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z7784 u99 99),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,(R (R Z3023 u51 51) u57 57),(R u97 Z4124 97)⟩,⟨⟨(R u85 Z1070 85),(R (R Z7454 u99 99) u105 105),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u48 Z2039 48),Z3255,Z6030⟩,⟨⟨Z1307,(R Z7544 u101 101),Z1307,Z1307⟩,Z2314,Z3531,(R Z6627 u101 101)⟩⟩,⟨⟨⟨Z346,Z7069,Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z7717 u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u118 Z2780 118),Z3830⟩,⟨⟨Z774,(R Z7157 u105 105),Z774,Z774⟩,⟨(R Z1844 u4 4),(R Z7813 u101 101),(R Z1844 u4 4),(R Z1844 u4 4)⟩,Z3081,(R u97 Z4304 97)⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),(R Z7473 u105 105),(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3321,Z6163⟩,⟨⟨(R u74 Z1350 74),(R Z7578 u98 98),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2364 48),Z3616,Z6935⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z7089,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),(R (R Z7739 u98 98) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2834 u115 115) u117 117),Z3863⟩,⟨⟨(R Z906 u50 50),Z7405,(R Z906 u50 50),(R Z906 u50 50)⟩,(R Z1894 u33 33),Z3121,Z4521⟩,⟨⟨(R u85 Z1188 85),Z7497,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2203,Z3388,Z6358⟩,⟨⟨(R u75 Z1400 75),(R (R Z7597 u99 99) u101 101),(R u75 Z1400 75),(R u75 Z1400 75)⟩,(R u48 Z2411 48),Z3654,Z6956⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z6991,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u96 Z1452 96),Z7628,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2479 112),Z3716⟩,⟨⟨Z660,Z7124,Z660,Z660⟩,⟨(R u96 Z1645 96),(R Z7766 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2984,(R u97 Z4020 97)⟩,⟨⟨(R u68 Z1018 68),Z7440,(R u68 Z1018 68),(R u68 Z1018 68)⟩,Z1993,(R u118 Z3192 118),(R Z4736 u76 76)⟩,⟨⟨(R u96 Z1247 96),(R Z7530 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2280 112),Z3489,(R (R Z6537 u98 98) u101 101)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7009 u101 101) u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u85 Z1506 85),(R Z7702 u99 99),(R u85 Z1506 85),(R u85 Z1506 85)⟩,Z2671,Z3771⟩,⟨⟨Z721,(R Z7143 u99 99),Z721,Z721⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7795 u99 99),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z3035,(R u97 Z4160 97)⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7459 u99 99),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2050 48),(R u48 (R u32 Z3274 32) 48),Z6058⟩,⟨⟨(R Z1330 u10 10),(R Z7549 u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2337,Z3555,Z6888⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7075 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),Z7722,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3847⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7162,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1873,(R Z7817 u101 101),Z1873,Z1873⟩,Z3088,(R u97 Z4364 97)⟩,⟨⟨(R u118 Z1141 118),Z7483,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2139,Z3325,(R Z6314 u99 99)⟩,⟨⟨Z1355,Z7582,Z1355,Z1355⟩,(R u112 Z2385 112),Z3632,(R Z6939 u105 105)⟩⟩,⟨⟨⟨(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76),Z7094,(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76),(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76)⟩,⟨(R u96 Z1602 96),(R (R Z7744 u98 98) u101 101),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2840,Z3869⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7410,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1925,Z3134,(R u97 Z4584 97)⟩,⟨⟨Z1194,(R Z7512 u98 98),Z1194,Z1194⟩,(R u75 Z2234 75),Z3433,(R Z6365 u99 99)⟩,⟨⟨(R u75 Z1405 75),(R Z7603 u99 99),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u112 Z2431 112),Z3666,(R Z6961 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z6995 u98 98),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1472,(R (R Z7688 u98 98) u99 99),Z1472,Z1472⟩,(R u112 Z2484 112),Z3735⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z7128 u98 98) u99 99),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),(R (R Z7770 u99 99) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2994 u114 114) u121 121),(R u97 (R Z4056 u76 76) 97)⟩,⟨⟨Z1024,(R (R Z7445 u98 98) u101 101),Z1024,Z1024⟩,Z2013,Z3222,(R Z4749 u76 76)⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z7535 u99 99),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,Z2303,Z3498,(R (R Z6571 u99 99) u101 101)⟩⟩,⟨⟨⟨Z300,(R Z7014 u101 101),Z300,Z300⟩,⟨Z1511,(R Z7706 u101 101),Z1511,Z1511⟩,(R (R Z2677 u114 114) u115 115),Z3794⟩,⟨⟨(R Z747 u11 11),(R Z7148 u101 101),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1818,(R (R Z7800 u101 101) u105 105),Z1818,Z1818⟩,(R (R Z3049 u115 115) u121 121),(R u97 Z4184 97)⟩,⟨⟨(R (R Z1119 u21 21) u54 54),(R Z7464 u101 101),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u112 Z2067 112),(R u112 (R u96 Z3300 96) 112),Z6126⟩,⟨⟨Z1337,Z7555,Z1337,Z1337⟩,(R (R Z2346 u101 101) u105 105),Z3561,(R Z6893 u101 101)⟩⟩,⟨⟨⟨(R u68 Z380 68),Z7080,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1557 96),Z7730,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2796,Z3854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7171,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1880,(R Z7827 u105 105),Z1880,Z1880⟩,Z3101,(R u97 Z4412 97)⟩,⟨⟨(R Z1172 u21 21),Z7487,(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2153,Z3333,(R Z6322 u105 105)⟩,⟨⟨Z1375,Z7587,Z1375,Z1375⟩,(R u112 Z2389 112),Z3639,Z6945⟩⟩,⟨⟨⟨Z618,(R Z7099 u101 101),Z618,Z618⟩,⟨(R u96 Z1606 96),(R (R Z7748 u98 98) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u118 Z2870 118),Z3875⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z7415 u101 101),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R Z1948 u54 54),(R (R Z3153 u117 117) u121 121),Z4629⟩,⟨⟨(R u32 Z1215 32),Z7516,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2247 48),Z3447,Z6406⟩,⟨⟨(R u32 Z1414 32),(R Z7608 u101 101),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2435 112),Z3674,Z6965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R Z6982 u98 98),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33),(R (R (R (R u1 Z18 1) u3 3) u9 9) u33 33)⟩,⟨(R u32 Z1430 32),(R Z7614 u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2471 48),Z3699⟩,⟨⟨Z638,Z7105,Z638,Z638⟩,⟨(R u32 Z1634 32),(R Z7755 u98 98),(R u32 Z1634 32),(R u32 Z1634 32)⟩,Z2946,Z3881⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z7421,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1977,(R Z3179 u54 54),(R u97 Z4656 97)⟩,⟨⟨(R u96 Z1232 96),(R (R Z7522 u98 98) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2259 48),Z3456,(R Z6423 u105 105)⟩⟩,⟨⟨⟨Z257,(R (R Z7001 u99 99) u101 101),Z257,Z257⟩,⟨(R Z1488 u21 21),(R Z7694 u98 98),(R Z1488 u21 21),(R Z1488 u21 21)⟩,Z2628,Z3761⟩,⟨⟨(R Z697 u10 10),(R Z7134 u98 98),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1725,(R (R Z7778 u99 99) u105 105),Z1725,Z1725⟩,Z3018,(R Z4077 u76 76)⟩,⟨⟨(R u68 Z1034 68),(R Z7451 u98 98),(R u68 Z1034 68),(R u68 Z1034 68)⟩,(R (R Z2029 u99 99) u101 101),Z3250,Z5791⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7540 u101 101),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,Z2310,Z3506,(R Z6605 u101 101)⟩⟩,⟨⟨⟨(R Z323 u3 3),Z7033,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1530 32),(R Z7712 u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u49 Z2698 49),Z3824⟩,⟨⟨Z765,(R Z7154 u105 105),Z765,Z765⟩,⟨Z1826,(R Z7806 u101 101),Z1826,Z1826⟩,Z3077,Z4269⟩,⟨⟨(R u85 Z1127 85),(R Z7470 u105 105),(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2084,Z3318,(R Z6139 u101 101)⟩,⟨⟨(R u74 Z1343 74),Z7564,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u48 Z2359 48),Z3613,Z6900⟩⟩,⟨⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R Z7086 u99 99),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76)⟩,⟨(R u32 Z1573 32),(R (R Z7735 u98 98) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R Z2812 u51 51),Z3860⟩,⟨⟨Z894,(R Z7402 u99 99),Z894,Z894⟩,⟨Z1891,Z7850,Z1891,Z1891⟩,Z3113,(R u97 Z4480 97)⟩,⟨⟨(R u85 Z1185 85),(R Z7493 u101 101),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2189,Z3375,Z6343⟩,⟨⟨Z1395,(R Z7594 u98 98),Z1395,Z1395⟩,(R u48 Z2406 48),Z3647,(R Z6952 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z6986,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1444 96),Z7619,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2476 112),Z3706⟩,⟨⟨(R Z644 u9 9),(R Z7120 u101 101),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1642 32),(R Z7763 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2967 u50 50) u57 57),(R u97 Z3954 97)⟩,⟨⟨Z990,(R Z7436 u101 101),Z990,Z990⟩,Z1989,(R u118 Z3189 118),(R u97 Z4704 97)⟩,⟨⟨(R u96 Z1241 96),(R Z7527 u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2273 112),Z3465,(R Z6502 u101 101)⟩⟩,⟨⟨⟨Z270,(R Z7006 u99 99),Z270,Z270⟩,⟨(R u85 Z1500 85),(R (R Z7698 u99 99) u105 105),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R (R Z2650 u50 50) u51 51),Z3765⟩,⟨⟨Z706,(R (R Z7138 u99 99) u105 105),Z706,Z706⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7786 u99 99),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,(R (R Z3025 u51 51) u57 57),(R u97 Z4132 97)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z7455 u99 99),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2041 48),Z3260,Z6042⟩,⟨⟨Z1309,(R Z7545 u101 101),Z1309,Z1309⟩,Z2315,Z3534,Z6671⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7071,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),Z7719,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3831⟩,⟨⟨Z777,Z7159,Z777,Z777⟩,⟨(R u68 Z1863 68),(R Z7814 u101 101),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3082,(R u97 Z4348 97)⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z7476,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3322,Z6305⟩,⟨⟨Z1351,(R Z7579 u99 99),Z1351,Z1351⟩,(R u112 Z2375 112),Z3618,(R Z6936 u98 98)⟩⟩,⟨⟨⟨(R u75 Z557 75),Z7091,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1599 96),(R (R Z7740 u98 98) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2835 u115 115) u117 117),Z3864⟩,⟨⟨(R Z907 u50 50),Z7407,(R Z907 u50 50),(R Z907 u50 50)⟩,(R Z1896 u33 33),(R Z3126 u57 57),(R u97 Z4536 97)⟩,⟨⟨(R u85 Z1189 85),Z7498,(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R Z2212 u11 11),Z3390,Z6359⟩,⟨⟨(R u75 Z1402 75),(R (R Z7598 u99 99) u105 105),(R u75 Z1402 75),(R u75 Z1402 75)⟩,(R u112 Z2428 112),Z3656,Z6957⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76),(R (R Z6992 u98 98) u99 99),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76)⟩,⟨(R u96 Z1457 96),Z7629,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2480 112),Z3719⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z7125,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1646 96),(R Z7767 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2985,(R u97 Z4028 97)⟩,⟨⟨(R u68 Z1021 68),Z7441,(R u68 Z1021 68),(R u68 Z1021 68)⟩,Z1995,(R u118 Z3202 118),(R Z4738 u76 76)⟩,⟨⟨Z1254,(R (R Z7531 u99 99) u101 101),Z1254,Z1254⟩,(R u112 Z2285 112),Z3493,(R (R Z6539 u98 98) u101 101)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7010 u101 101),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 Z1507 85),(R Z7703 u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,Z2674,Z3773⟩,⟨⟨Z724,(R Z7144 u99 99),Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7796 u99 99),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3044,(R u97 Z4164 97)⟩,⟨⟨Z1095,(R Z7460 u99 99),Z1095,Z1095⟩,(R u112 Z2061 112),(R u48 (R u32 Z3280 32) 48),Z6110⟩,⟨⟨(R Z1333 u10 10),(R Z7550 u105 105),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R (R Z2342 u101 101) u105 105),Z3557,Z6890⟩⟩,⟨⟨⟨Z353,Z7076,Z353,Z353⟩,⟨(R u96 Z1548 96),Z7727,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2787,Z3848⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7167,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1874,(R Z7819 u105 105),Z1874,Z1874⟩,Z3093,(R u97 Z4376 97)⟩,⟨⟨Z1148,Z7484,Z1148,Z1148⟩,Z2141,Z3326,(R Z6317 u101 101)⟩,⟨⟨Z1360,Z7584,Z1360,Z1360⟩,(R u112 Z2386 112),Z3633,Z6940⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7096,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1603 96),(R (R Z7745 u98 98) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2864 u54 54),Z3870⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z7412,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1929,Z3135,(R u97 Z4592 97)⟩,⟨⟨Z1199,(R Z7513 u99 99),Z1199,Z1199⟩,(R (R Z2236 u99 99) u105 105),Z3437,(R Z6367 u99 99)⟩,⟨⟨(R u75 Z1406 75),(R Z7604 u99 99),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u112 Z2432 112),Z3668,(R Z6962 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R Z6997 u98 98),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1473,(R (R Z7689 u98 98) u101 101),Z1473,Z1473⟩,(R u112 Z2485 112),Z3756⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7129 u98 98) u101 101),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),(R (R Z7772 u99 99) u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2996 u114 114) u121 121),(R u97 (R Z4060 u76 76) 97)⟩,⟨⟨(R u68 Z1025 68),(R (R Z7446 u98 98) u105 105),(R u68 Z1025 68),(R u68 Z1025 68)⟩,Z2023,Z3234,Z4878⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R Z7536 u99 99),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,Z2304,Z3500,(R (R Z6573 u99 99) u105 105)⟩⟩,⟨⟨⟨Z302,(R Z7015 u101 101),Z302,Z302⟩,⟨(R u85 Z1512 85),(R Z7708 u101 101),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R (R Z2678 u114 114) u115 115),Z3799⟩,⟨⟨(R Z749 u11 11),(R Z7149 u101 101),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1819,(R (R Z7801 u101 101) u105 105),Z1819,Z1819⟩,(R (R Z3051 u115 115) u121 121),(R u97 Z4212 97)⟩,⟨⟨(R u85 Z1122 85),(R Z7465 u101 101),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2070 112),(R u112 (R u96 Z3306 96) 112),(R Z6129 u98 98)⟩,⟨⟨(R u74 Z1339 74),Z7556,(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R (R Z2347 u101 101) u105 105),Z3566,(R Z6894 u105 105)⟩⟩,⟨⟨⟨(R u68 Z386 68),Z7081,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u96 Z1558 96),Z7731,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2801,Z3855⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7172,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1881,(R Z7828 u105 105),Z1881,Z1881⟩,Z3103,(R u97 Z4420 97)⟩,⟨⟨(R u85 Z1175 85),Z7488,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2159 u10 10),Z3335,(R Z6324 u105 105)⟩,⟨⟨(R Z1381 u11 11),(R (R Z7588 u98 98) u99 99),(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u112 Z2390 112),Z3641,Z6946⟩⟩,⟨⟨⟨Z621,(R Z7100 u105 105),Z621,Z621⟩,⟨(R u96 Z1607 96),(R (R Z7750 u98 98) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2872,Z3876⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z7416 u105 105),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R Z1950 u54 54),(R Z3155 u117 117),(R u97 Z4632 97)⟩,⟨⟨(R u32 Z1216 32),Z7518,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2248 48),Z3449,(R Z6417 u101 101)⟩,⟨⟨(R u32 Z1420 32),(R Z7609 u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2436 112),Z3675,Z6967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23756 ok23756)
