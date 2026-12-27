import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s40821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 7453376399873705295892) (lf 57349)) (node (lf 1368103) (lf 8043600154838469885976) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 9371873831031705026614) (lf 1548473) (lf 1548473)) (node (lf 729169) (lf 1126008769299300422) (lf 729169) (lf 729169))) (node (node (lf 5033271307) (lf 3408225) (lf 1125990074984235044) (lf 5033271307)) (node (lf 103915460059301) (lf 8043600157037493141532) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 9076464691784659927048) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198697607) (lf 7895909104260166680592) (lf 1098987168515031110) (lf 113811198697607)) (node (lf 16308986037) (lf 9297942731852075089960) (lf 16308986037) (lf 16308986037)) (node (lf 1522266157846528083) (lf 666609719321985036) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775538359) (lf 6272559594774731063308) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3825410069) (lf 7895909108658213191704) (lf 3825410069) (lf 3825410069)) (node (lf 12685107371) (lf 7600977387255553949740) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 1107974028952256532) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 6125057700878335901710) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1006706695) (lf 3440941) (lf 9224317874148572020756) (lf 1006706695)) (node (lf 1035923583082487942) (lf 7600977376260437671960) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1736908) (lf 9298059835337991585850) (lf 1736908) (lf 1736908)) (node (lf 9445732885817342951584) (lf 1098993768604794962) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 24740152582149) (lf 3482023) (lf 9002920926362240368678) (lf 24740152582149)) (node (lf 25841409253391) (lf 6641584558137745408030) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104534087) (lf 9298239996915272777818) (lf 52232104534087) (lf 52232104534087)) (node (lf 9372026984762365821102) (lf 8781397851398063046664) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 79724190736521) (lf 9371702673355143708688) (lf 9003083075740035301450) (lf 79724190736521)) (node (lf 16443187381) (lf 9150404808059149271080) (lf 16443187381) (lf 16443187381)) (node (lf 12544200349672429731860) (lf 1157555955514064908) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528306077785) (lf 9002749775282748817420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698143883) (lf 8043492068447412797464) (lf 14698143883) (lf 14698143883)) (node (lf 4094124061) (lf 7600959373956556062766) (lf 4094124061) (lf 4094124061)) (node (lf 14967070923) (lf 1098968479837356068) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 7748398200965493506062) (lf 3162371) (lf 3162371)))) (node (node (node (lf 891803995215036551) (lf 3227975) (lf 9002758795676143108132) (lf 891803995215036551)) (node (lf 101716168319113) (lf 9372026936926361485336) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575865450695) (lf 9298276008120105762874) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584161865) (lf 1157562559697469558) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552868493) (lf 3219847) (lf 9002902914162754109482) (lf 112711552868493)) (node (lf 131404458746027) (lf 7600842271570151194654) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 725156514947497992) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 9076689871766028861448) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 9371729694952907980816) (lf 1126034055449444456) (lf 46731190542357)) (node (lf 65425170161703) (lf 8855337967672552390696) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401683) (lf 1157533965415399438) (lf 5973401683) (lf 5973401683)) (node (lf 1702429936633724986) (lf 7453376395475658784780) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14832345237) (lf 8855193843688383250456) (lf 14832345237) (lf 14832345237)) (node (lf 16980091053) (lf 8855401021365870575662) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1157555957258895398) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 1098956382189453326) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454791) (lf 3391821) (lf 9076689887159191650340) (lf 92918464454791)) (node (lf 129205167055019) (lf 7379454319987958022172) (lf 129205167055019) (lf 129205167055019)) (node (lf 972891882211819656) (lf 9298276015816687157320) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846250187) (lf 6124958618387998687240) (lf 16846250187) (lf 16846250187))) (node (node (lf 43433863667727) (lf 5829855753602429288464) (lf 1125993373519118378) (lf 43433863667727)) (node (lf 7583703085) (lf 9298086841542593069086) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 1157536164036034568) (lf 5436448785) (lf 5436448785)) (node (lf 139104933028021) (lf 1125974681821446152) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087519273109) (lf 9298086833846011674640) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825541145) (lf 9371909852132142661672) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068102) (lf 747686058761961492) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658288700) (lf 9076743917160580661260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319071) (lf 7822203197156533583896) (lf 1319071) (lf 1319071)) (node (lf 12819292319) (lf 8855364995867386429492) (lf 12819292319) (lf 12819292319)) (node (lf 8523604047) (lf 1157559256062263338) (lf 8523604047) (lf 8523604047)) (node (lf 3522833) (lf 6272640663966070390804) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 9002902902068126203924) (lf 155655)) (node (lf 1324087979945549830) (lf 7379535382582227583000) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1515697) (lf 9150548930943806783542) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 111061479784522) (lf 1827025) (lf 1827025))) (node (node (lf 9597722763) (lf 3514795) (lf 9076897052742051069988) (lf 9597722763)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738507) (lf 9372081009808703979598) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740299874350) (lf 7305649318299359805448) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842263877932630150) (lf 6346391609265000529936) (lf 9224444002425929318470) (lf 7600842263877932630150)) (node (lf 16241836212) (lf 7600869298665473605672) (lf 16241836212) (lf 16241836212)) (node (lf 1522266157846519826) (lf 747686058225090572) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 135805995245751) (lf 666609717644263436) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828750302635262088) (lf 9371648634557661675544) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16845873339) (lf 9372026947921477763116) (lf 16845873339) (lf 16845873339)) (node (lf 16711884953) (lf 1157516374705487908) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 7748371179367729233934) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 122887) (lf 3424565) (lf 1125981278891212820) (lf 122887)) (node (lf 22542605918217) (lf 7896134288639582126104) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664488512367419398) (lf 8855364999165921312826) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16242262246) (lf 1157562557281550418) (lf 16242262246) (lf 16242262246))) (node (node (lf 42334217707533) (lf 3228023) (lf 9002956955159259398182) (lf 42334217707533)) (node (lf 61026049810447) (lf 7600815249972386922526) (lf 61026049810447) (lf 61026049810447)) (node (lf 61029271330887) (lf 9372081016405773746266) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577380161132323209264) (lf 7453250292487068925960) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 6493974569610265067656) (lf 7600833256674315042832) (lf 1071972167417921618) (lf 6493974569610265067656)) (node (lf 12148056213) (lf 7822257249148155150376) (lf 12148056213) (lf 12148056213)) (node (lf 14832804051) (lf 1157560353560641548) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955257345633878072) (lf 7453232280287582666764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 119857371906186) (lf 9371657641756916432920) (lf 119857371906186) (lf 119857371906186)) (node (lf 8389107765) (lf 9150485876150976970798) (lf 8389107765) (lf 8389107765)) (node (lf 16846119115) (lf 1157562554194542628) (lf 16846119115) (lf 16846119115)) (node (lf 3227907) (lf 9002902898769591320590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133315338245) (lf 3375433) (lf 7453250307880231714852) (lf 40133315338245)) (node (lf 828755251310133384) (lf 6346391615862070296604) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575865442438) (lf 9298086864632337252424) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047028777) (lf 6124949611188743929864) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 3375485) (lf 909820590197129258) (lf 918828891648401546)) (node (lf 131403384938639) (lf 9371729702649489375262) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 725160912994074632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990867) (lf 8781559980984648679432) (lf 1990867) (lf 1990867))) (node (node (lf 46731190509573) (lf 7896026197850478526480) (lf 46731190509573) (lf 46731190509573)) (node (lf 16577405111) (lf 9371864816135868874792) (lf 16577405111) (lf 16577405111)) (node (lf 5839151175) (lf 88520216346638) (lf 5839151175) (lf 5839151175)) (node (lf 140204578857147) (lf 9002902897670079692812) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1302559) (lf 6420241640352802766872) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 9371927869829187059758) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 1125991177113255974) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 9076897040647423164430) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261111943) (lf 3457359) (lf 8781559996377811468324) (lf 110512261111943)) (node (lf 1053944578930204810) (lf 9297915703657241051164) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12175256455500821782538) (lf 9371900864724097204300) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16980517069) (lf 639585920856735752) (lf 16980517069) (lf 16980517069))) (node (node (lf 87420906365067) (lf 6715299469142098378768) (lf 9224480015829785559082) (lf 87420906365067)) (node (lf 11879702701) (lf 9372062969021915398174) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 141296371826696) (lf 14027448525) (lf 14027448525)) (node (lf 1135043461982863540) (lf 9224470989938833129480) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 3691241497) (lf 9372026932528314974224) (lf 3691241497) (lf 3691241497)) (node (lf 12416639145) (lf 9298239969427482083368) (lf 12416639145) (lf 12416639145)) (node (lf 5973401685) (lf 891801246838079508) (lf 5973401685) (lf 5973401685)) (node (lf 16980599005) (lf 1125976880844701708) (lf 16980599005) (lf 16980599005))) (node (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 9372026952319524274228) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 1157562554597195818) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 8781397857995132813332) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1130630) (lf 3260711) (lf 909808495569223700) (lf 1130630)) (node (lf 127005338443943) (lf 7600959361861928157208) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105521) (lf 9372026953419035902006) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 1157559258209747018) (lf 1810641) (lf 1810641))) (node (node (lf 1171595) (lf 3260783) (lf 7453250308979743342630) (lf 1171595)) (node (lf 12684992677) (lf 7896134290838605381660) (lf 12684992677) (lf 12684992677)) (node (lf 1712333) (lf 9298140915524447191126) (lf 1712333) (lf 1712333)) (node (lf 132507191861423) (lf 8781388844198808289288) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 7379409277394614468624) (lf 945866979402203210) (lf 1187857)) (node (lf 64325524299813) (lf 9150395800859894513704) (lf 64325524299813) (lf 64325524299813)) (node (lf 119861130461395) (lf 1157533965281181708) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372063017957968363734) (lf 9224038646573628030988) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7969822190145161560200) (lf 6641539518842936737816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845889723) (lf 9371756733043346669614) (lf 16845889723) (lf 16845889723)) (node (lf 12765696389844770185298) (lf 1157533966891794468) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1056895) (lf 9076536752677232869390) (lf 1056895) (lf 1056895)))) (node (node (node (lf 581639) (lf 3375425) (lf 9224470996535902896148) (lf 581639)) (node (lf 57727112241161) (lf 9371873814539030609944) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393167559) (lf 9150548933142830039098) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577847527) (lf 141303753916520) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3342711) (lf 1125991174495862822) (lf 81000834017453136196747268)) (node (lf 97318524510351) (lf 8855193846986918133790) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967755) (lf 9372081032898448162936) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 9002776794681489833992) (lf 16175194321) (lf 16175194321))) (node (node (lf 7674638256168252833928) (lf 9371720687753653223440) (lf 9003083080138081812562) (lf 7674638256168252833928)) (node (lf 134702591025317) (lf 9150422822457658785832) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 1157506477624295438) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153058410180837560) (lf 9002758782482003574796) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1286173) (lf 6715371531134182948888) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 7896134300734210031662) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1157533967026012198) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 9002920913168100835342) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3490121) (lf 9002776810074652622884) (lf 40133852274697)) (node (lf 32438747504683) (lf 7600770212876601507868) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 9298122893429356281928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 7748263089678137262088) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 3473789) (lf 9224281857446180896810) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 9371765731446508404766) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1157516372826439688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 945830695518486536) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339658901) (lf 9371846788543219826704) (lf 99516339658901) (lf 99516339658901)) (node (lf 16577388711) (lf 9150512894450206359592) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 1098966829294845966) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034555501134042) (lf 909804097522712588) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14966579343) (lf 7895981166252251250712) (lf 14966579343) (lf 14966579343)) (node (lf 4228243487) (lf 9372062977818008420398) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 909820594022334506) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 7305649324896429572116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 756688309946753158) (lf 3277139) (lf 945846088681275428) (lf 756688309946753158)) (node (lf 33538124898341) (lf 7895981168451274506268) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 8043744299713359953998) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573144236) (lf 6124985639985762959368) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 96216999387271) (lf 7895891089861657165840) (lf 9002920943954426413126) (lf 96216999387271)) (node (lf 11879686313) (lf 6641611585233067819048) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 1157559253780561928) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 6272532573176966791180) (lf 2023543) (lf 2023543))) (node (node (lf 5838725139) (lf 6198808653873847435288) (lf 5838725139) (lf 5838725139)) (node (lf 12416622745) (lf 9372080988917983051816) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 945844442366623764) (lf 5973385241) (lf 5973385241)) (node (lf 69827243729007) (lf 6051198666989325418510) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3557072901) (lf 7600869289869380583448) (lf 3557072901) (lf 3557072901)) (node (lf 499745) (lf 7896107283534492270646) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 1157540566243360838) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 7305676346494193844244) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1409392645) (lf 3244331) (lf 945837292588253204) (lf 1409392645)) (node (lf 100617059360903) (lf 8855337958876459368472) (lf 100617059360903) (lf 100617059360903)) (node (lf 14228750536) (lf 7896107285733515526202) (lf 14228750536) (lf 14228750536)) (node (lf 2105561) (lf 115459526295634) (lf 2105561) (lf 2105561))) (node (node (lf 1663115) (lf 3375473) (lf 7453376409769309945894) (lf 1663115)) (node (lf 1433647) (lf 9372062967922403770396) (lf 1433647) (lf 1433647)) (node (lf 1679501) (lf 9298276023513268551766) (lf 1679501) (lf 1679501)) (node (lf 140203773255855) (lf 6272640657369000624136) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 44531361882121) (lf 8043492064049366286352) (lf 9224317903835385970762) (lf 44531361882121)) (node (lf 11363716799950764670996) (lf 7822239234749645635624) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1744981) (lf 1157540562351046668) (lf 1744981) (lf 1744981)) (node (lf 9372063017957162926262) (lf 7453223273088327909388) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12550643851) (lf 7526983234382605828120) (lf 12550643851) (lf 12550643851)) (node (lf 16845856939) (lf 9371765740242601426990) (lf 16845856939) (lf 16845856939)) (node (lf 14832853195) (lf 1157540563961659428) (lf 14832853195) (lf 14832853195)) (node (lf 2105599) (lf 747675610448707598) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 7453232293481722200100) (lf 13355786375)) (node (lf 92919941079177) (lf 9371909843336049639448) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 9150566947541339553850) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1157560360137310318) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 3449251) (lf 7453376411968333201450) (lf 112710479093899)) (node (lf 105015105904807) (lf 7600833264370896437278) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717255) (lf 108862456733766) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 7748524298456525225992) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 7600842263873569800208) (lf 1099009158747635816) (lf 1220629)) (node (lf 9002857885867424645268) (lf 7600959370658021179432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803989) (lf 1157516373229092878) (lf 14832803989) (lf 14832803989)) (node (lf 68727731871803) (lf 7453250294686092181516) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10478164998020239958036) (lf 7600815246673852039192) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12685058221) (lf 9298086850338686091310) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1157540564095877158) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 9002956941965119864846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 7748524313849688014884) (lf 79791760533807327459983364)) (node (lf 1342104577880973322) (lf 6346436651858344083484) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13490512009) (lf 9298140907827865796680) (lf 13490512009) (lf 13490512009)) (node (lf 1925291) (lf 9076428662987640897544) (lf 1925291) (lf 1925291))) (node (node (lf 43432789794827) (lf 3383707) (lf 9076743933653255077930) (lf 43432789794827)) (node (lf 3288719377) (lf 7896134291938117009438) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 1157533965012746248) (lf 7583965263) (lf 7583965263)) (node (lf 136905641320629) (lf 9224317867551502254088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 98966516727957) (lf 9371864802941729341456) (lf 98966516727957) (lf 98966516727957)) (node (lf 3825655861) (lf 8043744278822639026216) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1125988427059118094) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 9224281840953506480140) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270367) (lf 6862972505321892069400) (lf 270367) (lf 270367)) (node (lf 12819325103) (lf 7896107282434980642868) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 93469293740074) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 8781388850795878055956) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900812294652559497) (lf 3424597) (lf 9224317882944665042980) (lf 900812294652559497)) (node (lf 11068316686594672459788) (lf 7600842270470639566876) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 981897982156300426) (lf 9371909873022863589454) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 7748299118475156291592) (lf 1957999) (lf 1957999))) (node (node (lf 113811198713999) (lf 6420169578360718196752) (lf 8781596043866528170054) (lf 113811198713999)) (node (lf 16174686377) (lf 7895990182247599030312) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 1157562552315494408) (lf 14027399313) (lf 14027399313)) (node (lf 69826975031351) (lf 639588119879991308) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777044238889271302) (lf 6862891440528599253016) (lf 10256777044238889271302) (lf 10256777044238889271302)) (node (lf 16711622809) (lf 7379535393577343860780) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 1071945231933227028) (lf 14564384969) (lf 14564384969)) (node (lf 140204578889967) (lf 666610817155891214) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 98967590600869) (lf 7527091320773662916632) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 17114587295) (lf 1157555959406379078) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 8781415872393642328084) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 7748524305053594992660) (lf 90117)) (node (lf 30239724216359) (lf 9150404799263056248856) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548465) (lf 9371900852629469298742) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 1157562556476244038) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 2885804043) (lf 3440993) (lf 9003083054849314373668) (lf 2885804043)) (node (lf 95119232770189) (lf 9371765730346996776988) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493458444) (lf 9298239990318203011150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740367253582) (lf 9224038644374604775432) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 113811198828687) (lf 8043483056850111528976) (lf 1107994367903989830) (lf 113811198828687)) (node (lf 16308986039) (lf 9371729708147047514152) (lf 16308986039) (lf 16308986039)) (node (lf 12470404365078758055954) (lf 1157506477490077708) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140204444672231) (lf 7305577262904345001996) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5972893717) (lf 8043483061248158040088) (lf 5972893717) (lf 5972893717)) (node (lf 1548475) (lf 8855364991469339918380) (lf 1548475) (lf 1548475)) (node (lf 14564368537) (lf 1157560354097512468) (lf 14564368537) (lf 14564368537)) (node (lf 140203773386943) (lf 6272631653468280750094) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 73735) (lf 3457325) (lf 1071938082557460500) (lf 73735)) (node (lf 1035927981128999046) (lf 7896125281440327368728) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1630279) (lf 9371846811632964010042) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 1157559258746617938) (lf 1925351) (lf 1925351))) (node (node (lf 42332338626565) (lf 3506545) (lf 9076707902657212792870) (lf 42332338626565)) (node (lf 61026049810471) (lf 6715371534432717832222) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 9372026973210245202010) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762097385646) (lf 9002758780282980319240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 97316511015053) (lf 6420241635954756255760) (lf 9076870052035007725642) (lf 97316511015053)) (node (lf 12685058213) (lf 9371765736944066543656) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230484) (lf 1098966829160628236) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955258445950943288) (lf 9076536751577721241612) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373279) (lf 8855148807692109463576) (lf 14698373279) (lf 14698373279)) (node (lf 8389107771) (lf 7822320302841473335342) (lf 8389107771) (lf 8389107771)) (node (lf 16846151899) (lf 1157559255659610148) (lf 16846151899) (lf 16846151899)) (node (lf 3187075) (lf 765690008958222350) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3260743) (lf 9076545771971115532324) (lf 1122313)) (node (lf 6789194545579406164104) (lf 9372062965723380514840) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 9372062984415078187066) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584161833) (lf 5239505895649074839560) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552966797) (lf 3244411) (lf 9076689890457726533674) (lf 112711552966797)) (node (lf 131403384971407) (lf 7895990176750040891422) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491847) (lf 1157502079175065608) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023667) (lf 9224263824355973709832) (lf 2023667) (lf 2023667))) (node (node (lf 46730922074117) (lf 9371756716550672252944) (lf 1126035154961088616) (lf 46730922074117)) (node (lf 7986470967) (lf 9150485872852442087464) (lf 7986470967) (lf 7986470967)) (node (lf 65427317907539) (lf 909815644944941070) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067229371) (lf 7748524300655548481548) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 12684861581) (lf 9150341748868272947224) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 9150548926545760272430) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1098969579348983846) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 1107963581578412046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499207) (lf 3457357) (lf 9224263839749136498724) (lf 110510650499207)) (node (lf 837765199746654346) (lf 7600815248872875294748) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 9372062992111659581512) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 6272532570977943535624) (lf 16846250155) (lf 16846250155))) (node (node (lf 81605370651179753903570950) (lf 6198790635077291409424) (lf 9224443987032766529578) (lf 81605370651179753903570950)) (node (lf 3288670225) (lf 9371873817837565493278) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 945844441561317384) (lf 7583965257) (lf 7583965257)) (node (lf 136905641074869) (lf 9076870015751124008968) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 2080579603) (lf 9371873810140984098832) (lf 2080579603) (lf 2080579603)) (node (lf 8120639529) (lf 9298140890235679752232) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101254) (lf 1157516373631746068) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14020102025499227422780) (lf 9224317869750525509644) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319069) (lf 7895990173451506008088) (lf 1319069) (lf 1319069)) (node (lf 17114325175) (lf 9371873829932193398836) (lf 17114325175) (lf 17114325175)) (node (lf 6375989279) (lf 1107978977626996778) (lf 6375989279) (lf 6375989279)) (node (lf 3178773) (lf 7453232284685629177876) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 9076689878363098628116) (lf 155659)) (node (lf 1324087980348203014) (lf 7600896311467144855576) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1515681) (lf 9371909859828724056118) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 141300801011786) (lf 2105567) (lf 2105567))) (node (node (lf 1155211) (lf 3539297) (lf 9224471005331995918372) (lf 1155211)) (node (lf 11879686309) (lf 9371846795140289593372) (lf 11879686309) (lf 11879686309)) (node (lf 1679563) (lf 9150548947436481200212) (lf 1679563) (lf 1679563)) (node (lf 140203907735783) (lf 7453223270889304653832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574581174410) (lf 6420178585559972954128) (lf 9076897071433748742214) (lf 7600842271574581174410)) (node (lf 16241868980) (lf 7822230227550390878248) (lf 16241868980) (lf 16241868980)) (node (lf 120410953392339) (lf 765700456734605324) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310323383) (lf 8781316788803793485836) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 972865490711117960) (lf 6198817661073102192664) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325099) (lf 9372080991117006307372) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 891802890870751265) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 738668411193950222) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 9003083046053221351444) (lf 2617368583)) (node (lf 57727112241189) (lf 8043708241229526974488) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468216364308684806) (lf 9298086856935755857978) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 958569) (lf 130852689133672) (lf 958569) (lf 958569))) (node (node (lf 42333143932933) (lf 3252619) (lf 1071947978162110502) (lf 42333143932933)) (node (lf 34637770711055) (lf 7822176178857304195102) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 9298276037806919712880) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323012656) (lf 7748398197666958622728) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674566190327676371080) (lf 7895981161854204739600) (lf 1098993765584797778) (lf 7674566190327676371080)) (node (lf 16443154597) (lf 7896044225443127574568) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785941) (lf 1125988426924900364) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554777) (lf 7748380185467472363532) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119859250970780) (lf 6346436649659320827928) (lf 119859250970780) (lf 119859250970780)) (node (lf 4094009373) (lf 9371846805035894243374) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 765703206922960934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 7748542316153569624078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666164741) (lf 3408201) (lf 7748398213060121411620) (lf 22541666164741)) (node (lf 828759099802173576) (lf 6420178592157042720796) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 9371873840927309676616) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 6272523563778688778248) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828892453707914) (lf 3391869) (lf 8781559999676346351658) (lf 918828892453707914)) (node (lf 7010555477762724118670) (lf 7896017198347805163550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8191291231262545068174) (lf 1157506477221642248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 9002920909869565952008) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 8043600150440423374864) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 7822347321140702724136) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986667603) (lf 141296774479886) (lf 7986667603) (lf 7986667603)) (node (lf 140204578791643) (lf 9076689873965052117004) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 4228112399) (lf 7379472332187444281368) (lf 4228112399) (lf 4228112399)) (node (lf 8523341883) (lf 9150666020136072118318) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 1157562554328760358) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 9224470993237368012814) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187435657) (lf 3162451) (lf 9002920925262728740900) (lf 110511187435657)) (node (lf 1053944579064422538) (lf 9371702679952213475356) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1486230763086635018) (lf 9372026965513663807564) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16174915757) (lf 8781289765007005958152) (lf 16174915757) (lf 16174915757))) (node (node (lf 96216999387275) (lf 6862873421732043227152) (lf 7748542346939895201862) (lf 96216999387275)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1071945231127920648) (lf 14027448521) (lf 14027448521)) (node (lf 1117027414004367540) (lf 9224479997138087886856) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 5838725145) (lf 9372062961325334003728) (lf 5838725145) (lf 5838725145)) (node (lf 12416639129) (lf 9372026945722454507560) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 1157533965818052628) (lf 8120901719) (lf 8120901719)) (node (lf 16980598973) (lf 9076870017950147264524) (lf 16980598973) (lf 16980598973))) (node (node (lf 3020234789) (lf 9371729699350954491928) (lf 3020234789) (lf 3020234789)) (node (lf 9371806279240076607646) (lf 9372080995515052818484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587355) (lf 909835987185123398) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 9002758786880050085908) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 9002920916466635718676) (lf 872488965)) (node (lf 100616656707719) (lf 7822320290746845429784) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105505) (lf 9372062982216054931510) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 1107996569813041226) (lf 2105565) (lf 2105565))) (node (node (lf 11476787339) (lf 3285391) (lf 7748398214159633039398) (lf 11476787339)) (node (lf 11611185293) (lf 9371873816738053865500) (lf 11611185293) (lf 11611185293)) (node (lf 14027432077) (lf 9371927891819419615318) (lf 14027432077) (lf 14027432077)) (node (lf 131407411798191) (lf 9002749773083725561864) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 9346855575561) (lf 7526983229984559317008) (lf 8781596046065551425610) (lf 9346855575561)) (node (lf 64324987297813) (lf 9371756729744811786280) (lf 64324987297813) (lf 64324987297813)) (node (lf 133055269994707) (lf 909815644810723340) (lf 133055269994707) (lf 133055269994707)) (node (lf 9372063017957968363702) (lf 6125057699778824273932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671595659) (lf 6715326495137909162008) (lf 10671595659) (lf 10671595659)) (node (lf 1532075) (lf 7600878309163263246382) (lf 1532075) (lf 1532075)) (node (lf 121510733439179) (lf 909817295487451172) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 9224110705267177717774) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 9224480003735157653524) (lf 4765048839)) (node (lf 57727112224777) (lf 7896161310237346398232) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486189767) (lf 9298122885732774887482) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 141304022384744) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3375481) (lf 9003083055948826001446) (lf 95117487743115)) (node (lf 131403519221931) (lf 9150341752166807830558) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912858300559) (lf 88519813898248) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194289) (lf 9076563770976462258184) (lf 16175194289) (lf 16175194289))) (node (node (lf 172051) (lf 6715398548333900709904) (lf 9076870056433054236754) (lf 172051)) (node (lf 103915996881045) (lf 9297996775047603634216) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443449557) (lf 738678859104550926) (lf 16443449557) (lf 16443449557)) (node (lf 2056315) (lf 9076545758776975998988) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 6862945483724127797272) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685107373) (lf 8043708253324154880046) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 909818394999078950) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 9076707889463073259534) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926016521) (lf 3539273) (lf 9076563786369625047076) (lf 40134926016521)) (node (lf 1342104577880981547) (lf 7895918118056491204636) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12101532535098593320968) (lf 9371909869724328706120) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1958123) (lf 630578721601978376) (lf 1958123) (lf 1958123))) (node (node (lf 43432789811215) (lf 3506557) (lf 945849387216158762) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 7600959365160463040542) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092016033906830) (lf 765700456466169864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 8781596009781667708936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117108525703317) (lf 7600977371862391160848) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802505322663) (lf 9298086847040151207976) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 1157559254183215118) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372081034555501134010) (lf 8781559983183671934988) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14966841503) (lf 8043555118842196099096) (lf 14966841503) (lf 14966841503)) (node (lf 8523341871) (lf 9372080992216517935150) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1157536166317735978) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 7453223277486374420500) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900803498022609030) (lf 3293523) (lf 8781596025174830497828) (lf 900803498022609030)) (node (lf 24741897609229) (lf 9371720694350722990108) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 8855401038958056620110) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957100478636) (lf 6272559592575707807752) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 113809185431687) (lf 8043465042451602014224) (lf 9076707920249398837318) (lf 113809185431687)) (node (lf 11879686289) (lf 6715398561528040243240) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 1107974028146950152) (lf 16174948557) (lf 16174948557)) (node (lf 69827109511255) (lf 7305550241306580729868) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838921759) (lf 6346382606463792283672) (lf 5838921759) (lf 5838921759)) (node (lf 16711622837) (lf 7527055302971760164908) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 1157540562887917588) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634616894) (lf 6124985643284297842702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773132750418941878276) (lf 7896017195049270280216) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 466993) (lf 8043681236124437119030) (lf 466993) (lf 466993)) (node (lf 14967038111) (lf 108862456528966) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 7453250299084138692628) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 2483134469) (lf 3309867) (lf 8781596016378737475604) (lf 2483134469)) (node (lf 127005875364007) (lf 9150485864056349065240) (lf 127005875364007) (lf 127005875364007)) (node (lf 14228750536) (lf 8043681238323460374586) (lf 14228750536) (lf 14228750536)) (node (lf 1777825) (lf 141301337882706) (lf 1777825) (lf 1777825))) (node (node (lf 13624500363) (lf 3408241) (lf 891803992664358950) (lf 13624500363)) (node (lf 61026184060971) (lf 9372080982320913285148) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 9372062999808240975958) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 7453232278088559411208) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 82209907429036952849072140) (lf 9371657637358869921808) (lf 1071967769371410506) (lf 82209907429036952849072140)) (node (lf 93091568025198314593222676) (lf 7896026211044618059816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 88520082128908) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372058511608756486326) (lf 7748371178268217606156) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14698127499) (lf 7600770210677578252312) (lf 14698127499) (lf 14698127499)) (node (lf 1548349) (lf 7600896323561772761134) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 90170758856740) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105597) (lf 9002758783581515202574) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 7748380198661611896868) (lf 11208351879)) (node (lf 97318121824393) (lf 9298140881439586730008) (lf 97318121824393) (lf 97318121824393)) (node (lf 127007083520135) (lf 9150666026733141884986) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 1157562559160598638) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 3473785) (lf 7748524317148222898218) (lf 112711552835723)) (node (lf 96218744414351) (lf 9371720695450234617886) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 17247830049) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 891787499989942280) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 7895990169053459496976) (lf 1108016358136594536) (lf 15944596496403)) (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 765700456868823054) (lf 16443416725) (lf 16443416725)) (node (lf 69827243499579) (lf 765688909446594572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478164998020239958028) (lf 7822176175558769311768) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 9371873826633658515502) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 91270270484518) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 9076743918260092289038) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605864921497911300) (lf 3293515) (lf 891802893152731172) (lf 79791760605864921497911300)) (node (lf 102816082665643) (lf 6420223628153316507676) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 9371927884122838220872) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 9224002615577585745928) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863536651) (lf 3473791) (lf 1071950177185366058) (lf 43433863536651)) (node (lf 7583703087) (lf 8043708244528061857822) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 909801896485855240) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576213) (lf 1071931485487693832) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558702772373) (lf 7896134284241535614992) (lf 116558702772373) (lf 116558702772373)) (node (lf 3825655833) (lf 8855401018067335692328) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 1157562552718147598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 945832894541742092) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 12819325087) (lf 8043681235024925491252) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 141298653528106) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 9002749779680795328532) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1138699) (lf 3359067) (lf 1071946878650482724) (lf 1138699)) (node (lf 97318390292645) (lf 8043564128240474112028) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053955576194228362) (lf 8855419053356566134862) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826572574799) (lf 666607518621007880) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955787) (lf 6715317483540607893520) (lf 9002956972751445442630) (lf 113810124955787)) (node (lf 16174686353) (lf 8043564134837543878696) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 725157614727577612) (lf 16174948497) (lf 16174948497)) (node (lf 1684415537923153974) (lf 9002650696090946486284) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10256777044239291924486) (lf 7379400274593406222360) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 1531963) (lf 7822320301741961707564) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 1157555956050935828) (lf 16711885015) (lf 16711885015)) (node (lf 140204578889951) (lf 8781316789903305113614) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11544101029) (lf 7600878297068635340824) (lf 11544101029) (lf 11544101029)) (node (lf 1564849) (lf 9371864823832450269238) (lf 1564849) (lf 1564849)) (node (lf 778329) (lf 1157559257941311558) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 9002776801278559600660) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 891794097059708948) (lf 155653)) (node (lf 10846928735012546469894) (lf 9297978751853001097240) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1548449) (lf 8043744286519220420662) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 945866983227408458) (lf 1827037) (lf 1827037))) (node (node (lf 5033287691) (lf 3473761) (lf 9076870031144286797860) (lf 5033287691)) (node (lf 11611234469) (lf 7379535384781250838556) (lf 11611234469) (lf 11611234469)) (node (lf 1495245659191222284) (lf 9372026966613175435342) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1648386740367253550) (lf 6125057697579801018376) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6420178585566483398790) (lf 9371648630159615164432) (lf 1126008766681907270) (lf 6420178585566483398790)) (node (lf 12483739828) (lf 6715425583125804515368) (lf 12483739828) (lf 12483739828)) (node (lf 1522263958689046546) (lf 738678858970333196) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204444672183) (lf 7453151215494289850380) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107194376) (lf 8855139800492854706200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845873339) (lf 9371873825534146887724) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 1157562553120800788) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099734106334) (lf 7305649321597894688782) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617319431) (lf 3506477) (lf 1098959680724336660) (lf 2617319431)) (node (lf 1035927981531652230) (lf 9371864807339775852568) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834058006599) (lf 7896134307331279798330) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1108000967859552338) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3539313) (lf 945847188192903206) (lf 24740957921293)) (node (lf 34637770743823) (lf 6862945487022662680606) (lf 34637770743823) (lf 34637770743823)) (node (lf 43435743043599) (lf 9298276025712291807322) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372022478413690945710) (lf 9076545756577952743432) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114908697059469) (lf 6715389541134645952528) (lf 9076897073632771997770) (lf 114908697059469)) (node (lf 12685058197) (lf 7379535391378320605224) (lf 12685058197) (lf 12685058197)) (node (lf 14564368595) (lf 1157559254048997388) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 9224110704167666089996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373259) (lf 9150296712871999160344) (lf 14698373259) (lf 14698373259)) (node (lf 4094074925) (lf 7896107279136445759534) (lf 4094074925) (lf 4094074925)) (node (lf 14698569931) (lf 1157560355171254308) (lf 14698569931) (lf 14698569931)) (node (lf 3195139) (lf 9002776797980024717326) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 9224119724561060380708) (lf 13745036271621)) (node (lf 828759099802173604) (lf 9372080980121890029592) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035941177416278150) (lf 8855365006862502707272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032777) (lf 5460866824533992112136) (lf 8121032777) (lf 8121032777))) (node (node (lf 774704907479523466) (lf 3309947) (lf 9224263843047671382058) (lf 774704907479523466)) (node (lf 105015105872015) (lf 8043564129339985739806) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532684431) (lf 725157614459142152) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 7748542312855034740744) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801155093) (lf 7527091316375616405520) (lf 9224471046013926146158) (lf 46732801155093)) (node (lf 7986405415) (lf 9298059825442386935848) (lf 7986405415) (lf 7986405415)) (node (lf 6376054867) (lf 1157536164438687758) (lf 6376054867) (lf 6376054867)) (node (lf 139105067032763) (lf 891789699013197836) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14832345229) (lf 9297915701458217795608) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 9298122879135705120814) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 1157559255793827878) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 1125977980356329486) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001325703) (lf 3490125) (lf 7748542328248197529636) (lf 92919001325703)) (node (lf 1053944579064430763) (lf 7895963154052764991516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 50033081278475) (lf 9372081006510169096264) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 7453124191697502322696) (lf 15772246187) (lf 15772246187))) (node (node (lf 81605370723237347941498886) (lf 6346364587667236257808) (lf 9076897056040585953322) (lf 81605370723237347941498886)) (node (lf 7583703081) (lf 8043744273325080887326) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 1157540562082611208) (lf 5436416017) (lf 5436416017)) (node (lf 139104664330421) (lf 9224443968341068857352) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3691192339) (lf 8043744265628499492880) (lf 3691192339) (lf 3691192339)) (node (lf 8120639513) (lf 9371927866530652176424) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951430) (lf 765700457271476244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025498824769596) (lf 1071933684510949388) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1319065) (lf 8043564126041450856472) (lf 1319065) (lf 1319065)) (node (lf 12819226783) (lf 8043744285419708792884) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 1157560355573907498) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 7748380189865518874644) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1161938600137375748) (lf 3211559) (lf 9224263830953043476500) (lf 1161938600137375748)) (node (lf 100617059377319) (lf 7896044216647034552344) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105529) (lf 9371927874227233570870) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 1071967772794011722) (lf 1826977) (lf 1826977))) (node (node (lf 11476770955) (lf 3211631) (lf 9224480012531250675748) (lf 11476770955)) (node (lf 11879686285) (lf 7600977378459460927516) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 9372026969911710318676) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058063) (lf 7748371176069194350600) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7600842271574581174406) (lf 6715326490739862650896) (lf 9224471024023693590598) (lf 7600842271574581174406)) (node (lf 16241868982) (lf 7896017203845363302440) (lf 16241868982) (lf 16241868982)) (node (lf 133605361361107) (lf 1157518572118163468) (lf 133605361361107) (lf 133605361361107)) (node (lf 140204310192311) (lf 9002677717688710758412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878685320454292) (lf 6346391613663047041048) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1564859) (lf 7600869301964008489006) (lf 1564859) (lf 1564859)) (node (lf 67626072694859) (lf 891802896977936420) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881518900173848766) (lf 8781388847497343172622) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 9076870022348193775636) (lf 4764852231)) (node (lf 26940786663433) (lf 9150512885654113337368) (lf 26940786663433) (lf 26940786663433)) (node (lf 1468220762355195910) (lf 9371873833230728282170) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 860197) (lf 141303216980072) (lf 860197) (lf 860197))) (node (node (lf 42334217805837) (lf 3277175) (lf 1098969576328986662) (lf 42334217805837)) (node (lf 61026049777679) (lf 7895963155152276619294) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 9372063014101892137072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 765686710423339016) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252850316) (lf 8043555114444149587984) (lf 1108000964973756498) (lf 7674638256168252850316)) (node (lf 16443154581) (lf 8043618178033072422952) (lf 16443154581) (lf 16443154581)) (node (lf 16443416787) (lf 1157562552583929868) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315284696) (lf 747674510937079820) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119859250954378) (lf 6420223625954293252120) (lf 119859250954378) (lf 119859250954378)) (node (lf 8389107757) (lf 7600977388355065577518) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1157518573862993958) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 909805197034340366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 765702103586127908) (lf 40133852209157)) (node (lf 828759099802157192) (lf 7379409283991684235292) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 7305541231908302716936) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828892453732493) (lf 3416479) (lf 9002920928561263624234) (lf 918828892453732493)) (node (lf 8781505959783715651750) (lf 7600878300367170224158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 738678858701897736) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389599349) (lf 9076707886164538376200) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980732527781374738436) (lf 9371765723749927010320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292327) (lf 7896134297435675148328) (lf 12819292327) (lf 12819292327)) (node (lf 7986733143) (lf 1071945231530573838) (lf 7986733143) (lf 7986733143)) (node (lf 140204578660539) (lf 9224263826554996965388) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6375596047) (lf 7527046284777389129752) (lf 6375596047) (lf 6375596047)) (node (lf 4228309039) (lf 9298239972726016966702) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 891806195512819754) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261177481) (lf 3195219) (lf 9076707901557701165092) (lf 110512261177481)) (node (lf 1417261) (lf 7379472334386467536924) (lf 1417261) (lf 1417261)) (node (lf 1486237360156401674) (lf 9372062994310682837068) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16980222125) (lf 9002650693891923230728) (lf 16980222125) (lf 16980222125))) (node (node (lf 113809185431691) (lf 7526956208386795044880) (lf 909835983359918150) (lf 113809185431691)) (node (lf 11879702673) (lf 7379472340983537303592) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 1157555955245629448) (lf 16174948559) (lf 16174948559)) (node (lf 1135041812513849524) (lf 5460875833932270125068) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5838921753) (lf 9372080975723843518480) (lf 5838921753) (lf 5838921753)) (node (lf 16711622839) (lf 9298275998224501112872) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 909815645347594260) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345000124) (lf 9224443970540092112908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2751766533) (lf 6715425574329711493144) (lf 2751766533) (lf 2751766533)) (node (lf 516157) (lf 9371783759039157452854) (lf 516157) (lf 516157)) (node (lf 14967070879) (lf 1157536168196784198) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 9076545763175022510100) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 9076707892761608142868) (lf 1409359877)) (node (lf 127005875314855) (lf 7896107267041817853976) (lf 127005875314855) (lf 127005875314855)) (node (lf 9445588753034933305504) (lf 9372080996614564446262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 1157560357721391178) (lf 1810593) (lf 1810593))) (node (node (lf 13624270987) (lf 3309935) (lf 765703203097755686) (lf 13624270987)) (node (lf 12684992653) (lf 8043744272225569259548) (lf 12684992653) (lf 12684992653)) (node (lf 1810637) (lf 9150666042126304673878) (lf 1810637) (lf 1810637)) (node (lf 140203773452463) (lf 9076536749378697986056) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 26939175854089) (lf 7600770206279531741200) (lf 9002956974950468698186) (lf 26939175854089)) (node (lf 11363464596172608667668) (lf 7379517376979811090472) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 133055538430163) (lf 1157536164304470028) (lf 133055538430163) (lf 133055538430163)) (node (lf 9372063017957968232630) (lf 6272631652368769122316) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12550660253) (lf 6862900447727854010392) (lf 12550660253) (lf 12550660253)) (node (lf 16845856939) (lf 7896026214343152943150) (lf 16845856939) (lf 16845856939)) (node (lf 14832853203) (lf 1157536165915082788) (lf 14832853203) (lf 14832853203)) (node (lf 1056889) (lf 6272640660667535507470) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 6272640672762163413028) (lf 9597689991)) (node (lf 97318121824421) (lf 8043744270026546003992) (lf 97318121824421) (lf 97318121824421)) (node (lf 113812943986823) (lf 9371909862027747311674) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 1157559260625666158) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 3408249) (lf 9076897053841562697766) (lf 112709673787531)) (node (lf 97318524477583) (lf 9371702681051725103134) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 88520082333708) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 9224137723566407106568) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5570207763) (lf 7379481334988652527632) (lf 9076897078030818508882) (lf 5570207763)) (node (lf 134702859460773) (lf 9371783751342576058408) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368533) (lf 1157515273717448718) (lf 14564368533) (lf 14564368533)) (node (lf 69827377979483) (lf 9224119711366920847372) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478020867438799912972) (lf 7379454317788934766616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12685107357) (lf 8855364992568851546158) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1157536166049300518) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 945833994053369870) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 9224137738959569895460) (lf 40134926082057)) (node (lf 1342097980676988938) (lf 8043492070646436053020) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14027399367) (lf 8855419050058031251528) (lf 14027399367) (lf 14027399367)) (node (lf 2056427) (lf 8781280757807751200776) (lf 2056427) (lf 2056427))) (node (node (lf 43433863553039) (lf 3539325) (lf 8781596028473365381162) (lf 43433863553039)) (node (lf 8781505959233624260750) (lf 7600977379558972555294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 1157518571849728008) (lf 5436465229) (lf 5436465229)) (node (lf 8389566517) (lf 9002956938666584981512) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136316053) (lf 7896125277042280857616) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974287311014) (lf 9371873823335123632168) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068499) (lf 1107974028549603342) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034554964132026) (lf 9002920912068589207564) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999903581619609742) (lf 6641611576436974796824) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341855) (lf 9371765743541136310324) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 945849391041364010) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7748371182666264117268) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900812294115631238) (lf 3342675) (lf 9002956954059747770404) (lf 900812294115631238)) (node (lf 33538124898317) (lf 7379481341585722294300) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314800843) (lf 9150548944137946316878) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554170245292) (lf 7305577260705321746440) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 96217938927759) (lf 5829873768000938803216) (lf 9224281872839343685702) (lf 96217938927759)) (node (lf 16174686381) (lf 7379481348182792060968) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 1157560353292206088) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511223) (lf 7453124193896525578252) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256632915856673882118) (lf 6420169582758764707864) (lf 10256632915856673882118) (lf 10256632915856673882118)) (node (lf 12416524441) (lf 9371729710346070769708) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 88520618999828) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186097745982) (lf 7453151216593801478158) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 99517413531813) (lf 6863008534118911098904) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 8855337975369133785142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587343) (lf 141300532576326) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 7748398204264028389396) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 2483200005) (lf 3326251) (lf 9002956945263654748180) (lf 2483200005)) (node (lf 819750800968704134) (lf 9298059816646293913624) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1671368) (lf 8855337977568157040698) (lf 1671368) (lf 1671368)) (node (lf 2105553) (lf 1071972170840522834) (lf 2105553) (lf 2105553))) (node (node (lf 1155085) (lf 3441009) (lf 9002902911963730853926) (lf 1155085)) (node (lf 26941189316623) (lf 6346436652957855711262) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139655) (lf 9372081014206750490710) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372026984762366017710) (lf 7748380183268449107976) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82209907429036952849072136) (lf 7527028265980833103888) (lf 1098989367538286666) (lf 82209907429036952849072136)) (node (lf 12416622757) (lf 8043600163634562908200) (lf 12416622757) (lf 12416622757)) (node (lf 51132995624981) (lf 141296640262156) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440393833) (lf 738667311682322444) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698373277) (lf 7822131139562495524888) (lf 14698373277) (lf 14698373277)) (node (lf 4094124085) (lf 8855274920576303972398) (lf 4094124085) (lf 4094124085)) (node (lf 14967070931) (lf 141298250874916) (lf 14967070931) (lf 14967070931)) (node (lf 2105593) (lf 7305676343195658960910) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 747687705076613156) (lf 13355835527)) (node (lf 101716168335497) (lf 9371927857734559154200) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393151111) (lf 9298239979323086733370) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108016365720617126) (lf 1157560360539963508) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293082253) (lf 3506553) (lf 891806191687614506) (lf 95118293082253)) (node (lf 131403384971431) (lf 6715398556030482104350) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491851) (lf 141303216980001) (lf 131406606491851) (lf 131406606491851)) (node (lf 2007283) (lf 8781541966586139164680) (lf 2007283) (lf 2007283))) (node (node (lf 15944596496389) (lf 8043564121643404345360) (lf 1126030756914511976) (lf 15944596496389)) (node (lf 65424767508519) (lf 7896107275837910876200) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1157518572252381198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1702429936701104218) (lf 9002776796880513089548) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 85837127663781805736230924) (lf 7895963151853741735960) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9150539919346505515054) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 141298385092646) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 9224317870850037137422) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869319544422404) (lf 3342667) (lf 8781541981979301953572) (lf 79791760605869319544422404)) (node (lf 96218878664843) (lf 6641584557038233780252) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027399305) (lf 9298239987019668127816) (lf 14027399305) (lf 14027399305)) (node (lf 16040943819) (lf 5460875831733246869512) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750407) (lf 3506559) (lf 1098971775352242218) (lf 25840603750407)) (node (lf 3288703017) (lf 8855364983772758523934) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 909815644542287880) (lf 5436448841) (lf 5436448841)) (node (lf 134706483601589) (lf 1098953083654569992) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 116560313385109) (lf 8043708236831480463376) (lf 116560313385109) (lf 116560313385109)) (node (lf 8120639543) (lf 9150548923247225389096) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 738678859507204116) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732084797) (lf 8781596011980690964492) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270361) (lf 7527055291976643887128) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 9371846808334429126708) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 1071950180607967274) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 9076536755975767752724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006739467) (lf 3318163) (lf 1098968476817358884) (lf 1006739467)) (node (lf 97318390292621) (lf 7379517370382741323804) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173263995018) (lf 9298140911126400680014) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574767) (lf 8781316786604770230280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198697611) (lf 7526974222785304559632) (lf 9076743949046417866822) (lf 113811198697611)) (node (lf 12550856885) (lf 8855220874082240544808) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 1157503178955145228) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 6051198665889813790732) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1253401) (lf 7526974227183351070744) (lf 1253401) (lf 1253401)) (node (lf 1414164371881812010) (lf 7896107278036934131756) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 14564384921) (lf 1098966829697499156) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889919) (lf 9002677718788222386190) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12080971941) (lf 7822239225953552613400) (lf 12080971941) (lf 12080971941)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 1107994370789785670) (lf 761945) (lf 761945)) (node (lf 3440925) (lf 9076563777573532024852) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 8781541973183208931348) (lf 90119)) (node (lf 1324083581899038726) (lf 9371765728147973521432) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 2105533) (lf 8855401025763917086774) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1157540566511796298) (lf 1827033) (lf 1827033))) (node (node (lf 5033517067) (lf 3490145) (lf 9224443983734231646244) (lf 5033517067)) (node (lf 11611234445) (lf 7600959364060951412764) (lf 11611234445) (lf 11611234445)) (node (lf 14027432139) (lf 9372062995410194464846) (lf 14027432139) (lf 14027432139)) (node (lf 1648379043718479918) (lf 6272631650169745866760) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7600770206283894702214) (lf 6198817656675055681552) (lf 9003083073541012045894) (lf 7600770206283894702214)) (node (lf 133053390700724) (lf 7379508369780556333096) (lf 133053390700724) (lf 133053390700724)) (node (lf 1522266157712302098) (lf 1157515273583230988) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 136905775308983) (lf 7748299120674179547148) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280490633) (lf 9150287705672744402968) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685107371) (lf 8043744281021662281772) (lf 12685107371) (lf 12685107371)) (node (lf 14564270233) (lf 747687708901818404) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099734106302) (lf 7453223274187839537166) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 1107966880113295380) (lf 4764803079)) (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857351) (lf 8043708259921224646714) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990891) (lf 1157560358258262098) (lf 1990891) (lf 1990891))) (node (node (lf 42333143965709) (lf 3211639) (lf 8781596026274342125606) (lf 42333143965709)) (node (lf 61027123585067) (lf 7379454321087469649950) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556239) (lf 9372063002007264231514) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 97316511015049) (lf 7527046280379342618640) (lf 9224471026222716846154) (lf 97316511015049)) (node (lf 16443220149) (lf 7600896320263237877800) (lf 16443220149) (lf 16443220149)) (node (lf 119311307530389) (lf 1107974028415385612) (lf 119311307530389) (lf 119311307530389)) (node (lf 113643749955258445145505848) (lf 6272640659568023879692) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 102265185861770) (lf 9297870665461944008728) (lf 102265185861770) (lf 102265185861770)) (node (lf 4094074909) (lf 8855337970971087274030) (lf 4094074909) (lf 4094074909)) (node (lf 16846119123) (lf 1125990077601628196) (lf 16846119123) (lf 16846119123)) (node (lf 3219847) (lf 891790798524825614) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293829) (lf 3342663) (lf 7305676355290286866468) (lf 22541129293829)) (node (lf 792726454291169416) (lf 6198817663272125448220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035945575462789254) (lf 9150512912042392404040) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121032745) (lf 6051162634893771505672) (lf 8121032745) (lf 8121032745))) (node (node (lf 918820095555379338) (lf 3342715) (lf 7748542331546732412970) (lf 918820095555379338)) (node (lf 131404458746023) (lf 8855220868584682405918) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491791) (lf 1157503178686709768) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056435) (lf 909801898499457032) (lf 2056435) (lf 2056435))) (node (node (lf 29139004465157) (lf 7600878292670588829712) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639143) (lf 9371846801737359360040) (lf 12416639143) (lf 12416639143)) (node (lf 65426781003847) (lf 945844441963970574) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578857179) (lf 8781541968785162420236) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8117414157133615890572) (lf 9371702677753190219800) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341815) (lf 9371909855430677545006) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1157560355305472038) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 9003083042754686468110) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110511187370119) (lf 3359055) (lf 909817291662245924) (lf 110511187370119)) (node (lf 1053937981860438154) (lf 9150341751067296202780) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1486237360290627659) (lf 9371873843126332932172) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772262573) (lf 7748272096877392019464) (lf 15772262573) (lf 15772262573))) (node (node (lf 81605370723245044522893318) (lf 6420151563962208682000) (lf 9224471008630530801706) (lf 81605370723245044522893318)) (node (lf 7583703057) (lf 9372026940224896368670) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 88519813693448) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863572) (lf 9076897037348888281096) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5838675987) (lf 9371909838938003128336) (lf 5838675987) (lf 5838675987)) (node (lf 12416639157) (lf 9150666016837537234984) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1157518572655034388) (lf 1777753) (lf 1777753)) (node (lf 16980599029) (lf 1098955282677825548) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319057) (lf 9150368770466037219352) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 9150566944242804670516) (lf 17114325167) (lf 17114325167)) (node (lf 14967070935) (lf 1125993376136511530) (lf 14967070935) (lf 14967070935)) (node (lf 3211543) (lf 747678908983590932) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 7748542319452104507412) (lf 1138823)) (node (lf 96218610196615) (lf 7527172385566955733016) (lf 96218610196615) (lf 96218610196615)) (node (lf 1450145) (lf 9150666024534118629430) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1157555959674814538) (lf 1810649) (lf 1810649))) (node (node (lf 13624254603) (lf 3244399) (lf 7305676356389798494246) (lf 13624254603)) (node (lf 103915460010125) (lf 9371864809538799108124) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980237) (lf 9372081013107238862932) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 738665112659066888) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574514024582) (lf 6862900443329807499280) (lf 9224480031222948347974) (lf 7600842271574514024582)) (node (lf 1482805) (lf 8043591156435308150824) (lf 1482805) (lf 1482805)) (node (lf 133605361377491) (lf 891801246301208588) (lf 133605361377491) (lf 133605361377491)) (node (lf 135805189939383) (lf 9076464693983683182604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972878685320454280) (lf 6420178589958019465240) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845889723) (lf 7822230230848925761582) (lf 16845889723) (lf 16845889723)) (node (lf 12765570287955625001034) (lf 891802894830452772) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105473) (lf 9002749776382260445198) (lf 2105473) (lf 2105473)))) (node (node (node (lf 319495) (lf 3350935) (lf 9076897043945958047764) (lf 319495)) (node (lf 31338833174537) (lf 9298086838244058185752) (lf 31338833174537) (lf 31338833174537)) (node (lf 1468220762757849094) (lf 8043744288718243676218) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 958501) (lf 141303619682408) (lf 958501) (lf 958501))) (node (node (lf 81000834017446539126980612) (lf 3309943) (lf 1107976775717945382) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 8043537107742221467678) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300615) (lf 9372081028500401651824) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161131920359472) (lf 8781415865796572561416) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 7674638256168252850312) (lf 9150359758868735950864) (lf 1126015363751673938) (lf 7674638256168252850312)) (node (lf 101716973625493) (lf 8855274917277769089064) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 725160913396727822) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315055288) (lf 8781397853597086302220) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119859250970762) (lf 6641584554839210524696) (lf 119859250970762) (lf 119859250970762)) (node (lf 8389107741) (lf 9371864819434403758126) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 891803996489564198) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 8781559984283183562766) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 8781415881189735350308) (lf 22541666230281)) (node (lf 1400875) (lf 7526983236581629083676) (lf 1400875) (lf 1400875)) (node (lf 12101532535098593321030) (lf 8855401035659521736776) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 62129453998121) (lf 7453115184498247565320) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3441021) (lf 9076707904856236048426) (lf 1171471)) (node (lf 8781442908838841073806) (lf 7896026205547059920926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 747686057956655112) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867093) (lf 9224281838754483224584) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980840614172431630340) (lf 7600959357463881646096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577454263) (lf 8855364989270316662824) (lf 16577454263) (lf 16577454263)) (node (lf 7986667591) (lf 1157555955648282638) (lf 7986667591) (lf 7986667591)) (node (lf 138005018534075) (lf 7748542315054057996300) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10551960982613844549646) (lf 7600833261072361553944) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341879) (lf 9372026949020989390894) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 1157533967294447658) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 6272631656766815633428) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110512261243017) (lf 3227987) (lf 9224281854147646013476) (lf 110512261243017)) (node (lf 26941055131661) (lf 7600833263271384809500) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486237360290619402) (lf 9372081008709192351820) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 138554573144268) (lf 6051198663690790535176) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 87420906365063) (lf 7600743184681767469072) (lf 8781560015069509140550) (lf 87420906365063)) (node (lf 16174686383) (lf 7600833269868454576168) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 1098966828892192776) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 6051171644292049518604) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 3691241491) (lf 5829873772398985314328) (lf 3691241491) (lf 3691241491)) (node (lf 12416622761) (lf 9372062974519473537064) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 1157536164841340948) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 9224470992137856385036) (lf 2089087) (lf 2089087))) (node (node (lf 3020201989) (lf 7379508360984463310872) (lf 3020201989) (lf 3020201989)) (node (lf 499769) (lf 7822320307239519846454) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 945864784204152902) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 9224119715764967358484) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 9224281845351552991252) (lf 2483101701)) (node (lf 127004935774343) (lf 8043681219631762702360) (lf 127004935774343) (lf 127004935774343)) (node (lf 14295867593) (lf 7822320309438543102010) (lf 14295867593) (lf 14295867593)) (node (lf 1777873) (lf 1157562556744679498) (lf 1777873) (lf 1777873))) (node (node (lf 1400971) (lf 3342703) (lf 9002776811174164250662) (lf 1400971)) (node (lf 6936768500368374268044) (lf 9372026939125384740892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738445) (lf 9372026971011221946454) (lf 14832738445) (lf 14832738445)) (node (lf 131407143362735) (lf 9224110701968642834440) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 44531361898505) (lf 7895918111459421437968) (lf 9076743951245441122378) (lf 44531361898505)) (node (lf 11363716799950966136852) (lf 7600878305864728363048) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133055538446547) (lf 945844441829752844) (lf 133055538446547) (lf 133055538446547)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698143901) (lf 7379409281792660979736) (lf 14698143901) (lf 14698143901)) (node (lf 2056379) (lf 9150404811357684154414) (lf 2056379) (lf 2056379)) (node (lf 138003542139083) (lf 945846092506480676) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 7453232281387094294542) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 7305658340891777351716) (lf 11208302727)) (node (lf 101716168335525) (lf 9150548914451132366872) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 8855419042361449857082) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1108016361022341230) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 3424633) (lf 9224471006431507546150) (lf 95118293049483)) (node (lf 131403519221927) (lf 7527046288075924013086) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439695047) (lf 93469293944874) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 7453376393276635529224) (lf 16577896691) (lf 16577896691))) (node (node (lf 679955) (lf 7527055287578597376016) (lf 9224471030620763357266) (lf 679955)) (node (lf 134702322458773) (lf 7527172394363048755240) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482325) (lf 747686058359308302) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979451) (lf 7305676342096147333132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10478164982626875768844) (lf 7527028270378879615000) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16980091067) (lf 9150512897748741242926) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 945847192018108454) (lf 6241820749) (lf 6241820749)) (node (lf 3416479) (lf 8781596013080202592270) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 7453376408669798318116) (lf 79790579942186610048679940)) (node (lf 1342104577746755594) (lf 9371657643955939688476) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14564270279) (lf 9150566955237920948296) (lf 14564270279) (lf 14564270279)) (node (lf 1925323) (lf 9002641686692668473352) (lf 1925323) (lf 1925323))) (node (node (lf 25840603750411) (lf 3359103) (lf 9002956957358282653738) (lf 25840603750411)) (node (lf 3288719401) (lf 7896125284738862252062) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 891801246032773128) (lf 5436465225) (lf 5436465225)) (node (lf 7852433461) (lf 9076743914961557405704) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 9150503874056812068880) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515577) (lf 7896161319033439420456) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1157560353694859278) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 9076707888363561631756) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 6715398552731947221016) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 7822320306140008218676) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 1157540564364312618) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 738671709728833556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 900812294652502150) (lf 3391829) (lf 9076743930354720194596) (lf 900812294652502150)) (node (lf 90671650296583557193433100) (lf 7527055294175667142684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1053962173398221003) (lf 9298122896727891165262) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 138554572898476) (lf 7453151213295266594824) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113810124972175) (lf 6346382602065745772560) (lf 945864780378947654) (lf 113810124972175)) (node (lf 11879653521) (lf 7600842277067709333544) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 1125988426656464904) (lf 16174948553) (lf 16174948553)) (node (lf 66528440148023) (lf 7748272099076415275020) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777031044749737990) (lf 6715317487938654404632) (lf 10256777031044749737990) (lf 10256777031044749737990)) (node (lf 16711622825) (lf 9371765739143089799212) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 141297177133076) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711701987074490430) (lf 7748299121773691174926) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 98967590600869) (lf 7379517368183718068248) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 9150485880549023481910) (lf 1564861) (lf 1564861)) (node (lf 14966972575) (lf 1071965573770756166) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 765693307493105684) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1105927) (lf 3391789) (lf 9076743921558627172372) (lf 1105927)) (node (lf 1035927981531660455) (lf 9371846792941266337816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1736904) (lf 9150485882748046737466) (lf 1736904) (lf 1736904)) (node (lf 1712289) (lf 1157555960211685458) (lf 1712289) (lf 1712289))) (node (node (lf 15944059559941) (lf 3457393) (lf 909818391173873702) (lf 15944059559941)) (node (lf 34637770743847) (lf 6420223629252828135454) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523139599) (lf 9150666044325327929434) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855513644349823500462) (lf 747672311913824264) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849055752) (lf 7895963147455695224848) (lf 1107996566927245386) (lf 82209907429036952849055752)) (node (lf 12416622741) (lf 8855256902879259574312) (lf 12416622741) (lf 12416622741)) (node (lf 64327135158293) (lf 1071945231396356108) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528440295481) (lf 8781388846397831544844) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550660235) (lf 7895918115857467949080) (lf 12550660235) (lf 12550660235)) (node (lf 4094124077) (lf 9371783754641110941742) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1157555957124677668) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 7453250295785603809294) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 8781397866791225835556) (lf 13356032135)) (node (lf 97318121808009) (lf 9298239960631389061144) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007486173319) (lf 9372026955618059157562) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121098345) (lf 1157562559563251828) (lf 8121098345) (lf 8121098345))) (node (node (lf 112710479126669) (lf 3187075) (lf 8781541985277836836906) (lf 112710479126669)) (node (lf 105015105904783) (lf 7379481342685233922078) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439694991) (lf 141303619682337) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846348531) (lf 9002902895471056437256) (lf 16846348531) (lf 16846348531))) (node (node (lf 29139004497941) (lf 8855220860888101011472) (lf 1108019656671527016) (lf 29139004497941)) (node (lf 7986421815) (lf 8043681228427855724584) (lf 7986421815) (lf 7986421815)) (node (lf 1761367) (lf 891801246435426318) (lf 1761367) (lf 1761367)) (node (lf 1702428837122097210) (lf 9076563773175485513740) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10537312397) (lf 8043537104443686584344) (lf 10537312397) (lf 10537312397)) (node (lf 12684992669) (lf 9298113871936450363438) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1071947981584711718) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1071934784022577166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 84122371432583) (lf 3375437) (lf 9002902910864219226148) (lf 84122371432583)) (node (lf 102816082649227) (lf 6715371533333206204444) (lf 102816082649227) (lf 102816082649227)) (node (lf 14564270217) (lf 9372026963314640552008) (lf 14564270217) (lf 14564270217)) (node (lf 16040943787) (lf 6051171642093026263048) (lf 16040943787) (lf 16040943787))) (node (node (lf 43433863536647) (lf 5756068777307456864272) (lf 1107978974741200938) (lf 43433863536647)) (node (lf 3288702993) (lf 9150512888952648220702) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 909801900177178632) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028053) (lf 1107960283043528712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313417877) (lf 9150512881256066826256) (lf 116560313417877) (lf 116560313417877)) (node (lf 8120639541) (lf 9298122875837170237480) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101266) (lf 1157515274120101908) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727329235005) (lf 9002956940865608237068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270353) (lf 7600842268271616311320) (lf 270353) (lf 270353)) (node (lf 12819292335) (lf 9371864822732938641460) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 1157555957527330858) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 9224110708565712601108) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 1107975676206317604) (lf 2885787659)) (node (lf 11879686315) (lf 7896026204447548293148) (lf 11879686315) (lf 11879686315)) (node (lf 1053962173398212746) (lf 9371927887421373104206) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856700463) (lf 9002677715489687502856) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113810124955783) (lf 7600761199080276983824) (lf 1071965570348154950) (lf 113810124955783)) (node (lf 16308953269) (lf 9150368779262130241576) (lf 16308953269) (lf 16308953269)) (node (lf 50033618231379) (lf 725160913262510092) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684415537855774774) (lf 6124985642184786214924) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1677893641) (lf 7600761203478323494936) (lf 1677893641) (lf 1677893641)) (node (lf 1414197357364871227) (lf 9150485875051465343020) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564368585) (lf 1157559254585868308) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 9076464695083194810382) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12081004709) (lf 7896026202248525037592) (lf 12081004709) (lf 12081004709)) (node (lf 2105535) (lf 9150512902146787754038) (lf 2105535) (lf 2105535)) (node (lf 1056861) (lf 1157560357452955718) (lf 1056861) (lf 1056861)) (node (lf 3473693) (lf 9224137730163476873236) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p40821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c5824a599622297400883a514b2096c93a82ca96f31ee445b4b11874e2c3c5888b0d0b6a15ac544c1b714fb180c3fd88cd1101175e0ef85d714fa2a161d381b50ffa1ee4414831494fb298c06a8a5a8baf2bc406a8b0887df07840c492230ace181c30786190b06161c2c4857d03aa0f141ed83e107ca0fa41f7819702a229f454285d70f221e5463145d7951216bc2eb8bd924da2fc2544cbdb24da2fca542cc4d17ae2fbc3ca926c94fb307c3ca8c171832306c53ac5af0bad0fbe1e283ef164a2d0c58a8a6107421e541ae8a6da48206d21f7c15f07f60f141f78a7514fa2a2c5448a850f220d7412681f514da0e7c12883f504ee20cc466881e87df0fec1f781b50ff61ff43ff87b70f721eec4408879104609340fa8b790b76148413c8b7d16fe1e549054b7996f6305c5d1825104ed0fbe1fd83f707de0e841d783ab182e306460f8c2116f216ec93581f50d96090c931876ca54716b42e485cf134226742ebc5d725454aae20b80c8878f0f1c936529988120fe4067857f00224aa494c898ea553096c10782ca86871e5418d88270f6e20cc45a83f506861c92953c48d09954a96107824a904b20944cc52a38ad213fc3018521254322044668876910f1ef44438602a53b0f6494e8994a53f17d41f5529d878a0f7c1f3899313524a6e3c8926ca53303544cd929789d610d423048258b6e209294ac435008120863cd879d134e26942dc83ad0d9e15bc291827910f222e44105293a4b64a460618420a51f0efc0ff824c90cb16f4412c279090a20944448864a51b0d6437c928b87ea47e4944c831250f236446b47e791821f9a942c78f0f321e6c3ce89a9134e26941e9928387520d7c937c6d124dd4a064ed80d5142149fe37a86f9146d49b61ce835907ea49b418a527d93d60354518527b93ae03544fd5279802249de1259275807e1182939c9d501aa27c2938c97501aa25fa937c31b07ea49b641388cd106549ae3ca852310ee1edc44088b50c06153439252698caa19d2933c98d0756105c4cc85bf037a49963ff87bb104609e2931c38f069a4986363830ca4bf1954339525d82b207fc77e525b85e20ee40fa92599a0e341420a525785e20ee40fa8296a49b0e9c9264da79b4e36a420a525583ca488c30c8414a4a707d412652518d7e18a2927c6630c5149361e385ff8bfe0c52925c63b0c5149261dc82f10829491e0f28188a48b19543145243941603544ec4aa5954a0dd44ca524190020fd43de88389ac735846b18414a47f27149128b44a47b07840f2898aa47736ac6d68414a47300fc008432f865e48de11b81fca4630564918815ea46b2afc912898ea36b46d43f35233890211b2918c583244548be1948158a45b35946b38414a457000c914c46b22fa095a913c635043d48960f28587031d488e0f2818ea443000c00080e708d61f463e888c110ad487e31c86370082004290ed1b51019486e8d9886e918b21f44625219a41e210290bd1b70a1148563198628a3ef0ebc8fb52138cbe4822908c0e7101e483e45587d2a41b199423f520b8a8a150430152098c6218a2903c83f0f4e215c23552058ef218c438d52038cc647fa900c001085547fe1ca826aa3fb196c31451fb8fa61eac40782068eef1e442f08776a3f31e443bb51f78f2617041fa81bd106623343fd483787ea227c4508836a3eb14bc28a51f390de230e45588c2a3e3023414180c4a3df47bc77e832d1e4147be19583291e192266361862890cf226446c8866a3db0c1418686c30d8e42341949032a3d745f48c451e9865207fa8f3d1d323cb463440b51e3866e07fa8f0c6310e2d17fe41388290f6e1ee441987fd07ea17fc0de51df90221fae44987eaa3bb1e7c3cd8799191219f464151db85460ab469e4b318c3a104c20880c102592cbe3cf879d16622c943258b2ea37f46fc21551d990fa21128ebc46f23ab45f412c47b5902a14243da8874a3a7020c1508258a3a3118420f51cf802200d41254c958f3e1e7464a481d8f6a20728e6c81b239700343d7c7b10f5d45be8b7842aa3931ed440a51c7902a10bc8e2c7b5108d470e46087d0a383081c8dfc84510fa204a8dec44b0839303e3cf879d0c9e194460751bb8a1246e68db842e992b193c3288c94a36f20fc8dac8c110d946ce4558858a3631b1c314519b8f3e1e6c8cd51af891a10828d6c86f0a0d468e3cf879b23451f8e45f87e2a35718fc60851a98c5638b28d3c87d10e546964498870a3470a1433851a18c56386a8cfc033041146761518254a337122c337519980560ab410551979c72128c6ff4807917e201a8cac8bf0f95464e006885911561ea28c8c063025d463e0908035011204228c6d153040d462e37c8bd0a313021c23651878df2461637b8c86a30702248bc51818f3a1e6c19586e8a2ff45ec237517d903645ee43e885aa2f300f400851778f3e1e743cc8b6f16ce19f457f5175894645ce2379171885e45be8af8856a2db1e743cc85570e2103ee07d8010a2d702248b4c0350021459e0448010a2cb455412c51638f4e20341055161903609628afc8c1107d45764558818a2b700cc8ab4b8d8f3a1e6c5c68bb70da22ee28acc55d0e21455e1059155902e454e460880ca2a3128c217514f8f3e1e6415e869ca29b00cc105514b8f3a1e6c3cc871505fa1ba28a4c6390e25451e70f82a31b71) (ReplayFast.packedGroup 6 0xdcc3e089c310fe15ac20b86030b6226da2ffc40907f2033c1b7836906ee2c442ff8011041e0b4c165865f04d20a1412345ff83be49cc93d83c72485106e06781e107f207542fc85f30bda18142ea840d0802077c20d8971138e26fc4de87910b6a29d40db89bb0ff21fec3e087b710f62204301920b0ad616444e187330e6a2c2c4e2441b819e07841fc81d50bf217dc2f985ed0c12181c204835703be04441b7836908361c64534819f0bfd1c6620483f90e32003c04b8b0e8e330dbc20483f9035a17fe2eb92a90021106e0ef927d24e249cc93d83a7079e17fa0e9c3ef0092011402380cf00861c641f083e514ca074c4da89ad01aa26e42fb84eb03262fc400884d1244e01020e9ca650e320fa41f283e107b60ffc1fb83c507de07840248045022e077c06780150026005c0e985f70326065c5358a1f1412276c4fb8a170f221cec20d885f0c42283c50d86f51475283e2c0857b142629d450a485f8bb61e4427684e91432283c33e85b10eea235c3e0885f0909106e2e785d3083529ae2758bf123dd074e38c81d3008a0fbc38c83e5002e00540ef811507b6490c1f0927b07d249f43c883c724e60124940804307f629941ff81c90222004c0c9819716fe15e42c2857f24fe1c546268481249a06fc0618a6b04c6115c8d78ffd2016405412884a5244149362bf857924863c8c22b81f50a223d2c53582631ec23cfc2a4825113c52dfe93e927b0222033c5bf92791832487c27886f51899487e38a921f0e261b0400884390ab931366268fdd1e1e07d40644c4d82ae10825bfc73104961cbc37186d90c72089438d84390a2a1572532c71907d20f941f083db07fe0f141f781e100920114023811503be00540098a65136a25c44e389b3136226b43c883a101aa06d44dc87f90ff617dc27587c10f6e20ac41983f506ba270c1bf85850e761cdc31089bf0b8e2712532c71907d20f941f083db07fe0fec1fb83c507de0124022811503be033c00a8013008629949208b7f07d20f941f083db07fe0fec1e28c4ca48325ec50f8a0913ee1e441d081b50ff21fec3e087b7105620cc1fa835d14360dfc399873b0e6e285c50e86e10b8e1db2626c1df24f64a0493e924324e21e441d081b50ff61edc41983f506ba3064126858506561cc260cca2d01aa279a532c71907d20f941f083db07f60fbc0248045022a077c06780150026005c5328a6916ff17dc5bf4a6994d2287a5bfcb7f189a30628f7c4cb09a219748f6c48b08f931362758099182d30662bf84eb035a2fcc60bc45709952fce238842097e310d40084b7f80862dfa5f7c4cb09a2197434e4b7b89d62dec2304b7f89d649e4007809909962dee2198225049529960ef927b248649c49398a5986b2493238cc3ef03c201240228047022a045c0ef8111019e005400980170086075430286070c12182c2f685f30bee17e452c8193032a2dec1dd84150e3226d44e389bf137a26e43c88a7501aa26ec4d6815705d24aac0e347198776105408880cf24920bac940871914ca0bfc5bf8bdba43e1c42532ca6517b31264064471985d6490c93e83bb24f62ca493f8a3a8e2b1c54312871894770c348f686bd0d8e1cec39b876d14752dee0ef8b7b135e271c4dc89b300221e4406a83c7135a26c410c8bd786aa2e8e361830a96f72e8c5bd8b109747077c5eb8ba314cd2f5e0ef927905d649cc92183c724f62e8e18586c316ff0044109835496f71cc439786b70615296606781e103aa17e42f985ed0c1618142ea83ef008a011c08b81df002a004c52c8b7b12e2271c4df89bd0f2216d453a81b713761fe43fd87c10f6e21ec4408603241615ac2c889c30e661cec39a86e3136627141d8876c96f7005c0098015022a01141f78a590222033c0f081d50c16492459585f703be2dec175927114d60eac93281b496f7010c20a8b7b002a004c00b8b7d86463bf25bdc33304992cae04580c496531cc4230872f0db22c4e31b871a94d7272406a89ce94cb1cc436591ee94b3033c0f081d50bf217cc2f685d507de0114023811703be0054009801714d62c4452c89af12e2270c4df89bd074e2992588c7910f2a290a532c5b5036a15ac53e47bf8f7e222a52cc0170026005408883ef019e07840ea860b14b217b45324b0f85960844224846094d7033c0f081d50bf217cc2f6860b0c0a17540ef8a6b135e25c44e389bf137a0e9c0da87910b6a1fe43fd8a750f821edc4dd887b1102482c2c887330e761cd44d989c5076e2c2e36f876c94d7033c0f081d50bda182c0888a5914c929a63c88a6793ee27bc1e38a0894cb05640d6808b24ba3bf452ec2f10522105252cc1e1033e175c17883b30829175e062925c87df07840248047022a045c0ef80cf002a004c00b804307de0d5c1fc8401081210341b8837506d60de40ea85d50c0a181c30485ed0be617dc2fc818b14ba175c0ca815314b229941e38b1d163629d458c4a6596562cb453a8b2894b32c3c5858a751619175e0238a5d009204540ef80cf002a004c00b85d714be06b452c8b0714c20e9c58881b494bf003c04b82cb05a218d41114a5d8f221e545b74a59808e045408b81df019e005400980170086175c52c8b11036a29ac5328a5d14be299c2b583cf06861b4494686cb14d219e43b6839905a12c4600a80170ff61ff43db87b9106620a41fa83151626)) (q (ReplayFast.packedGroup 6 0x4c00b836f06d20dd41bb8315157e48ac77e823703fe25fc165522b822234060458499018d25fe12d897f03552afe0ef8a19157e03441e6896f1322272c4d24abf931e25d44ea89e71513072c4e5c3a70f2a29b219fc0d501a6263a18ac1b706ea0dbc0ac41b783a601240228047022e077c00a801300860c540db89b5154e298491181cd0ace160c2c48b3b168616ec3ca8a88836f0c540e98045008e045c0ef8111019e00540098017008648944c580d101a626b44dc81b7067e340c77e8cff03fa07ec53283b905d206ac3d8c3d908290cfe0219225131626e4275808b018e0cfc1fe83ff07b20f7c0d589b10bd217140b986210af226f220dc6b90c510cfe59582e90116031c3d881a6836f48944b8815b082e26dc2df81b70ffe1eec4318484862b074c0248045022a077c08880cf002a004c00b841b062a265c4bd80d10396073406989db142249049158d031a023bf467f833f07ee2afa19fc2eb067e48b420a89cb05020ecc165820d14cd49064bd8159245648b41fb83ff07ce0f641ef9240a45b0cfc92d89caa4570bac0458b2b0022069c3a3c3d925510c560e980cf0e8e0ff41ff831514ca0e340d54b0b801e06a218ac315002600540e987471616106c024804500860d4c1f383d907be06ac2eb81a7001e0264782922b0af2161422b87151e063c3c252854f145148ae2c58043008a01240e98353002a004c1ff83fd07f6000c000824b058e0844785922b094e1154237916f1e052df641f842c9617022c1c681a6862b1d1c1ff83fd0836074c02480450086056c2bf8b0b001e2df41ec81ab0b860c5427591ef8bd2188218ac41b02b6074c3a380430026011402483151616003c0458b7d07b206ac1ef809724ae0ffc1fe8115002a005c0ef922d0bce47ba916c52f0b8615fc0ef862108aa15748f7d1ef01a627ec0b98a28a3df499c4b74b7d8afe0ffc1fe835309d62df40d585e90b8618825bec57f07f60f5c5bd4b0b82b6069c1ec91ef06a51d1e18a841b03a601240228111002a004c00b80430e8e2c2c51d8b2b1a0633fc1a98b7d05d610525bec315002e1d1c0098015022228ec5958b7ca457188423085e70891489e2bf853c86a70d4c5bf4a3b85e228ea585c747062a074c0238111019e0054009801700022c2c207841105e22cac77e823514ca3bfc0d5837b07263c048f3c2a123cd2c2e51d8b2b1a0633fc20a83b1035629962758b0a947b15fc2104a3b83ea0ee460c4747862a106c0e98049008a04440678013002e010c0ad8a65147a489c0d581a70b86003c04b80990e8e17a451d474782b60bac067874704992c3e2f386208e8f0bac165821105a2170c2bf833323e214bc2d5865b0c521afc3a3855f0d3613dc587522785d6005c00983b106524962910c7430ce928f6088815b14ca033c1a98b7f147a06ac0d385c30bd2026451dc3291a0e341451d4a3d8222056c532857f019e47bc04c81a52442103c20883291e3214bc29c853b1e3628ec39885f50bde0bf41cb871514323c94791858d24fe28f2910c329049947c6305860d082947be275857f14d72fc42304a658116105c0634a598bd213ac2388a6492ff47bc2eb80d312fe13ac535497f92fe27c45058a5913f547be4b78993132a29644c84a6b8bd229aa7fec47114752c2e2f485d714d747bc51d47b1890209b400a801706f60ecc60c91f1245a48ac3d88415091a35ba3d8c48d1ad90d4e06a80d324690c5620d815903a6011408a81df002a004c00b804300060c541a9829907b206ac0d3858b0116025c04c925d1e023c14136825510361ec442d8b0b08dd0d4e1ff83fd02b2033c535808b013234041a9838d1ffa06aa535c3ff07fa033c0d481a707ba29ac2758bf10bd2132c2cc91ef97e615fc3104a6b86a61e4493e4315883605640e98045022a077c06780150026005c0218003062a0a641758a5d0116025c04c8d031a02497467f8f0105963c141368415041a0ecc12a81ab1036162c3d8885b08de034c4c98995078e264252ec2eb14d50c560ac83150116340c77e925d19fe29727fec5e91476175e2e185c508410c560ac81110352069c2eb83b305e20c546818cff082930666af8d5d08290c560678111018e0c5460bc4f117e217a418cc47109950c560ef927124e60e9c0da87fd0f7220a418a831906be1b2c60c879d0b0a1cc2534c3e707b20f7c5344b7f933603444ef420585420812585c0d3253a26421a9c3c503be49c49398353074e06d42c287fb18321edc1af8ad390660fd255fc3e707b20f7c9208a6894d74a940084a6584960b1c267482382e627ea1a9c3ff07f60f140ef927124e60e9c0da87fb0f6e20cc1fa835906be49ec60c872f06a6092a19fc2eb075606d43fc87fb0ffe1f043db87bb11ae20cc4118277049e0b2c168820d0cf21a644fb8a1f0f2247e419f83f4947713ac60b86209433264c06889d68e33105c066441b8086106a2ffc00f0132132c2678633088d106e91183ef8b0e160c20f43cb879603540698abe87972b4c0688ba083a701240228047022a045c0ef80cf002a004c00b804303c20fbc0e9835707f207542ea85ed0be617dc2fc841b032a064c2ff89b5138e26fc4de89b30f220f2c39d871906da0d9c4e189af0de60e74507c77310bf4a241fa4719938e1e444de8a7513761cec1e589b10df20f1c3b989af11ae) (q (ReplayFast.packedGroup 6 0x1b8c2ed872f0d961b8436f86f1145e28c45058a270f261d821e2c1cd01a2077c06783530dbe278c0b98a19106627842b483c50f1e1e6c3ce89e913ce0fae36785b9079f180c9508522878b13ac3d889e514ea1e4c3ca89e913ce1b84398435d83be044406783eb06ba15e42c2857f133e26944ce879510490d764bf899306ba266c36f899f0b66269437b88231326267c4d286f70f2a13ac17583bb03c610543d883e713421c5453a86d913390d764bf899305d60f143c787990f361e743cf89a9134e26944d185e1079e0d7437a867b23f2235c3e0883107ea0eb4929898c878b25fc4c982eb0776078c20a83c507ce0f644d489950bc2209c46489a50dea27244ce856f10421dcc4d085c9161d1dce3c885af0e76180c3c0877293930eec0f185cf02ae1b640e3808b243e179c0d748c98f221cc4371872f0d961b844ce86f1134e1d861d187370b721d82413c3bb03c60bac20a83e713521e444bf8993133e1be42ed87150db22674412ca751342066c52e48218bc21e4427884f71332268c2db867b0c0647e43c0d28710fd1b661dd81e30b9e055c0e3808b082e31322edc2eb0e621b64397824b04221c6a1f5c1df0222033c1a985db0c0e18642bc85850afe267c4d2899d0f2a29d44d0882107d6084e0cd821287d726944cf89930dee1e041f54821933a078c924898d033a066c4ca8c17073e20921f5c19d07d51e06275819b182e2fc4626878109a1176e27586df133e176c41389a50f2a20cc4ce8a7513421ec41ff882125262632419c3bb03c6173c0ab81c70116084e5f8801104260102413c4eb0f3a1cc437187b10dc226744d089a70f2629d22edc6df133e264c2d989a50dee176c411c7990e2a272a2edc6df133e16cc4d2879509d60eec0f187b1134229d44ce85cf02ae176c0e387e99476022c95547b183c620ca2edc4eb03c6173c3108a61253d16ce27581e30f3a1cc459486e30bea0f4e21085d30c410d6602180170026005408b8115008a01240e981b70742077c06783d30396073406985b30bb6159c30c85790b0a15fc3f487d312fe0bac0f1882313fe28dc51983590f2a1b4c1e38343141a0e6c3d8482385d6078c0b98a0313fa1e541af88270da629d420a926b140216dc52c89f88fa728a44bf88228bb70bac4e485db09d61f4c36f897f03c623244ff8a370f2a0f1c50683b507b210543cc871514721bd44e548c982e6280c41388c90f32281c38a89d58de6272e6c181bf1a5123260f1841507ce0f6450389f50de61c1450088338b9247ba413c35f0f2a0e6c1e183f5140a20cc36887b7104e0c6a2edc2eb03c625fc4fd83591396176c5168795078e282c1da84150f36232451749cb87ce0f64518929b141527264f886df0fd327cc0b9897f13d91f4e27582eb0f3a1cc42ed897b0e5e118435b83e707be2c4a2d9c0d103c6077c067835313aa16cc2b386070c1e18642bc85850afe278c4f389e10f2a0d7c3698a7524d627942db8ffd13b916ce27580d1039a072c0ef85b313ce1e541af86df13c605cc50c87e90fa61e6c4f488c9875249ba3e9c1e30fa618823f4c5c90b9e279453a89e08fa70d7c3ca85e90bea27944f586f30e0a27644e582f113920e9413cc3f510661edc40f82788e0b0d7c3ca8a0e8dbf13ac21884608b6703440e681cb03c6077c067879d0e6225ec39786cb13c61bc40b98a651432279438289eb0f2229d44f086df0b6627a21e9c043002e005408b8115008a01240e981b70742077c4c883d305320bac94e897f13261f4c2ed89a48fa706dc0f181d3008a04540ef8015002e001400180010f2a0d7c1e388c9132a039c1da87d3082a1eac3cd87e9134e05dc1d486d10ad60d0a4bfc2eb041a092a464c35f0f2a078c1e38995076a10543cc879b0f3e26a44d389a3079e1bd41d4867b10bf217c3bb45db83c61e74947841487a726440ef80cf06a648d41e985670af216142bf899f134a26743ca835f0da629d493589a10b6e066c60b899887a7264494284eb03c625ec4cf8a5f07a626943ca897e87a71cc439786cb0de21c1453289a913421e442ed83d314ea267436f89a70b670ea42d987350ec31dcc3b088d711b22322530c4eb033229aa52fc4eb08c210d42198b7b044a0bc40ff824892ff25fc951862092ff0d7c3ca85d50bd217d44d089a90de60f4c4bf89cb132a283e1ce873b141d272e0f183b507ae10524bfc3d306be1e5417882f9131a268c1d2867d251525ee27581e30bde18842e785d308410e9e29d815c8743078c0c4922502a6107a18ac3df041a2f5a0dbc1d300920114023811503be005400981b706ae0c541d089b5154e29841b8837903962c1c4e58b4287430d5c1b7837506ee27bc4cb897b1512286a18ac1b708120fe41ab81d3008a011c08a81df019e0054009801700860c544bf898b12e203440e580d3135a26e452d8a6d07420e9c1d589b3135e26ac1b3837304b626c416582d102e618d434c89bd044615e42f784310ac6003c90f4a5b89d6103420487910f2e271c4e086990d6925fe206840b08120fe41ab81df019e0dc41b5837912fe296c0e580d314c6297c53281a894c72c245a889cb14c5296e5238a85154125fe0ef897f01a2072c5788a5b13962bfa4bfca4715422acc5518a9f074e1e541e68a6c862b06dc206840b08120fe41ab81d3008a04540ef80cf002a) (ReplayFast.packedGroup 6 0x3ff44db427989d610340f185cf0afe18843d885f50bde26fc4e389bd02e626c41b68367138626bc379870513660e841a1421383ee077c08880cf06de0da41bb821306a6072c0e680d304f227dc5088a1b02e61e5450a8a67087a0d0e0cc801084f30ddc1b4836f081a0d5c1e183c5078e09e437089ff13e628dc2b786d306860e944e883cf073a096c50643cf881210041fc82cb046e4a4414b43c786ee0da41b7840908020fe41ab89f113f628b451387950ade1b4c1e3834314160e941e789ce878b078c29f81730dc227ec4f68a030ade1b4c93587950b5a16dc36c89f90bd23ff21e1c37706d20dbc20684090802078c2e7857f07a60f1427586df0c4227fc4f98a370bea1e5438a8a39078e1bd41e18a0c878b0ddc1b4836f13e227ec5168a290f2a0f1c5058199078a00421e9c57f0b9e0ddc1b4836f081a102420081e30a7e05cc4fd89ed140613ac3d88621140217d438a8a070de61c144fa83c3878606fc0cc8f2317e2004411b804086a7033c1bb836906de102420083f906ae077c4cb8991132626943ca83c7154a0d4c4ce856f0da60d0c1d2898d079f1d1c12d82cb046e0a5c05b801086a70ddc4d280cf06a606642b58011133e0f1621c83c48787173c0f181c7033200443a392aa86a7173c1bb89a506d2264c1b78991019e1034204840107f20d5c0ef819900224a64107898d05960e941cc83430d961b443b689a684270da40fb833f14322dfc10980d102e6276c4f182798af21b7a109c1f7067e2dfc1b48a1906ee0dbc20681df132e26444d28795078e2a94109899d04f215e44cf8a75033a268213cc4eb12f61ec44cf8a751341084e19f8b7f0afe29820fbc40d081210041ab81e303be0dc41ba836b06f207dc13c81cd01a60d4c5838b15168605cc3ca8b3d078e15f4592818b02a62cec2b786d306860e941098aec86a70de41b5837506e210341ab81e30b0e062c0a983c309d61ec41e98353161a2d745ab8b590f2a15bc36985af079d0f4e0b98b1d160a2c6459085af0ade1b4c93543c3881210041ab8b5116122c5c5a587950ade1b4c1e38343164e0e941098aee84f30de41b5837506e21024200835703c62a9c5508aa31566161c3ca818b078e054c5528aab0ade1b4c1a183a5153a084e12d81bf03fa0a5a0fbc1f7154e034457a41f783ee078c0ef85870316054c10980d115e605cc1a98af8842713ac3d88ab315562abc1a9879514ea2ab20fbc1f701a2034c57b41f7953e03545544189836e074c0248045008e045408b81df0222033c00a8013002e010c1098189131626d406881cb039a034c4d689b903ee09e43c7879b0f3a48fc4e183c307d626ea1e1c1571a06357c1cdc29303f509e613c839b13760d742bc89bd02e629d44d889bf033600441d0c21925290e6e1dd84eb03c6173c2bf81570c42071c2f7808b137a05cc4d883df082a0ba495541f7935e07dc3c7879b0f3a48fc94189c283ef26bc4da84eb03c609e40fb89bb06ba159c30385790b0a26f44e1817314ea0d7c36989b1137e49ac1ef85b90b6e27144db83c308e2105426584cf08661a4c15b86290d860d521aec9bb09d61ec41a989bf14ea26f20fbc9b50afe07da1a9c4eb03c617bc1e9427989d61e443cb89c713821a6417786b483ef26bc4da84eb03c6173c31085f50bde271c4de879102e626c41ef81f7082a0ba44d583a506a6270c1af827886a7173c0f18353082e071c1acc08b01910d4e29d873083ef26d41cd83bf078626ac91f8865082e26da0c4c1e303be033c0c49223244a05440a985670c0e185c30c85890afa2a9c5838b3b16862cf406880d30da61e541af817314ea2bd459c926b162a2cfc2dc85b707be2d1459b83c308e2105426782e90d320adc0cd81bf03ee0d5479086bd17b5084e0db81e303a601240228115022e077c08880cf002a004c00b80430742084c4cb80d10396073406989db14220bac1a983bb06ba10541ac83e707b20f7c2b38a1f141227dc0b98a150aee15ec5098a1b0dea1dcc50b819b002210f621e83c5841e01021aec78f0f361e7450e8a1b06ba055c1f58a1286bb0ffc6818a3b01162f621acc3bb05d6078c20a83df13ee05cc50a85ef083e078c2e7862109d210721a9c2eb03c627bc5348353082a1e3c3cd879d143a4a0c50d4353876a0f0c50e8793062a299a109c043002e004c00a8117022a011402481d3036e0e840f181df0222033c1ac83bb06ba072c0e680d3078a159c30c85790b0a15fc10982eb0fa610541f383d907be1c5437085b313fe28e4506927f0ee628d452c83528b670f9c1ef871516220bac0b986d9140e280c52c86f306a7066c626421381a2077c067835313c6279c4f081730f2a286453a821313c90f1606981cd0396077c08880cf078a16cc3c7879b0f3a17843b086df145a28bc51383eb8ade0faa3b0c97f0f3a1e6438a876113fe28e493f89ca8ec31e743cc8173140e275450146e193fa05cc51945e187fe055c3f48d028b670bac1dd81e3082a0f9c1ec83df0b662c442f086df1462282c4fd8a2d0dea2724513856f0ee628ac2e485e70c4213c451085b70c0622043db8861090917861dd81e305d610541f383d907be16cc58887d309d61ec42f086d913fe28dc51c8a0d146628d42b7927f0ee51b660b989fd14ea28022f0c3bb03c6173c0ab81c70bb7022c0d745b38e62)))) (q (q (ReplayFast.packedGroup 6 0x192c32887d316d520863cf879d0f3232b43278b6f0fa71eac3e1c03b00211eae208840d239d0f36067835b03ba1e7c3cc878f0fb620d408e83f512d20f3407a8bce889f055436f43f383ea0ce218dc09900210c5e18b87990f3a304c3cf879b0cde1f4c3d5879f0f360c5c337831b0f321e746098c15104204e41f986cf0da2300c5ea815502ae105c5038a8317f207742e083af089e1edc3fd81b8889f1e643cf8c1109c61e7460983650f1e1864305884b116a113c393854f0de2157c60543f3904204e418d87990f3a304c3cf8c110f3630543c7861d082610443e18a8303b617041d788190eca0fcc1b183651196234c5918a070f6e1ef444d88010d5e06f427184e7013a2fe44a6806f02611f0e41081390f3e1e6c18b866f0ce20c6c3cc879d182630443c788230e5222d445b88bd0f6e1ee43de88cb113a1fdc4128a0703ba061402187c3129a0b9c27386ae904b1e6c3cc8c150f1e054c0a88c0317aa16e41d4c3a90ec9208e1b2835f140e05445ea48218f561e7c3cd83170cde19c43cc86130826101c41088231506030c0e3482386361e643ce8c130f3e30443cd8c150f1e1864209840d0b820ebc3b2881911960fcc1b183650f6e2c8c503889b03221abc03784e317f120863cc879d18261e6c60a86190c261b2c367853d180520661d785c10e521d9445a87e9919a232a3e9c56f0ae6300c20b8bf88f8718742098411018204c23d5c79b0f3a1eac3d8c6bb0a5a1b9a3d5c7990f3a304c3cd831b182a1e063668e2e8d471e743cd8411081a18a4374863b03ea091218dc7990f3a304c3cf91aa862f1e643ce8c130f3e3044208840d07fe188c32c865306361e0418b864d0c962c8c5fc824d048a01a4112916b05a10c5e18d83170caa195c3ce86270f361a8c373852d1c1638cc3cc86130c1616ac70d858d18191e063ce86270f36196432a831706361a8c37386570f32304c3cf8c110c26182c2088407052e19dc20b852d17f216ac3258c0d0ee738cc705858d1c350c6e3cc879d18261e6c60a86cd063517866c1871d1aed0c6e18d879f0f361eaa18dc3170b12178218bc7990f3a304c3cd8c150f1e04e418b81e90ee62f540ff86d107520d7c333831b17f620a42de87b9119e1d923b9c329062d1b4e3ce879b066e1ba218bc1390f321e74609879b182a1e3c369877317aa1b441d4835f0f02199c5fd85bd0eca233c3dc8829062d1e063cd86d30f3e1e02369c6270f3a1e6c36986e18a761b9a369c6590dc21b4a3b9c6570ca61964313879d0f36186420687b10dce1b8471a877322d606fc911815a8f631e640aa81570f62281a370c1390f321e74609879b182a18742098411081a1b3c3688c0317aa05540ab8a07150607741b285750b820ebc0dc87fb0f6e1fc40c280430dc21ec63cc879d182615d41b2813903ba1e6c60a8a830b820ebc0dc87fb0f6e1fc40c2804311021e7c608878f0c3a104c208808b00221ec43338bfb018e137c097860301e603bc60085e315a11ec63cf879b0f011eae1498781893219da351c40d080e0ce418446a18d46188c35047738f321e7c608861d0c1610441ff867905a2133c5cc867f180117863cc861d0c161dcc2f080111bf6024404c8d53099638442528c008ee735fc3cc84070c26104c0e38a830ee61b4c6928de100fe006430e86190822007c36f8a07028204ec601800d0a7a1ea436487ab061a20641bd825704da02940fd894d00c204c23b9c799080e184c20981c7150635fc30c86df140e0504601853d07261d86364830c8dbf1864209840d03191b6604980108bc31e643098413080e1b640e38a830bc20042369cde11a4a1e6420884070dbe368a2f0cd250f3218742098411080e1b4c04b80910c7604b42f08223129a08e4052829716ed1b663cc879b182a32fc3c781390db22a0c2e083af0e8f06e440087bd11a61d92382c09700211b660df8d250db21e6c3cc8c1508220ffc00883430da6025c048819b17da18ec60682250e720b4471f865b0ea91b86098894d009e093459146df852e09cc5bb46d9807200f42f046d39b8a1e6420883ff012e02446f08d5305960a845cc45e19aa61e6430e8413082233c4097811312990e76362839c8b6f1b1c1cb830c8b67021423545ad9c06128c71d45898d7a46022b5c091035d09e613c85678f3e1e6c329866e887b14241f5c00d10e2224c3d643d38c621a6a1e7c397034d0f1e3198448878b09b41ac43c380b60e9640583a1917e1f0a1cec79b0f32169c3a8435d902a4714216435388220ffc01f803d059509e60fb8e0f04f20d4c0998d7a86a7108429781371c3d09e63cf879b0cde195471d86271bbe021c33b826d04aa20643d5886f04f21ea41a984210a3214bc1098e1e86a738d43cd879f0cee19bc3118d7b0c5e367c1498d210032003400f835306af02440084353803e10441ff8d4f05a200ac0108dc119da08e411042798f3a1e6c37385190a7614b46bd8e1f048704d4109c58d0a0d07de3cf879b0cb219ba0e9c7990bea18820dbc2f124a5062617881f50485045e56680d515790456305879917dd011e0248045008e045408b81df019e005400980170086074c0db81e303120d5c20681f70426262c4da80d10396073406989ad1372296c13c89bb06ba159c303860f0af216144de89c302e629d44d889bf06ce26bc369926b0b6e) (q (ReplayFast.packedGroup 6 0x32b46318c8719362f44212867f1bf10ea6368835f075217f439445fb8f3e1e6426f84d519090ea636883a88ae3187430c853b23a115a63cf879d0f361b9c290c6270ce10fc63cf879907e2192c4a643f18f3e1e644a18c5e879310442069252833b193443241978f3e1e6c33840f38c32182c209840d07fe488c01a81d48163262c28c879d0f32187420984110932107c05880f303ba077c521896b00d604c2079c79d0f3202c428c841f1316122c2dc81390c3a1864305840d01e617ec2b485711936290c2b1855d24461b04033806b0a2a00444b58197033606940488ae91532310c26583c9075e06e464387f901a61f0440181ce81f7236440140f38f3a1e64058879f195a262c24585b902721e3c30e860b033a0fc407d80f30c0503ee4c5848b0162146420f879d0f32187430c860b01f6329c0cb8ae90bc6321c265809109ff004401a8460832f186420681a1032e00440ad8067244503ee3ce87990c3a182c2ec85dd190e2ba426580ff01f503ce26c84e701e6321c4b584cb01da00421f8c5b902721e743cc878f0c32184c30588810f6e21dc46585210ec613f439985ab194e13fc2ae8c9a833b1e743cc85b90f1e186430583af07462a64621819d032a0d0c6538ae90bba03cc3018a751102326c3db88770a4213f42ae40f38f321e743cf8cad0c3a182c26c84e7190e25ac07984ca8163146420f844b1316126424584810b7204e43c786cf0ade148c43b88790f6e1ee444088cf0eca0fc41d783ad0dc21e3c6fd8e111a4a02044c9846b10aa215c3d187a70f9620fc90080b09327127425086029317146421048a79182229a4bfc23903f91b863ce879b0d7a1b824bdc13112d125363288b6a928719345a341538f3a1e6c0a981510ddd24860298ce89237014467448d78822103420383ff006e4952464c79f0f3a1e646568a4116d6317c328805519d122fe29d842090e338442c68e3e90cb013c67448498c3a104c20880cd0196022409748358cbe453a419c61d0c321044206806924ed20c601f824a90531874209841100da04c2300c3990ea502ce3cf879b0822101c33b80b30c0207dc413c589052d18063cd87990f3a31b463786cd0c0202cc3cd879f0cee1e643ce8c6d18d60b840fa8b490c9a38ba300c0b30f361e7c33b87990f3a31b4637861d082610445ef81bd0da2349417082850ace07f43008239026233c44ac81131aa6209604887c28c0338d46f0879908220ffc1668dc505462eba170c79b0f3e0b8433b41bd8f3e1e743cd86e90c4e19ba059c09d0f361e7c33b82930166010c0de82870f3231ac3c7861d0c1610441ff866f0ace195c3008a8f017a25640ef82e709ce047c8b587df05a2133c3de8baf18ce228c33f86aa879b022c00841bd8f3a1e64636879b18de103420386cb0da21b3c5ef8c69067204e40ab8155151e28940ed85c1075e06f42ba8365030a0d6e3fd88cd0fe102ce3ce879918da1e6c637879f18d60f343688bdf06b602cc3268b48879b1e6c3cf867705261e743cc8c6d18d61044206824d16921934717866f0c4e1ba404583cc8c031e643cd8c6f0f1e076c2e083af0eca234c3de880103750f363cd879f0cee1e743cc8c6d18de31ac3c7836305ca19341e680bd151e17041d788190eca180446886af0dbb1eec44f43cd8f3a1e64636879f18d6193417283630f1e1864209840d12b2031c27386af113a1ee445b87290ade15d46348a2502ae0642059c79b0f3e19dc149809d0f321e746368c6f18d61e3c30e84130822103420386cb0d9e0ce4634813902ae05545478a2503b617041d781bd0aea0d943fd87b70fe2226c0c2835b16920b9402786af12b21364059812f18ce03cc008435b8f321e6c637879d18da1b3c634840d0f3e19dc14984070d960ce40ab861d082610440c4808b0022031c01d812e85c3104420381f7052d03ae18b816901e204e41ad879f0f3a1e6c3cc878f0c26104c20380eb0d960f345758ae715d2192c40c872914ae22dc0e387b9113a1abc17082e7157602f448d43cd81d61b2c18b816901e205b41ad86190c16104c1ff81d5012203dc1e686dd061a068c41388250ebe145a413c60b0f3a1e6430c87130e2a18dc296855c904b1e7c3ce87990f1e1864305855f192e326c32588238e52208622988bb0b23228442743cd8f3a1e6c35e86e881ef1e743cd86bd0dcd03ae18b813902d205b407880eb01eb112c20f40f18f3e1e64305841307fe138c27284d715ce25a464280f703a903ae30c86130a7a0d6c3cf87990c3a182c209841107fe0f3407581d515ce0b8417282e715762ad448d812f025a02cc030801081d71e7c3cc80f515ce0b6c1738ac9123603c4075801081eb1e7c3ce879901221f4c229884f0f7622ec2c88cad05b60b9c5e880f512d5164630c860b01221e7c3cc878f0e521c9c3788591192e1d7e8bc85628b231e6c3cc82db05c20b9417385910da225b407a8bd28b231e6420684070b2203d44a1893107e624822c8c799081a101c5c88b7507e62c0a1e6c60b08260ffc2c883cd03a916463cf879d0f321e3c5738ae90c96114c357884d117222721e6c0cf09fa0d6c0ee879f0f3a1e6c3cc878f01221f4c2298849109a213c3e087b90f7621ec3ed889d117604743578969195e32b464b83cd01ee1ca4285875d0ebe321465185d90b211f4e3cf87991042) (ReplayFast.packedGroup 6 0x56c3fd806500ce1edc5b583f1116a0d8c39440f381fe1e7c3cc80f31946169404c879f0f3218643058413081a0ffc0088035007207542ae8ae7192e05ac520818d12d614ec49040ff8f3e1e640798ca30b4a026422780ff0021113e3cf879909ca3234227879f0f3210441ff8407081a4954520861d0826018409889690132013c5b58833002113963cc879d0f3e32b420883ff080e103492a8a410aea1e6c65783af0b82076c3678141095306e43fe87b910f2148a227c7990f3e1874208841300c204c44b48cc3014e105c05940ff8f321e7c20883ff080e103492a8a410c3a104c030813112d218643058c5f119201444188ce50aba233c66c40f381321e643cf860b08260ffc07985d90bba321457380ff03a903ce2c58099036206b42c5809903621e7c3cc86190c16104c20683ff03520754079818d089e290409f8be905fa0c0418b816d192e12a43ce87990c32182c31187130ebd03ce2c58099036206a4231879b0f321e7c65783af0b82076c09c81b90ff21f0443d858f09fa12a431186270022182c1ff841303aa1e7c3ce87990c3203cc01e803b1482157438889a28953182c1ff8413013206c40d481d508fe03fe07f8010889f01843cf87990c32104c206818d1a0629043cc879d0f3e32b41b285750f3632bc1d785c103b601843c7861d082610440dc87fb0f6e1fc444081850c06010c08c897a874700d436c437d8f3e1e6408880a5171207d4227807885b314ec37742838bc235fa13bc79d0f3218e41a886c30e25083e3ce879b0f61045645c87f280c30f343cc879f022a254452089a50f321e743cf8cad06ca15d43c7861d0c16104c20883ff025e00e401b806300c207541f88ae71a9636f44d181cb0de21c9c45987c11056083c1658ddb05422f3a107c79b0f321e7c657824f072630fc1d1837c822b1e643cf89691326083c0348c5f09ca182c01a83ff0826075457380370072010c4a88a4108221034122827705962f3c06881151a72476c4d186311a9d04563cf8799041e00dc20883ff006a25a4021899300d2317c272840d048a09dc16580390c3a045213bc1e90f321e7c4a88a4103ba02743cd8caf049e0a0c5c483ad05be09dc08f881f119a1f62107c9930f321e7c4b4861d0822103441884a918be13944db824b041e085c08ac11505b126de00785bd80761eaa254c83313250b664c987990f3e25a43ce8cad12a229042ba81dd013a1e6c657878f190a26dc5e786a101aa0b646a78d41023612a425187dd1a8a1eec2468885016616f430149b78f3e1e6420883ff041e0b2c169865f0d3520c6208840d1061264e3cc879f12d225445208b6b13262324027861d0c3211844d9c00f0f3e1e64305841307fe2fc401e8c85198e07540698ae693271e643cf896916d60b8c4a88a41009e003c3ce8cad06ca15d40ee809d0f3632bc3c786190c16104c1ff8035007200dc0ea8ae71326047c3ed87b9116e268c0b581690de2325c18b87250aba1b3c3688c8d17d2142c17e81ae93271e643cf861d132526be0ee8185023e1fcc45c87da934b00f401a803b1349269e646815717d1269630e86190822103412584611191268e3cf87990c32182c20683ff0ac60d5464b816d062d26760df815a9327182c26d84e1190a4a9c059496b8f361e643cf8caf0f3a32b436786d1191a05545f44967855237024a8c411081a101c1ff9255013a1e7c3cc879b195e1e746568619082610340c6813901160044032806701e6017c01a8b6b07e22b9c4b483631976352c17181cb23ee06fc54b494d83b617744a1ca7d037524866fd879f0f3218643058e230aba233e2a48c9690ef0b6c35748659b62373c1518df88e4302543e145218f3e1e743cc861d0c32182c2098411081a118420e848b093204c42908cad18c625ac2b88b6f04961c8443b8cd910ca33b432986350f4e132c34d48658f3a1e6430e860b0cf221942648c8690ef1e743cc844d00a23444521811311ae0d5c6a04721881a10443ce87990f3e32b430e861908c2318c209813112d615c45b7824b19d2347408988251a9515c632789208a43187430c8461083e14bc20e8499091615c43058411081a148426584c90ca61e9c12583f1081a10443d3824b0c3a104c098861908c21e7c3cc8ce91c5e1b443908c5f12a22d1c5ee819d02aa287a3d3c79f0f3218d4164869c8e431e7c3cc87210c621a743d1c0fd02020042390ce1b1bea1e6430c860b0ab638c42a387208a43187420884130c32118420e84990262107c297879f0f32182c20685210ca61a6c31886350ab6092c1f88df519d2386c718854718a61c864b3805316c114862b8861d0c32118420f84110826107424c81310f4e122c3cf879d0f361e6420687a3049a092c3e5887718be25440ef82e70e4219fc5d58211041a233c2518dfb0da21c745ee85211bfd233e3cf879d0f361e6470886d10e3a2f7470a852183ea148438947218f321e7c62f84d90f1e38d46fc8e0f0d561b4439084a1113e2f743dd8157110a2a2c2e0860290ef1e7c3cc864b12d221dc226886519d921de3cf87991bf63364368805117d205545204865889a128c67047cb9bea382c2518e2c8f4f1e7c3cc8c4b190a258c3258ce91c5e01443688a3102aa2f8a3d1c61d0c3211843cc83f11bea33a47058e2d0946312c5aa805312c517f63cf879d0f32))) (q (ReplayFast.packedGroup 6 0x15c62098619081a0644674817f148915363cc879b0ae22fac54d86e10f3a32c403084130c3a1864206806b0322118452280b109be21241e48b710c9a35dc0bf8ce889bf083c370879d0f361e64309860b082e123464786e702821ae46b98d851ade16ac2c68ca880d71e6c3cc879d196201ac1b1836516e201bc522406b88b2010c10786e10d961e6c3cc879d196201843c786190c1601ac522857509be19345b8806d12da0b9c27385e10e4a1bc42ad8c9d0a9a31bc20b8c8f028235cc2ee8d6a8a9b076c2df80a7023e1f8441e888b0a9a180a2f0c06109ce0b9c3cd87990f3a32c42ba81db116e22f445c88890fb61fdc08f8185014e05046378417191d137e3cd87990f3a32c40358a450aea116410781db0dc21b2c030878f0c32182c6bb8e1b0e52050445b8c8f1172105c4418c6f09be16fc905855d193901ae22c8043041e076c365879b0f321e7465880610f1e01ac037896d16e20b9c273864d1c3637d42ee8e310e461adc45b86e71172105c3ed8c6f014e047a2eec79b0f32186430586f10a8e156c64e45718f361e6454d86e10d961e7465880610f1e104c30c840d061e0d7c3778571148a0644021858f18ca105c0de458f89c6192c2b988228ae31e743cd86e10f3232c4030813f0c7e35da2b7cdf51c360fb62a48c9c836b0754575411b83be034c2f1811b0fae1f7446c88a110061ffc0e783ed0369148e0698aea89cb2dc42b88c648953116420e44858f361e640b68c9c816302c4008444f911220021f9c6b70c510df622c807686b71af431441f78c6e0d520dcc79b0f320b620cdc40d031a01ca0a9c64d06c620dc35740f788b201d2079c0610f3a1e64621864d166902c605880f281d303a448280ad126103a605380a914e502c604c809701221e7c3cd80f7082e03a4058867081d3187430586230ca6133c22240b18822101c41340618f3e1e6430e861308261044203806101d22a5c0e381f70336054c058803900220244096845900e502c620380610c26104c3cc879f01d22a5c0e3819b0f3632bc29d80b11919066e0fb81b900c2104c3cc879f0c3a182c20883ff0336003c01a8037007204b46a9892103aa25a457380d301a232145e782cb09960e4c2d281ae83371e643cf80e9152e06e43cd8caf00220d0c0cd8c3f19461ce471f82d98caa1d520fbc1b900c20b640fb8d2485b301843cc879f01d22a5c20386130826071c3cd879d05b21e643cf80e9152e101c03086130826071c0a9841102ae0cdc1ad837d0022025c14b856886fb1e643cf8a410c3a10442098061026225a44188b6b1192013c4d9435b8f3e1e6420380610c26104c0748a97038e055c30e861923a107de3cc879f0c3a10442098061026225a40dc8cf10226354c04881f7134a00420fbc619081a488a0dcc40700c2184c20987990f3e03a454b81c70f3632bc3ce8cad0d9e1b444d340eb8f3e1e6c33b40e980c21e6c3cc879f195e1e74656861d08261044206840707fe03a4098925512d2290407580b3014e330c0bf804f1a062dac45f8d250da22fa433b80ff83ee495a075c7990f3a1e7c656841107fe101c20680e924aa29041b285750c3a104c030813112d21e6c65783af0b8203ac07f86cf0da232345f4841718be23240288cc30372029409c83f3171103fe075861d00c21e643cf841107fe101c20680e924aa2904209813112d206c46788d2502fe014402780a51afe317c5b58b89082e0f240b040eb8c3a01843cc879d0f3e32b420883ff080e1034074925514820d942ba8413026225a43cd8caf075e17040ed878f0c32182c365820f0eca232c3db8881116a1c94378855f192e152c2a68d1919ca046430140e98f361e643cf8caf075e17043ce8cad0f1e1864305840d07fe010c07f8c8d06b629042ba8365037203a4365837d0166105c62f852d01d61d9440c88cb07e21edc45a87250de2157c1aa8c97006e08542a5854f088e37c21bec061090203a4079c58905c103a60ed879b0f321e7c65785c1075e03a40dd80610c3a104c20880f3016610740538969025a018c1ab40f38f361e643cf8caf0b820ebc02180ff191a0d6c520879d195a15d41b281b9027204fc5f4840d080e0ce40ed80e90376018430e84130822105c1be8969025a03c601a835681d31e643cf804301fe32341ad8a410f3632bc2e083af0f3a32b42ba8365037204fc5f481390f1e1864309860b08260ffc3fd88010f6e1ef442588d3089e1b2c29e80e90166105c62f80eb0ec60bf461f87391946142c64b816b15ce03c40ea81a10fa6114a074c79b0f321e7c65785c106b629043ce8cad0aea1ffc3dd88630ff61edc44080f303b601843c7861d0c16104c2088481083a116424280a712d2159c09680630992004464285fb01d2180c2f18ae6890b120430e860b090a17ec2b384c8889f20043de88d30f321e7c3cd8caf0b820ebc3c787648373076c0dc435b8f361e643cf8caf075e17040ed878f0c32104c206818d12d604e43a340ff8f321e743cf8cad0ade1e6c65786cf075e17040ed8619082610341ad8a41031a04e425440f38f361e643cf8caf075e17043ce8cad0c32104c20680ff008603cc646835b1482113c0c6435b8ade076c1b28141037306141ad81b8889f1e643ce879f195a03cc646856f0f3632bc36780ff01320ebc2e081db03621e3c09c81b90022) (q (ReplayFast.packedGroup 6 0xffc0aa815103aa323c54d8aeb039a16ec301405f80a601843cd87990f3a32c4632864b01d632ec0358e2f1b3a138c2b980650846114442888891072017c3c784130c3a182c20883ff06be0c4400881d501162bac0e5812d07ea0b9c4b6418f80d638bc6ce879b0f321034203831280a71e6c3cc8c6501d6104c30e8411081a010c097896d00a609345b8417d9aa6352c38e8d5681d705f43cc879b0c3a10442098193025e25b4075806500be1864305840d07fe063c0ea8a4515d601440278c6516e2066c218843502d2305410683290596004412f831483371e6c3cc816b193905f60c9879b0f32104c30c840d031e291403087990f3618742088413032604bc4b682e701d604e41ff817d050619e40cd82d1036719648d1419b8cf2331c3cc879b0c3a1044209812f12da182c5e984350552133c66a86652335064e08d804300ca108c02f879b0f321e7465880610f1e10441ff8c6509c6192c2b9845110a222244518d4b032625b403a82e704721ab46de8679055a15ba0c9c05f082618742088193025903ae032805f0f361e64209861d082203ac4b6812f025a11640c9c41d016a0042075c06501d6116420980eb0222017c30c819a8237116403240eb823603aa08fc6c122d9046e02f83cc81d71e643cd8413081a18640c88a4503d201843098407038e064c54d8141027e323c5f580eb014a029c5c58c6f03ea105c27240eb8f361e643ce8cb100c210341ff8cc3023e013c6328b71082e496c07540658c3a019430c846102361e643cd861d0822104c032812f12da1e74658806118ca192c6a58ce9022634720c9cd031996044c698411b8f361e64209860b07fe06d40c9861d0822104c032812f06c606cc09c879b0f32064c54d809d00c21874208841300ca04bc4b684e705ce182c265811b19110d8e246808f018d06ce3cd8799013a1874208841300ca04bc4b6879d1962018430c840d0322291408f846118c9047e2ba84e705ce077c3258051023e114c3f0883d10a5064e02f819300210676209860b07fe07520c9c79b0f3e02dc05c867680cb017c3cd87990f3a32c4030804300ca192c3268c6516e20d8c037806d148a25b40ee83650aea139c0c9811f135e1f7c3f08889107a20e444583cd0f361e6430583ff0826075457581390f1e184c2038cfd038e072c0e68a9b07ea06cc30141938f321e6c030879d196201943258c650c9a2dc4036896d00de29141b180430826184c203809d032608e40ce8679050604e40e38a9b014a04fc5c581f517d50a0e03084e70f361e643ce8cb1148a15d41b281dd0f1e06143fb888911461aaa0c9c09d00c21e643cd879d196201943258c650c9a2dc4036896d09ce01bc522857506ca077430e83630086017c3058411081a091424281850fe622e43ed811d05061534008815b0636132c0c985231911153604e879b0f321044203841718de02a45c58705052d0a0e035879b0f321e74658827705051216035879b0f32104c309840d080e04e40e38339153604fc5f543139aee0ce41898bea86c701843cd879905ca0b9c5b8806d12d9067630e860b08220ffc2f040658f361e64305805f0c3a352c6fa80110132153202fc79b0f321e7465880610f1e104c30e86190c160ffc0ce8c6509c6192c2b9858f008600e40ea8aeb1a9637d42f18a4500be01944b68b7105ce034c1b18c8909a219e4356889f114222ec24287268bc71e6c3cc879d196215cc030864b09c61e3c30c860b06ca05ac64e85630de2208439345e189a20b4c21a44858de2153c242458f80c21e6c3cc879d19620674632864b0826187430c8411081a04bc4b6818f123629122b7c2d317a5153670584cb094a322221ac79b0f3232240308bd30cfe17820cec61d0c32067421a8461033a15bc33c843500c21e643cd858f12da139c173879d19621e3c20986190c160ffc034806703aa2dc45228aeb0c9a0d8c2ba86ad113e228445d87270de215322f0c79b0f3232243cf8bd30d4203546a7419d8f361e64644819d0b1e25b420986190c1610341ff818f03aa291457580d3198e013c4198b70833b067403084d90f321e6c2c7896d05ce077c3ce8cb10f1e104c30583ff008601a40ea8b7115d6193406986ad023a228c2eec8890fbd163e209861d082246420cec00f0f361e64030879d0c32182c20883ff0cf219fc5e982d311ae086401b803f148a305490f819c8adf1874305843509a115360b584858ac632720cec563090901ae0ce84070dc2184c209806b079a071a0cec6e10d961e6c3cc879d196201843c786df148a0d940ce80430b1e067401c879b0f321e7465880610c32182c034820f16e21574326856e89bf152470d419d8f321e6c37086df148a1e7465880610826187430c84110bba3194419846116e200f40ce812f12d901ae370879b0f321e74658806108261874208854d0dbe291403585dd09be3194098883312da06745b8406b8f361e643ce8cb10dc21b7c522836515361b2c030878f008601ac2c7c58f18c9137e3cc879b0dc2153436f8a45001e2a6c209861d0c3210442ee8c6508c2137c01e812f018d17763cc879b0dc21b7c522879d19620d9436580610f1e192c2c7817f1aed15363cc879b0dc21b2c3ce8cb100c21e3c2098619081a153463285dd0086163c1b2818d14891776030879b0f321e74658864b1aee) (ReplayFast.packedGroup 6 0x212e39b873523ad128631c86370fa610441ff82cd033e1e7c3ce811b10ca212c3d587d7094219fc413c8270cfa2d3c64086511889128631c811b0c4a370414f885309421c3c43cd14b0e4d12860cf88530c72370431b87d70f561bc4312879f0f3a0c2442784a110c72d3c5a8864b1671128642c8cbd0f3612843bb88dd111220140e787f3006a33b42268b45154e1cd40d18b3e90b31e743cc83f116dd214e31c8dc10c6e1f5c0cf87ab0c4a1e6c185830d0e1e17f44278b2f0e6e2d4c41584251689213e2098619081a08ac1188d9f19da21361948035031a01da425ce3b10030a8c6e547d388220ffc166879b0f32356c6a78d391a82476c2518bbb17721cdc3e946a38f62067c35187c3100121263b88688906f38cc2d68830886b1e743cc843490631e7c3ce8bb7176a192c5d0482b8f362d7c64a8c508bfb0fc42fe48278f3a1e641f88c869047182c30c85630f3e1e6471d8e411c0616b42a7882198f219f463948018f6220043514435886a208437a86f3172920863cc879d086a0c5c37b8bc6903f153c63c481990ae1a24401c8c1111920063d8863d0fff00f43f947fd8ee21d923f9c19f00211f868e3820a8f8316243168da68d471894311879f0f3a1e6c3cc841107fe356c36d8d4f1aae0b443b880610d4619fc6438d4b02fa192c3738c4b0f7b105c33746a380c21894311879f0f3a1e6c3cc8bd11776128c6a08d4b02fa193458186a30ce11ec60cf879f0f3a186430586350c6218cc2c787b11c1636d470a8ded0f7a381c2ad85470f561f5c3ef8b3d16b6192c5ae47bd8fc2382a3d8c7c1053218cc2c786310c6a067c311879f0f3a1e6c04387f30f7a096440b881b118221f4406885b0f561f5c3fe866f090246243b287350f622d143238c608ffb0a647188dbd1bea00cc1a2820a8ff738f41078e268ff3324439b8c9284f3462424082788fe7021c31986310c6a1044206840707fe38cc6e58e0300661ee41bd8259102e230440687f3040d17ee2fd8e3e8fef082c3fac80d1182205c3db82548fe708ac6d3862b0b1238fa3e0c7c10fe3382c3158e110c5a16246ca47e18c56083c70847df9c16067c118916919c11f063cf87990d42126c3e087d28fbb14fc21747d999562da43288c5c8faf067c27fc61d0c3213fa3e9c6230f3e1e6c3378671090209b40d047c18c6218d43dec37b0f711eee39d873900a51ee6312840d07fe090a3dbc26d0ce11ec63ce879b0c8a19245b647658f3a1e6403086430c7e2dba3afc5e118fe1ca639b8c7c8e4b190c64f45fb8b12369a2f0c79b0f32309c61687351855090e1aa830c8343021c914419f8bc2188c3cf879b0ce2025c12187250e52026470785fb0552385c06786db0822104c30e808b025a0ffc168807b0f3209b412a8817118220fc0d0875f1c2a1dc45dd89410eaa034c0cf8ac88ebf17ec04b82430e4a1ca470782a9019e1b6c20883ff05a21e7c3ce86390c6e382c6da8ded005612ac2158bb50c962eda3aac79900a62f2439c8b9e8343026470b80cf0822104c30e808b025a1e7c3cd86130c1606942d581a1041e38443aa874717721cdc5cd47558f3a1e6402986cd17a11d1e33d893f01a62b1a394c5fb019e025c04c858e8e4b188c3cf879b0ce2022c04b85fb019e118c2c7824300f61894311879f0f361044203826d052e19bc24087290b66216c43e881b04aa0aa48c087248e53022c04b8411080e0a5c2fd80cf08c6163c2538e2d0b121c9e3158e348e4b46a471a47238c3a182c31a863b09911b8671986df8c5638fa36dc61d0c16163c26746d38c563842356c33b041517ee2fd8623032d17ee04580970822101c14b80910bf51a168f582568cff1a0433f80608bf716246a5862b1aa5178e49b895301c2244a2ddc5bb1232038449e45bb81a6035456242438c4a188c3cf879d0f361044203808b0cde19c42458481052e374c2dd8ddf012234f425385b310b222ac43785e11bd2178c6f0820f0dce1b4c6eb85190486359a2f1c62b1bb5178631286230f361e643a981a50ea116ee3cf879b0c4619bc24580910b1f188c30e860b0a9a18cc26545719742312c33e8c448adf0f2c4a7454d8f3e1e6420883ff0d421a6c31a82ca8a471b6c31444e585e604b2242c68708d645ec44a44518bd61e3221acb9723162f0a1f6c6850c9a1bea1afd15504a50c66274831886bb13c42e28620862b1e5c356431389f204b2188c2db0d550a0e37285cd0ed9071e0f181c684bf1b0c28b41b5875e1d8a0cdc5790bde13ac31041938ca61a920c7c66d0841054635f8752823738b41518dbc80d70d74104405382a201ac08d80530c3a186427f841e82a301ac029879b0f3205440c78d77002200d42b8418f823605446fa879b0f321864305852f1c3615741f6415180d6046c3cd87990f3a32c4030861d0c32192c3268c6516e2118408fc0690021046e02980eb807a0d5a035c09100a5019631b811e80a703ac0298d3500d618bc6a9405f88b20932029c0530f361e643ce8cb100c2017c3268b7101d61044206811b0499017e0358e2f01d618bc6ce405381d60194211879b0f321e74658806118ca138c325857300a6114442788a10fea32ec0c7813900be29141b2818480bf1e643cd805f17d603ac030879d196231943258053031e32ec271857300ca108c228884d1172220c3c784130c16))))) (q (q (q (ReplayFast.packedGroup 6 0x36b24e1cdb10a8e36e24d9cdd70a8e373a46bc4a11bea36f43f088d39bb60a846de470f8f721864305855b081a0ffc1aa841107fe128406782cb086a234c312879d061226cc2c4832911ae0a841a28ddb0e1e378246bc6190c2614f43ce8411081a101c1ff8dbd1b72371446b8d629367128406786230b1e1e7c3cd89b30ce126fe21789bba2be205a05fc4130c3a104405f812c9367188c3cf879b0822101c14b848f0cdd25ee25384ab1bd9250631286230f361e6430049218a8e38a23ffc3451b951f7e6fc85471c3d1f0e2528e0e894312840cf87c31241137e0cf86250c460e4c135821b0619128625086250c461e6c3cc860109be067c3ff87df12811ffe26f8637033e45e46ab47df8fbe128426f8623082210343b887ff1a96468c122876492db1dc418b83f1068a36f24a0d1791ab520de3158e3c902b16243168da48fbf137c319819f22f2353a3ecc5890faf18b46cf47b18f3a1e640308ca70c9a2d92394c79f0f3601846508737186d137e25086250c461e6c3cc860109bd1c3e38e8c0889bf12840cf86230f361874305896d12f618c41c9826b0f561f5c26f8df91c0637d41f889410fb21cdc33d89bf0992040c4dd81ae89bf12844b6897b072620dc387833b033e188c13582990fae1eac31884df1b9638cc71d8033041626cc409854910fa38a442d887b04be385c2c585ad1385137e250896d12f60e4c41b870f0676067c311826b05321f5c31887b10fbe36f4019820b1026205443e882f10b621cc44b872910f6386c26f81370ff2162c2844729833e188c13582990c3a182c26487cb1c161ca42c589c388ce2706240841c8fbf0e4c3eb819f0f5618c43cd861d0c160fc44a087d90e6e19ec4df87df099126fe5a9864f189126ee3eb819f0f5637d41f88db10c461e7c3cd89410fb21cdc33d866f234611c46c8822b16a526e62178687111e210243cc79f0f3625423d8c96d094225ec3188e2d0c4a21e43eb819f0f561e743d887d891931e743d888c8936f18ac6fd49b387e21e743cc871511920cec33e867b0fc115c63cf87990ae126be3cd879918ee31e439a8c70934f00cc8df914c8ff31e6c3cc87f90f7630d439a8c328e531e6c34485e10f761ca24d2c5491c3d24f649e842e926324c4420488f9156223a4d1c19f0c4625a24c9d19308dd25ee31e819f0c460b0c4b447b18c7e190c3d8496d8942067c311841107fe25b4318896a92db12843dcc3930f711fe63cd87990ff230ba4b5c2d312d30e4c1354845885e210442288ab10fa223c40986870c86081a445c79f0f3a222a4a8c25b0ce11ebe00687af102525060cf879d0f561f5c59787d90c9e193460f47e180661f8249ec841126f1dc4498c8ab111e1a22467c8cb119e37fa465c54f1195248625086231a9618b48d18d3490431e7c3cc8821176112863cc86250c461e6c250891b872e1d4a482c27304ad23665fe86f518e9235e28f871d1915234e2a788cf8a9637c2464c79f119122f62a48031104d21662c48d888fb30fc43cf879d0fb21cdc5978c3b0ca230723ecc79f0f3a1e6c3ec482b917a0fc439a877110b220aa465c5491c4d23265ad8c95189d22f645e83f10ee2216671385491bfd0fc63ce879900c20fc442c864f18c522f63cf88530ee237fc71381370062142443688c1107e10bc216867b192a2d6a45dc74123e6142245cc0610c7e2f4245bc64b175522d62a48db8909f1e7c3ce884e916721b4284489f8c9a193c5d447b78c461e7c3cd8df51b7a00cc217883f1182205c3db8252911b1e6c3cc8b0316021cd457d488b97962bf43288ba6910721f4439850890f718942d2851690a71e743cc8061193619345b044a18fbe1282427cbc315f219345e0484d8a9e209a08fc11f04951f7e24587de906f18941864827885e207e006883f11821e923efc6230f3e1e6c33747d391822df2391c79f0f3a1c8c6078bf50c9a2fda3dac7b504151ec63208b428e471e7c3ce8b1f1642192c58a44a18c4a188c3cf879d0f361e642508d3d1bd2374c3d88ddf0fa618ec31c87231bb6373c6f284a30ee20184643864b0e3a312c6f0866f082e1b9a3e9cddf1ba6067c3cf879d0c3a182c20883ff059a1f4c31b8ddb1b9e132425187ab0fae209c41847d3833e45e46f2841107fe1034203923b1bbe374c30e86190c16373c26484a30ac60d541a2854f17f91ec631a86330c62376c0cf87ab1b9e379420883ff081a101c91d879f0f3a1864305856306aa0d142a786a3980e2c6c3268c0889431ec42508d451c2e383c351863b0c721c8c7058e150ee21f4c3ef82110ec91f7e70a8ded0f32186430585630a9e2f1a3e9ce151bda1e6430c860b0cfe158c40f46a38f62383c0cf879f0f3a10441ff82cd1b6a0a8c35186371c161eac3eb87df15ea2bf43258afe8d471ec47078db5054610441ff82cd1c2e067c3ce87991c2a1dc40308bd11c1619343d58b028bfb0d5421a44a18f62067c31284130c3a18643058411081a0ffc04386a30c7218dc16684c90fa612843d587d7106e21943e5884f094636c401785fd06f6096440b88c1101a082c103833b045608c41848d91109a33622fec6370c4a1e7c3cd830d0e1e17f433d8b9d0e6e2f32427c6370fae067c31c87ab0c4a37e46e0885300660dec12c88171182203410582070676213c1844865810e1e6c3cc8bbb1772) (q (ReplayFast.packedGroup 6 0x30a439b8c82833f067c034858e833f196410b83930c32182c2ad82010c02104420683ff012e09ac16987ab06aa233c0cf860b04020e4c04b826b0c020ffc20882d30f5618642ad88cf0d4613fc4b6882b1c611a8e7168e39068a1a8a3fbc11301c91fd68d18d908fab18ac31691a31b451ede41b8e308c0301a43cc879f0cbe1a74161861d0d36182c30084ca8df301a431446018cbe466a2c7c6c90c511536908820a894321f43ea439d8a9e10ba121c6c322b1085e3cd87990d8e18020cfce411c661ffc351411f959e034c4a44069873a067c0348217002101a61ce819f08221034034824b017f00e4008406980d202fc25080cf033e188c30e860b09a21fd425080690486259c305861d019e13441ff841105a602fc1ce819f0c4610343f987b7023e20c221dcadf01a2257a034c0bf073a1284067819f0c4a188c30c860b082210341ff86350c6218cc12583550ac60c3428b801100d2107418c83930a9910d63ce8799086a461418b44358de61be45ff439d8c4a188c3cd879912360e744318411107e0ffc25080cf0c6a0b4431d860b0c3a134431c8799086a21cc71688cb1c6238cc3b88bba886b0e7431a883f094210d46ed82a91c5910d6456839d887620fc20883ff0942033c16580bf0c461e7c3cd858f0c6618dc4b38dbd1bb638c4015839d010610d419d87f68b1f10ec41f80bf0942033c0cf86230c3a182c2c784d10fe61ede305861d0942033c268879908220ffc16589670e1e2eec3cd8bb9101a36f22c7c0bf087620fc20883ff0942033c16586250f3e1e64350858f1bb6234c24d887b0a7e235c3db872386760dec186443b88220ffc41f84a1019e0b2c0cf87230c66259c21d4723817e10441ff883f0942033c165819f0c461874305872309a2259c3fa86da8e4720fc25080cf017e186430586310e46163a3d4c7a900192366246847a907f090c31d860b0c3a1284067863509a218e4431883f1c6237fc71c84ab0c9d20fe4a082430c76182c30e84a1019e18d426888d91bea38b44658e33005a1dc44d1829904361a2418b889523b220fa46cc243115b02fc431863b0c16187425080cf0c6a13440cf86230fea193a431c63b033e187430c897a907f1e743cc9187085d090e25080cf07fe10444d182d30c62189420683930485194638e86fc8c9f1e7c431864f0ca21934622464f8f3e1e74640864f188d06761f886190c1610341ff856306aa0674464480d89421c3c05f8623073a00ac3ce87990c7a37d47168e331c161cd4042846f10ae230441f880d085e466429f833b0e29213e1188208886b18cc21a843710e638b44b68e328feb1c3c3f9c5a508fd1f0e5c9879d0f322eec37a8bb68e47158c43d45fd912622b226fc62d1b11067637c8722817f128406786230f3e1e6c20883ff017e18cc31d863705a6067429f84df12ce17f411387c3086a371c6f2802b01061fd410347c3817e18dc31d840d07fe0d522fec4a1017e18ec31984df12ce033c1ff841105a618dc0cf85fd1c6210ee439843b00211b6e3cf879d15ee2edc3268bb48bfb128405f863b0c66137c4b3819d0a7e033c1ff841105a618dc20685fc88670184643864d16a9067625080cf017e18dc30c860b09be06742af84a10c7618cc4b380cf07fe104416987c30942033c31d83ff082218cc169879912ce2f1c3ce8bc30f3e2f0431b86250c461e6c36d8433174a192c7168e310ee2213c71944df817e18cc0cf86230942033c31d83ff082225aa05fc0bf0c72233c25080bf0c6a182c06786190c72156c20883ff09be0b4446c82170fe523660cf860b0c3a1284067863509a223644658619119225ee2308921806e004246cc6390c6a1e7c3ce879918e631e463a88211c7238b437a864d17fa08545a648cb9bea12ac71648b98f3e1e743cd8799184a31cc63c8c7518ee2d3432687371c6522d646c8c788fbf1f7c71c44df89be02fa44fc8210d9e38ea439c79d10e5218e3cf879d10c5222e4d98de48d471e7c3ce86a2909f16a43a847b99c06248472045019386371a209c28704d102fe30c860b0aba128428086310f72259c06783ff08220b4c305861d09a2067c31286230f3e1e743cd87990826184c38a833b03aa1f0c427802b04162034460881711161d4c0d781a70b5611ec05f88b5113e37e46fa8747117122d63cf879d0f361e645da8bbb176e2ee45cd87371c0638cc32589a691171284318860b0c3a033c268841307fe1e643ce871503aa1f0c312837b22960bf44458b8d113e474c6e7489f89562692445d1d31bc1213e45a8db08f87033c3cf879d0f32104c30e841117622f045e38bc3158619ec0698e2d1276213c325812f00da2e923dcc4a1019e0ffc20885010c620b4c4d1470f92f61f0c6fc45018c32182c2ad85011bfe1ee431e84a11b8e3794150841107fe033c165802d0c461534718849b11961c3a439c88b113e2bfc3258af48e1f1e7c3ce8bc1178610bc32691c08d9f1e6c3cc8c7918ee1cdc1c98c248a031864305855b0942033c311879f0f3610441ff87b905961c3c4b38435067614043ef89b31386020c3fa91988a0310d419d860b0c3a128406784d1033e1894311879f0f3a1e6c3cc8bb117822f1c5e28bc30cf637046fc8e1f0056082c25288131c1e21f423f88730b16140428c86cf0dce38d24b3c96705420ab46ef496792ce) (ReplayFast.packedGroup 6 0x194c34d4a858cae11ea541c36d0e5d29f6007812d02560bdc03b4a75812a0042539c03f044929b612182d1007e0bac1114a6b8afe15dc2204a6988ae107a533c6c50b4e1452531c81f08552986087810705da04c252fc0251d712976251846a941328244204a5b8a96257a52cc7e915a5295e8e68256948b0ca418546038046180a4fbc5a713ed25b6136896c9127224c12b410981220422521c3b905d21052433c633088912b668c8d1708290c5625688670629290635c86e50ead28ee8e68254947312042544a3788b2092a4a0c6c70646250250bc54f142d28be2c1818c945b17f44084a27865607f2440c02d1101276e09b854b068a276a512c5471385288609a8a1c943f13b42224a1d804a2532467c1ff061609b44674a1b86de092a50cc54b142f0d144af4a158a32141a509c32b061128464ea885c941f207444b49f1804e27c2506c4b51395257e099895e94171d5c3a983e308a1220625288809413457412b4a0789021082440c881085528162c58a0389024622500c1331f9922e629585148c0704cc45c459188a6164430149fd8b9a1d5a4fdc52d084127de362851693eb008c00a86a293e300847c249ef8946481c8a8487b872e21ea4f6c44b083127ae237921b0a0d27a63b786fe93cf06a40f181c50c41279628f850493c7486c23749e18942206a4eec3eb0a09276e017817a93b30d14017820a93ab207412a49cf88b2107a4e5c455088927261548254884f128c21347478bfa1d1a4e3c2a10056082a4e2d15704a9270e019842c90c312b443086029383107c20e85770b9618824d9c44b0a32107a4d2c6c70cb648524d1c2a104a925ee226842c92db089c0fd496b805a12948b8846a92bf05fc00a802302f21fac351494d802a1eca4a0c3850615235e31a83918cb6106a1c4c38907210cc6198923687230e4420a48d3866607fa467c37b04ad233631a82b7046a0882465c4970841231632d8635236123061f081d4917300548e548b5865a2212456c33b0b6d22ae29f849b089122861648220913f15dc20f47cd8042044c00987a90f9a02ba449c26d03fd221e44388dc91170cac4424889893611aa442c6c7072e0c2a440c46b10ff112c4e0487d806210b23e9c7d30f4921a6016886890f7022c0df81ac90ef116401c807290d3129421747478dfe14243b7858b0eb1054e1728152833b1bc40ce46818d021d1a431c5b512991eb633c87ac873b00c41ce43a98f2a0ea22ffc0910bfd0cfe19f8b7e8fe702643f9485182fa222a3cbc17d13650c463cb8310836b1e4c0da47758f2e21da290c52100a506ee0ed81ba8d5f1e443ba46a98f2e1aa20eec7970d5d06160ee81848ec71e4c3b146ab8f2e1aaa417c88910a1201644488048f6720bc3d947ef905e1fba3e4c82f0f911fb643e87ec8f9f21f43e74861914221a242dc8cd10c11f9644987e48f9b22ac3e647c591821f12301c8850c0520e644086028f4321fc30143f590720fd2006c7a100191ece3d9800c8f4b1e9400641d98f3e01a43cc869a839f07640e7411d83be047218cc5e9063111463cc845085071e6c14144e583ce1392189c1e7062506261b7818890a719fc8ee413183ce04c2095c1e7025504a60f38128825f079c097412d83ce04b20eac1e103a91ad63cf86b4832307940c8418b83ca062a0c6c1e5031920fe32b919a8e631e74398478d8f321e32397c79d0e5d1cb63ce872c8f171e643c547898f321e223c3c7990f0d1e163cc87848edb1e6c3b64413811a104a41ec09b241920ee0be8dce906b18d441a47bf87ea180c3df883a90570fd441e883a9047191c37e47f58c66131401e84488c03022409080c88b5b00bc10444358a8e163421a80070012134e23784cda436142221ac5470b1a10d400591ba886b151c2c6917285ab0ab4154908e859f134c30484cc84870b3c1fd82d4833f128c2f0406b806601aa0bec65902fa37d431687f482fb1964034817d033e085e3608628833f05f4034879d0f321864305824282fb16b433280690b1e067c0be82171b96180471d85ad0c3a182c3dc84d11ab612ac21a47b98cca026c15d8968886b1864305855b0f3e1e747208e330f7210d463a882118e619341068b4c8b5b067c0be882b0c3a180430584c90c32085c7208e17107e16b43648393061a158c411854f1762083445c483f82fa085c720883f033e20ac30e86010c16132430c855b10a61eb43dc889f086a08341c988b890a71864305855b0c3a180426480930576480c70b87b90b5a227a41fc17d0c02085c71d482b9b96085e3318216901b1b143144435886a1e743cc88b48ff31e743cc8061190e192c62547df805a45ca3a0c741118a216a209c65908251eb638784a31a89143e287862882fb05f436486590df11b3e01684ab23751a8e3d6800c82fb05f433287f882fb01a431487df101a1fe404d86190c16156c300861d0d7a0e4c13582bb09a2233c351817d09561b3a3fcc6190c16156c46786130c161ccc2d583930ff1203630c860b0ab6067c208840d1b7a371c28087710d46214c38e82450b1237123efc6190c16156c3008e2d1c721f7c351871d0fb238d2351c79d0f361e6464c8c9b0e6e0e4c618415187321e6c3cc81508bc317843dd86a2833f067c03487ff8d861d7e32c862889ff01843cf879b09fd1a8e3cd87990ebd067e32c819e89ff))) (q (ReplayFast.packedGroup 6 0x19bc08a80690f3a1e64180803f14e6126416d806100a62f4405884331c5e0ea445b42db822e0b6c36186c70d7a0d021d6c7711c7d0d961b2844687531e6c3cf86270cde122c70884991a4a020408a8069060200fc110867104da1204208840d08b220a4678824d002606cc6f0825510361f3c8bd80af08d6044c24d81091aa50b6e361879b0f3e189c337811500d20c04539803f022e1e7430c860b081a1b1c36482ff0752157c2238459082e488c0ae82db0a3e0eb2219c6d105fe2e42180c79b0f3e189c337811508661b1c1808065022a1e64309860b091616ac5e4877309c71e743cc8bd100c2104420684e286031e743cc843317a2018408a8411081a0c042718e3086031b1c219879b0f3e189c337848b0601138e326864b160628dc5d543018f32184c30586bd0d9216ac5e4830110e2388a180c79d0f322f4402986d10e3a2e4471983010ea910ce3638432893b18ac6de4453812e47fa219c6bd0dc2045c36186bd0ee21eda1b2c70906c90fc603e87cc875b2ef45df86d1171d0ea671387711c510d0671f87711c790cf66f487711bc90b6e6c287711b050a9e0d98dda822f2a3c08b883f1c1d045e5478cbd022a01a43ce87990f1e184c3058463022e0cec5398dc10d861b1c35e8e391c7638d419e86c90b56387c2c68341054e01840298bc9194e0b6c3ae871d1056229435442a78dea1e743cd8ca50e6e30e418086d517cd045e3618463151e0454034861d0c160a9c2678117007e11241b2c6190c161b242af41178f361e7c313866f0ce20a9c5988a8f1a9e1874231860b099e38e420683ff03aa0d541b2811701a603443e143659266251c070890c854f1e6c3cf86270cde045401e8499151e0454716862b016238d20cec42b03231f244234115907e1874547860b099205f4034879f0f3a1e6c2088407022a382c6f68dd31c1e064468a807f033a19c41368297054e04746da82a30066095440b9153040e191c3218bca854f37b4705861d0c323384230844d0ae10a6e17e81fe833b20fc08a8a8f1c1e382c30e860b099206745548570833b20fc08a819d0cce382c20b85690da5067641f817d022a189c6e981911a2a01fc5478e0f1c1637b430e860b099201a43cf879d0f361e6430c867704da10742258461033a2a846da82a300661b6c12a867b102e457c8a9842d041614fc37b87111c2906763cf879b0cee495c0de86d283232a3c41f817d022a383c6e98ded1c16187430584c90f3e1e6c30c84990cde107432a84611c2e463c6a287ad05521b6c4198452822b2a3c08a8e2d02fa1874305883f099201a40ce8d4f0e1e0a6c0c88aa112ce1b6a0c8ca8f107e1c3c0be8ddf0c3a182c26481911c7621941538966833b02440ce4311890219da153c2390fad067654781151c5a37e40be8ddf0c3a182c41f84c90f3e186400882a7006a16f401d846119da21cc0ce8dc11532193c1f8844d053e2d0424e877706221b7446d42a7951e38b430e860b107e13240be8d4f0e1e0a6c01b8967106220cc36d429b9a9e38b46fc861d0c3210442308ced025e10742268499129e044c690419180d2195420d8726822b20fc30e8a8f0c16132430c81910ae2118408a84a7094603c46a0418580d2195420d89b6822b187430c8a8f0c1620fc26481910ae211840be80690f3e1e6c20884070752045432a866f0ce2126414b86290d8a1afc2ad882110a20a8c280811d84722a8208ac3a90c3a1864547860b107e13240c8857108c205f4034879d0f3204546ed8de9023a2a844b38d3d006a0614219411d9bd2376c2b8879d0f3220cc0c280610c7e321a08ac61d151e182c41f84c90752214c30c81910ae21184021817d0f3a1e64153829b05520474419806d00de138c0c28061190e045431f918f1a950616429879f0cfa1cd427f83ad18f50476151885300d21e7c309860b1542046c6e5862b0eca371433e8735041e16ac63d41158f3a1e643c78613080e018464389631462077c273811d06ca15d43ed85dd022a0fd40c283af0272071c54944e385460aa402187990822101c5598d5b1b9619f48c782391a5a0a5c6d4827317090ea630e8a8f0c1620fc264879f0f3a2ed45db863f0751114e3cd8bb90f322eec39b873517362ecc1d6c1a500210ea63ce861d151e182c41f84c9176e1e6c5dc817d00d20ea20c8c83f0c3a2a3c30584c902fa01a43ce879b08962abc251819110622ee45db83a99bb62194719865508361e020c8caaf09461874547860b107e13240be806910a62aac6ed811b0552352c01d8221032201843798aba832305f46ed829b054e32ec429879d0f321e3c30c840d09c619f43ba8c871146229444d889d0ae620bc3f48b7908a60ea40218be30a420f240c88b8514620eb41b2882a957738cc030877104ee38c2559c79f0822101c6f48cf905520a8c6ad8dcb231e08e469682971b5209cc5c146f38f3a1e7c640817d00d21e6c30c860b0caa19bc338841b0c52126436286bf24ae156c5f08c730da21bcc71e4aaf9bea2aae30e8a8f0c1620fc2648aa88cf719fc3cf879d0f322f2c33d8bd095531e7c3ce86410c8a2f2c33f8c80954b195c46cc08f11b12a8601b82208ae31e7c3cc85710cfe2e9c33d8baa953701fc12a4a9999da38b41188dc0952f2a5c674822b19a12a5e11482331b792a3e034879f0f322a2e329869c9513) (q (ReplayFast.packedGroup 6 0x1b4a058c2790162067c1bd83ad049e014c14c841107fe021c12c862b103645ec219849d0ace0b4441282cc893b01a42408667231218a42c686bd0d92388a219c79f0f3619dc338849d0902105c31391890b16163428a8e228793194c314419f8c56067a0deca1108d5067e41f824f00a60a64034879f0f361e64316819f1c2238f404381bd0ee238d4329869b0ace126c240846b0ce2217413689d4837b018431f8432833f1ccc41f861d0c26182c107849d0b5603cc0de81f524ae0f246ca849908b2159c2648d91033e367a0dec79d0f3606f420b86ee893b1e7c3cd8677082e15a2219c24f0e6620fc02980690f3e1e64309860b08220ffc24e85ab0eca10cc16682cb0f56194c07e869a88671d94106876081e710cc07944e381220b4205dc79f0f3619c405d866e83b3014c034879f0f3210441ff82cd0596194c262869a816309e402980b102fa19640cb825d17e200440ec831681e703cc3dd87b089bf196443c805288671e7c3ce879b08661eec39a8c3d1882193459944338f361ca4219864d16c61cdc59644338f3a1e6c6528737187102c641f805308220ffc6e98de50c5637841d482d1059a377c01d843322ce02c224ec79d0f32329c3dd8c4288671ccc30e86190c26182c41d84c9041e128c2d5855b0f2e26ba1d4c65300d20d6a1b2c06908220ffc16882cd0076088a12dc0530f3e1e6c32c83650ce2096c1d443658e6620fc02980690f3e1e6c309860b0cb218a4338825b06ca16ac286841e87531eec3cd879907510d963cd87991836316c39b8c5884f318ac316843309fa1fec13c820f1b4606cc6f0427986ca0eb40298299010e475413c44338c5618b41d68733107e184c30585ab093a16342198e22893b1e7c3ce8c570c7e3152219c5891b310eb641f87f08753308c39a8c2086cb1e743cd879906ca18fc630873718c50d963cf879b00c21cdc62e4279907e014c14c879f0f360d9431f806104f231721b2c83f00a60a643ce879b0f32318463182798e6a1dc413c4341907e3854034879f0f32126c5449196867b367c6d288491b510c5e20883ff007a00fc16941b980d2106a057c0530f3e1e6c4a881b880a7014c32b80af0df10c46156802b040d0b8601c844680a702bc034875f00a5046e32c8287011a099a08ac0870f3e1e6c8ae91b308de462433f8114822f021c425411584aa03fe1368310816745fc40d4053822a02bc03486290caa2a3c3ce879900a629cc38980b31c5a38c47198dbd0ee20d1418b40b3822a01a40298a730f3a1e6405787130c52195405980ff1bca371c15188371b8e3904309860b0822103410785890b560b846d240ff81660454034805314e602bc31486550822103431580ff09c61dc471f8dcb0b1236a4122822b22ee1bd457940ff80a602cc315879d00d21e640578713022a29cc314865501fe0c5c1a28dc50b12137a07fc33d0ee22002059ca8f0165014e08a80af00d218a432a8a8f0f3a1e64309860b0676014c032871106a216ac29f811701fe0d04707811b1c750d0619d80ff022e184c30585ab0fe20cec3ce879b023638fc6f48e291b961ba42c4832d010e0a8c09b802f1b523614105801d0f5d046e08d8411081a388c6dc8dd70b12451c6cc82e1848a08ac446411b8676163409b850910da454c316811b0b5a21646e2411b8f3e1e743238724822f18ac07fce0b1bb638cc70d8dbd0236163409b802f0f69014e54780531c5a02ce3ec872680a7045405780690c521954547879d0f32187430587f1016603fc31580531c6238cc33d8771190e45e426740ff8fe21e743cd86130c160d9407f8e2f1bb638cc37386e9041e0cb404387710a320bf42d58e1b1aee1d542c681350cfe27aa07fc7f10f3a1e6407f8e3f0ee2018431f86410cf6318c5f88c8681ff18b43ce879b0f32184c30586e9041e162417e85ab1b3236a42c687710e5218fc65340b3801e0cec08a80af00d218a432a80b3093619ec253844508b2014c1b2811701fe18fc333841700c215a41d64117801e38bc6a580890161014e31586cd1c6238cc3b88052816701ec19d8115015e01a431486550f3e1e6c05984810cee09b4170862b054e045c71988af115245ec8ae846f0f76095a170c1150952003c19d80af00d218a432a8a8f0f3a1e6c30e86130c160d9407f8e2f1c661ba4107858905c20bf42d59167099e178207fc79f0f3619dc03d862d0752378471f8da30ee20a4c3b2834101fe22a48ae88ce875318b43ce879b0dd216241e487fd1b5102ce03d800f08d6215c453811701660d9671e88151c6102ce208840d080e0ffc059862d06821dc42fd434180c218fc37d40b39c5e38cc3b880b3093202c208bc62b1c6238cc3b880530d9a1bea057c11500d21e7c3cd86190c16104420684070c4e19bc33880af022e00fc5398221067612641a0829724ae08e436186c90022157c911807b088e105c0ae862b234233a47188a5b1aed0d0608a879b0f3e189c0348117007e0884539867108221034142824d08b20d9216dc08708d5045e057849d015e045c16d82a3054f18bc31582a71b3902be35e811705b619fc3cd879f0c4e19bc2408671022a01a424584991c2238bc692808108d621548ca83411b8a29cc057803f06c902be692826d090211646788013015e044c0758d5286830a8c180c7d51bc10b6e3cf879b0c4e) (ReplayFast.packedGroup 6 0x1d560fd83b903f91cde01f84488c331964140840303fe0ef430c4735813611ea394c58d0a111c9e1dd81fe8e4b17d43c5470f81a2015a384c63b14e51c060bf805c89a7163426946fb84d60ecc13346f9855e0be417a8221001e099a37bc57906b91bd6253846e8de717f444846d58c7600fc36a46e195061c0431446d584421b5413546df850e06e236dc09b0cca18ec01f80f704421b5613383d70da70da435446d187c217cc0ea46cd88de1b163e880e68d5f0f6c0ea40fd8cca03f2354c2f10766105234dc369082919fe27b8460857700ec15d464f83ce079401b864e8cf707840f18393034d193e11c80708c9b078c0f2922e85770aec082425d81061eca08fc1e712b6078448b80e11276191c0b4811f01b205fc09b80210816078c1fe81e506aa083410c821b04ba112402580550d461ecc8d288470a0a1464216815b1ad1192e0f181e502b5191e0f381e103ca28a447880d3133d191636485128c870ef43348283084117463388673077a17443b644ed8c8213b435a84c9059e0bec2fb81048c8313b434882ef0d69188631d84448c3b188c30cc6750ce213ce27986b48c2705ec21787ef108d182e2f784528bf71b1c18545e186560c1a2eec7af041116f62bb850b0abd16261bb87308ae717c41f1870d0f1115c62458a848ad31af419383068acf061c22f80728ab71afc904452b89321072290c08d04ce0f64134450d8196031c179812e8a0314ac27fc15f02b60dc4911405380a6290a271c0531381137e02989e68713014c1c4435d80a60d720cdc053033512760298a6488a7014c310441580a61052219c6b505de104613f8266881b014c1338221044a09fc1b48414880f00b421543ff87aa1aba1d6c9f50fd605d21d4ca5302d226021b2c53d08410d4e2d381a88683262c283433d824201ca18bc663073209a2180c42b10fe0b6a153c54f068a01aa13bcaa3163605ac4d8425d955a2d34069891e84b714bc210420f8cc6114a0ecc097035d06e604680c8836700fc111419f811606fc0654185a34a141a0bec08301c905463b888ba822b02642d2847c81ff278407340fd813609a207bc09b04d502ee22580af894a00b48b785b280d300fc2234061806e08e403b405f83b60eac056894280a720fc3f88053017602bc15383a91bc1014e02980af00be1e7c3ce8411081a06cc41a82450c9219143208b6680a7018403480af098a352c05d8ddb106a36f401581b3082210341228d9d010a194c24d805305321e7c3cd85670ce21204598825b10ae454c1038a97007203da05dc0af0ca60184034849b00a60a643cf879b0ace054433840af80a6018418b80690c3a20fc30580af099d01a602f844b00a601a40dc83170889018607f8df500c20614701406181fe37d405d80fd037237e40be805f0f3e1e7431586450c8237ec0308c81033e1dc41a040ff817603f40dc805f089620fc07f87cb084a128c2268ced083a126408a86670fae065e11c81fa822b014c208817d01fa06e402f844b00d21e7c3cd86190c16101c3388629052e08e41b288c90e12158a07fc05305321e7c3cd811501fe19c4337815184da12040de40ff80be112c07f8667083903fe32a8627022a021c05d80fd0372017c029829900d21e7c3ce879b0f3219dc24081bd08d6215c4018499032e09cc0a881fb0472083438981d91c5a03fc71941d9889611343fc8cf919da1dc467a419780be112c68e8197089a193c68382391985065e3168d1c82a3195431381b900be112c029829900d21e743cc8d9d067a0c043274115817603f40dc817d00be112c02982991bb6107424c84811a1a02046ef8641090903f641f861d0c16132426586530f4d02ee0be805308220ffc16682cb0f4606e2057c0fd0021017e02f883f0f3a1e6c70580af041e386c05d8ddb02a2189c32986550dce38b471985190a7616346bb8115026a46b20a8c83f00be382c05d8ddb010e02bc1078e1b00a60a64034879f0f36065c337841b04da1204719825501e716348f540bb815e01a4058c65906b502be02f80530f3e1e6c71780af0162196412e86708163017c71780af107e382c3cf879b0822101c6ed80b103b203cc32981b9098a159c05d86710936352c2408d1d052e05442d940f3815e014c20883ff09c502c602f8e2f015e014c20883ff016206e427140b1907e014c30e860b01fa132a057c83f00be382c079817d015e376c05888411bea00c421540f381e6093c153425b907e11ac705415180be014c14c80690f3e1e743cd879910ae2174401881d153609b433881fb0c4e194c32a820d1c5a38cc38980ff909238c2079c05306a60042058c08700a60a643cf879b22ba46cc12a80ff05b502be41f849b03721f2a032c6031035017e315827702a2196441f80b100ca02bc0be81b300d2104420686290d6e38fc12d805f01e5054626f827680cb05f403286130c1605442d54301841a1c4a13cc08723ad09de058827700d2226213bc0b100a610441ff8276833f014c20883ff033e09de32982770599067e35b86f881631e6c3cc80b10caa067c35c891a833f067c05882790caa18ac1804279810e195402982990f3e1e6c3cc86710cde09b42408255103645ec8c4858b0d8e1d420dec087037902c605886df01621044206840707fe1f020dcc0690f3e1e64544419f816220fc70b86550372)))) (q (q (ReplayFast.packedGroup 6 0x6d2564c6651591216e1ee885a92cf0efc4b346e38b021b8a4a3c093128d227e04a889e8e6f18ec39b48cf87d2233a40ac3e9102901a631d80688cf7025c33d4adb8b0a16223dac3dd0f6903de33280f695a71b2418548938b1614fc28b45e18d7a0cac2f0837b11252b4614281fe959f0dd40c64acd89de04b2564c09b08f92b1e24584a8958b13ac20e4ac389560ab43f04abf870222ea55dc54f0859171e2e3876c95670ba41654743876e1d0c3b64aaf9f4e3efc2518fac95570bac1ef820d05952aa63118487083a13ac23d485b8e9a17ac3c54749952e18341fe87490d861e2241cc61b0816187c207824b0e6e1182270c6b71511120e27080a71072216c2414aa799ee33cc3b88cea84cb0a141324aa3811e11f254cc6390c512a5e0f081e3035525760f381e115b625740688bb2952700a44c94a8f8c620fca544c63107912a1636085570a2d29ce260847494cb103c1fe82cb0c6a0b42355c2e70d55290e3b886fe9453195c047848f08f91336266846c943f129c15481bc8fd300f408245e58fd21d8a1ffc5e507fd2846361830d0e1a097a4f5c3510b6d279e1b3835493ab151c4f249c1928600cc423842a884f128c20f8421089612049038426936f1ff422949b587060c2a4d8c3810615268e04189a2935f0aa434349678186174a371c3730dc61cc24b1c2f302612546299853708a5251e32f82c304d5250e01987b28d9b129c15686cc9277111c275844892671afc32a875881ff03fc12c491f88fa13a423f491b8caa1ae43b387568c870a4c08684990ce6190c33a42e188b20b82486c021094e264a34dc393012e0ca4182830b0c4e25a413481fd05d20f7c140869a91b70e4c07e48cf8bf21e22464c7f30b4a189c28b48bb857e0ac420a48b786160d9c186489d891a11e23c7c6590f1d1b4e1eb81ff0da607f223ac65d08fd062628391f30e7d06162b885e908f9001e03d861503c60784306818909fa001c1e785aa800f11d40c4858b113a126c45b851908e2002c003841d089610ac0c28842916f2fcc44e48a58896214223ac89d08e201ec23a87f1013a19ec45147f183ce078c0638d0e88eb227423884750fe201ec452867b08cd22960f381e300f6031a1e9c77907a5228e6e6807f1a1d227603d889d091611ea44ec1e703c601ec33284730cba2194063846690cb079c0f0840f07fa042c083803b0599119e2338d0b010633ea233c07f00fa34ea0c4c8650312119c30d860d0816079c0f0861f081e079403d889100fa227444f82bb1146092c23088b7114a16946db8ce31c3215741188b3d136a05ac55348a58b4a229245bc5a51bdd2296671844d1c31228e233818910ca224403e83a3113922860f381e500e1227e0f381e1007a12ec083489d8b4a351a438c44b00e52196432818888cf062443884669123102c202840f07fa16942564467831216946ea41898312119c446c88d010e021469d488d9ba2020c6a144678312079c4468d4300fa119c689488d831202040428cfb03ce119e24c86de83130624446846690e7079c0f180c688cf079c0f1807b018e0d4a0c4c189111a0f341a9c87910e506260f081e300f6069c446818906a638140438dd483130dec01e8035007618340f381e103c6185420783fd00f6162c2d586c908ce042c14c82cd113a021c43980c51122334c1fe840f0816101491d8dcd0c3618340f381e51bc60d542b1854f068a062244ec1e703c6001c03d8dd11b6621e4062826d04a6224440b8e1322a620bc10544678d92186c306840b03ce078c30f83fd03ca01ec26484671ba233746f58879018a224470983550ac620bc2a78189861227fc4a48189009e2c6a233c60d0c3e132424d848103ce078c03d808708ce21cc6e68857018a457c1ce8de31123199c10b488d80f619ea10bc631042d21e6043807f1a2521ce68580811ba121c62058405081e0ff403f85a5095a21960f381e306c521662f283d5039d21561188d9a90a71af4184485183ce0794113804f00f2330209dc13b02821412425c0d119f520fe1b5822290770dbc1b38222821b0a4c0ff410b8216003c08648378706105241ac1a70b92071a419c07100ee13e42724831922e05a4478482f868a36ca414c02d094a209a410c36703f9159603b80710af213e422945618aca181c2b048158bf20752400c48d08391ff62bf8577088d1fee3028611099d0a3e148828b08290a26144828f08291fe61f185f10e1a1e32141c3bd05051fc604a84bb08f51fbe224869f0d42196c2b947db8eca287c35a47d985de19043b286208ddf00ec31a88a0831f063c37747d78c7249423eac65d098211ea3e8c5490a091f3e17981fa8f9b18d401b8239032e047446681fd058e018402947cb89f204ba3e1c17f02951f06420842a80c300dc030837103f90186038831300c11eee1f1878a8f6f0a1433947b58bd61d343c447b18b0a160420f47ad8cca0f7c1eb80f68beb17d43d5c3e30f111e9e2bc889e8f47066c2f7841f0aee114a3cfc42108fa10742bf85e90b8613ac22947358cca1cd441e844508921bde2f386f68f3b0a1433a479b8b1a27aa3ccc09704d11e3e007826904ce07ec0ff877507621e3a3cbc65f04cd1e3e1ec82eb0829174e2e981c68f03173c0e3477583fe0dbc0fd4241848207f23b9c5770ac5188601f86208ecb13dc35a475d8472) (q (ReplayFast.packedGroup 6 0x174c2e78420984b0f7c1eb8c2498bb09ec62dc23f03f5306e35e832b18352d160158b4498b3124420e4c578c76047262ac7d1136621f2629c2fd049230e40ab81ab035a02443684c518776071a627c1ab07a30eec3c041cf87a2073a626c07f00321e92625c231089a0a9a583c367160d31261518206961f194c35985d0862f0d9c18b8b0f2405311e1a4831f0611311635e830a98871b244af89f506761f94184830f029d31060aa818c987f198c3ac42b385820aca37cc65f0c6a1be434e4c3d8a96152483049b7936e134261dc2f903f530e636485148c172be4305479d8cb21e7261bc09b0cca099a61ac31d0692309a0fcc32b03f130ce36183510c721c6a4f3c76113ce2b4a618c857185f200c4244c2d893615c2615c1a718530f84186428185020c8c0ff4c1d846a3072613c6c90611309632c826a98471b0c363878698430e4c04b8262983f1b0c9094c1d84f607ea60dc6d30615305e35d8514982b1ae437686e70b0a0dcc397414f82fe00540a74c138ce619bc608c3c10b9a1db2607c6bb0a5a144a606c6250c4611f428a85170b96182e2bb860a9817170c2bb85e708a53006600841e981306fc0634c0789ee19ba601c36706da1ba237bc6f70912066c23f4c0188421bdc28a4bff853225a23fbd20f0fed2ff619b81fc97f718dc83f4bf980fa3c521a5c63906952d5e00a8b568fbf02143ef4b3d805a2cf20cec02703391b3604286cc823b00dc08e4701802a1c02030c40900c12c8e31a8b2295ff197c57f4bf78d822bf20c2c65703092d9e04c8b6697eb0f941694bf38392069a5f7c1bf034d2fb6073858b06f62f9a5f5c58b035d2fa61518fc697cf07240d74be180761b623ebc6610fad0ace159841497bf1ae45eec65524952f6e3b3875097b3024c1344b5d807a2d725ebc76724d12f563b3867097a7126c59c4bd1806614145e7d1b708592e8635c8ba096cf19845b34bcd868a271a1afc1fd03fe089c136835f040d2f2e32c865720912f260fe81ff046e0a225e3c0811e6d2c4e2c684a316252f1632b90c895331adc54c4bc38ece19ba5e0c54b15e91cf63b8873c9767152c5d94bbf865607fa5dec2f7025d2ede2f8878497670d145b14baf8c4a1d9c48d87530c3a0fec2284bab85423eda1f4c3e90f192ea603b8073048b0bdc1224ba784da19ca5d2c7af23312e863b386ec973f00ac12e4b638b1a290c5b18508973b008c0bf8178909f00944274b9b850a07ea5cbc07f1de92e56864807f1ea12e463178ed4971f0aa412c43c582220f125c6c08708dd2e2e2c6890d810a24325c4c5d103fd2e162f8878a901b196c4064b8397061a8a59fc083167d2d665ac871097071fac0bd4b7f8bfa290a08ec64f02392df604380851f292dee82186b720812dde15191cb1026206c5bb41c5838a14325bcc2a316ef09544b6820696eb1b1c8fe4b718d8e493a08ec75d023a08e40cb822303fa0ba41ef883b08292dbe1a2820896db20ec0294b6b87ba1e32380c0230e012da604380851f410cd619a81fe967f00ac59f486189aa21825b3c5a908f90d2e157834a83bf16fc0ef434b85720d2a5b2c0231cbd2cfe8e58b3e947700a41548a3a96c7469c4574b61804639a25afc3df05952d7625d889f0e692d6e014825c96b31c5c1f1872488e311c431086f70e6d2d5e018844d02fe08c402e4b558462081a5a9c51f0a0d2d461b687308fbf12943ef481f8062207c43e4b4fa2de11aa5a6c85d14b91f7624d87dc96971de43ac4b4990fa46dc3e84b478a3e1f4203ac44b00e92d1603e91ca9687470c071433d8afe160c19e4b418066009c74e4075822201d259fc81b13452cf615484ab1371276e8ef89da967708e43774b39a372141259bc549242e21f259ac54708592cce1138070965b0884112836904992c960188b24833b11340ce8b2c959f2b3c03a4b31841a2c865908070964f00bc5934b2f86a21c5a596c031003a1134119870096531524018842e964f0a8c51d4b258a9246e43e8487d8a9221f2591c2bd04492c86923818d0b0e01d258fc6050c1e157258ec41523e2186c2ae4b1b8a7e1cda58cc3730e612c5e1d88760962b04dc589c549006246ea10fc351043d2c461ef8760961f0f7c0294b0d8ab2133a584c6170ac52c1e1eb841495970f5c1ec87088c1711fc48f860a869710541a5823d044527ce01b83cc93232644565816913e526460b9816d13212c161f281d4960707940f1815896030bb40974aff857a1bea14ac295051a10523e8c1370fa12bf61a883088f771eec38b4afb85d20b4a57cc5c30b9611f257ac02f068a0824516865095e7162c1244af190ba11b2577c393061522061f58506881b19642064483810a22020efc1df090520de1eb88369053021441440ff810603fa309c0310c25017e2df805e89bf022c26f41538f2a054a4eac13513a9018611c80608fdf18cc3f747cd8c9e1f3236ac6d50e111e7e3cf847a93eb04cc4fa496b810a25aa576c4e9158920861b48820830b122c0c24685810e1a122adc65b0ab51b6e36d870884cb196413246ab89ce1aaa575c65723d92ba629d841e84931b2428b42478492102412343d38cb60f4a3c7c2850f1d2276047889c86d70dac0c645bd8bce16f215dc09305752b9e35f920495bf00cc10341d987260762522c6c9148925a604b896886fb00e41be41b58b82) (ReplayFast.packedGroup 6 0x78c14ec1a1015f0dec0d3405186ca183430f84cb07fa2acc44686810816079c0f081e3080a103c0f28dd12476373469d84a50d56014448a88ef0fd2373425281e303ce23fc0f288ef03c2245414e82ab1a1602bc2f180ab083a112c0b189c0815f376432981e303ce23fc65b861b0c1a102c0f081d707fa19b433589610d421a7c1d785c10c621e243978de30e6610ec3b1871f14b1014635584a50cf218340f081e307fa079419f80d114a201446858653014e2b54336866b15c21a8434f85e515b90146252803303ce078c0f280c7090202bc4b585b30896014442b8cd322a601e4113816d04111aae25281e703c2078c0f289df15821aac3f4c0c7090205ac4b546ab83ce24e40f18a790cf218341fe8d0b0ca6029c5d6866d0cd62ee4350869f176a17961d785c10c621aac3c4889b0e661792340c365193e09b4306840b03ce078c202861f081e0ff426482cd10ca0a4c3408dd11bba48ec69d8d0b19420ab453c8939014e1fa2340cc9f0526183430f836509922194446840f07fa0b3413681e703c61a0464688511bee36fc6a68d1f094a0a846474851991a103c1fe82cd03ce078c65088511a6e33ec1518c8f94f2029c49c4851881e0ff416681e703c60794417825514f2277c49c8817014e457c8a98d091a1e2b7c428844b080d1a06306861f099207840f28deb1b6638346a184ab055a277c56081630d0132366478d3f143e37da3f4c40f07fa0b34306861f099232446e8468183c207946f58db31a8612ac1568b3f13be2b040b48c8c86cb1a0464f864d06ca1fa43198ca306a6194c1e48b7511321b2435e874f01222c2c2b78d431a5e35646a38ca71aa1328e136861b0c1a079c0f081e30c3e022c8c180c709be069c69d8ca31a850d963408c9f07fa033c4468ab306ca36cc6df863307fa1934202840f0816358c306865307922dd444c86c90d7a1e246e48db71b86064c09a8ca78a3e126c3cd4b998c1a18543198b75079216ac1818a9686cb0ff40678ab3193e1934340826d08162e64653863306aa18341fe85b70f12327c326861b0c2a194c1e4869d0d921af43358364994f18dc652c6c30791328e240858b06f61a125ccc1e703ca37746bc8133167e005443b8cea946f092c0fe47e983ce078420783fd059a353404887e8907308c4704474f8c1a07840f18615035216ac3a792448e97183430a85ab19291a0651b8091146e01ec1368681193e19343a58838946f09b43408c9f0c9a1d2c20783fd0cf20b340f381e1020a223441ccd3b1a6e1ec669782a304aa205c8a9881b03ce0794017860318922ccc662474b807200f4662888d1a7634dc6978133002a2c9a340c6790c1a187c06784cf0d0228dc3a587b1072e2a5a3d8c1e103c62e4c44285b7034e003c3c6474b8d8618dc64f85570882112412480390c5220e43a58a270f621c4251bc6810d8618dc306861f0cf2033c2678c9f03c2078c1fe878b146e155c22084490e36003c01c81a705fa20e40fe4a3787fa183433c878b193e187c06784cf0d0218dc207840b03c2078c30a85ab152e06a4007844517320bf451b81fc9733183430f8679019e133c3408637088a327c36183090e260cac3d846818c3e19e420786b50d012c2e30d860d03c2078c30a86c90d8e157c2d58b0b08912e4e3068615072e16aa57bc60d0c2a2a5c2fd85aa8f1b0cec41780cf111a327c13681e703ca07d4038804f04aa205c40d915322f60bf48cc8a971b66162c37a468187fa183433c878d105e187c06784cf081e0b3420581e103ca0d5434089df158205a45c9482f8816101420783fd15ed013e306861f0cf2033c267840f07fa0b3420584051ba2334c91d84a7055a013a340c40b07fa0d540f381e1094e1a04709882f17312bde15482ad2475013e0f381e513be24e40278af692bb186c30f924b08c116ee0f381e10b762572650c4a3094e34fa059c0b304a9327e64f840f080a0a5c0458872993f103c2028499052d3276255842e993708cc1188d86993334143168d1a887f183430f843f0c6213421e5c1e703c20f2a64bc2a115bd24d61258a268adf04dc0998d7087970f2c2b7893501c224422b7c1e703c215ba164c60d03ce078430f803b020a041c16484c88e9f18340f081e30c2a16ac3a781a6992b186c30681e10c3e137a649c61b0c1a078430f86150d8e1b242d584de992332446fb8d3f143e3732648c40b03c2101420783fd03ca323c6ee923b1a76129c156896b13be05ac5604c8f991e353469b81bd8546128c0de4c8f894a287c0de82a11b7d323600180011389322e29a853908a53226361830896330bc412547b18f622b6c58c81fc94eb00d453a4a138d7a284a643c5cb0a79321611b831d03f9320e3088460985317bc2af43e598ee08941f28414847f08fc3e7807887b71b241ed8c2899030e340488c2a98df31bc0c646a983fa1aa40ff4b1786a22c5c5fb4c7f8bd6092210fc639043d31f61248c390aee17bc2b14c7b8c720d4463bc22305d60892639c65514151fbe01f82b704420be43f744518f1a11442f8824898e30dc46134c6f8afa160c2894c418b063102619c6c3229230cc2bd8b1898db1b0c57e413185ee04c2635c3df07b20fe41fb83390d7a0c32634c3bd0ed9319e3c591e10f113196047801098c70f841aa48eb91ce239412888ea98c3188c3374c5f838e))) (q (ReplayFast.packedGroup 6 0x33146718cc9094a191c54881411671047e43c80310c9a22342f08d6d1a5e35c4252811e8bc321e4446817f0c0627d440d91a50c8e257c69d8d551a8e0cec4ea85e11aa121e62a4854f1c491fc666b8d3f1bfa35a46f7817f0a96191a1e5c61b009e18342b18c9f0c9a193c36482490b161fc466b8deb1ad204cc00a87b107951fc664f864d0c36013c3068563049222342c5864f0fe2007c43c854f1c2633cc6aa8d81094a04cc00a899290f3327c326861b009e18342b186450492223430f84cb0b16146432788710c8e1f7c439ccdd02fe35b2438ccc51a5e21460998c428fe3327c326861b009e18342b18249111a187c26586c90c9e09b40f381e1002220bc42886230c6a29944ae821d083a0cec24087f10e9e21c42a78ad912b603445d848719c26378c50f8e3690a3103c1fe883984420f24168482f993e07d40d28ad28fe335542a787628f6318d41e44763998a257c69743cb99ae34fc4868df6823f047c023882686cb3824129c61b0c1a187c211844d099611841e54065802a01463e287a4809f013c64f864d06ca014400781e503ce1d8c03881f50ade2bdc1bd807b04da01946e68daf1ad200bc1af82570542206c69f91cb0112094a032c051001e013c64f81e503ce1d8c03880730896089c32680650f6236dc1538e250fd318c465247b18ec6327c02881e5001e079c038804f0c9a0d940fa856f081e102c1fe8405163a2bdc1bd8073089601ec13687b1044e079c0f081e303ca0a9c2a4881f0d020cec41883a90612027c64986c31a4d1ec66d58a0910f91e362528d368ec7327c1b2804f0c9a186c30f86150ec614f48e847638816103c49a46818816079c20781e5044e092c438806a85ab0e5c2d38a96809f0d9430683fd009e327c32680650c621b24028861b0ac6279c0d2851680cb01441b2826d03ce0784306861f0992103c1fe82cd0216003c03d80650e9e00a434082d50ec60a841548dbe8ec701ec0f081e504aa277c560881722be05ac21742d5881e0ff416681e303ca37dc16a8d6914f2277c099813d14751d3e3a78deb194237da3a7c4a509563832340c40f07fa0b34306861f099207840f181e51ba237746e68d65094a20bc0998a7913be2b0409e866782d6209a10bc9a3015f45544e3406583ce0784306861f0992103c1fe82cd02160192027c6c9193e1934028807b001e0d94136860d03ce078430f840f07fa07942c783c909920b3408580af06120c340fa837b00e20694124853f0cce1074225804f00cb1d8c69b404f8816101420783fd009e085c12b8d6300ca333a10bc9a3102e206c8af89c31ad2180c66b404f809e3772057c1e703c2183430f8365193e0144364858f0792132420783fd059a042c326807b001e09b434085170f1a02bc10b8667034a1d8c18591bd0e9d1e3604580508ec735343d88d3a8e9f1d3c19d8051001e1e342528ddd0542269a3a7c1e703c2183430f83650992103c1fe82cd021601440078e0d0f1a350a340c53f0676163c028807b001e0d9464f826d0c1a079c30f840f07fa13241668109079a199c05782170d02089c0fe82fd152e142c2104681a37a01aa10bc60d0c3e13246d98dab10a236fa057c60d0c3e13246e68deb10a237da028c36500a236bc01880af1b56085c64f826d081607840f18405081e0ff43268d630266069c0d4837b0b16095c342881b0902472c43980191a1101461b28051005e02bc6e68217193e09b40f081e30c9a35a40d381a902660dec2c5868504ae120440d88732396094e00c8d0e80a3014405782170d02327c0198253006a0a743a78cd30c9a359409980150f4a1f145ab8dd88e9f07840f181a706f6162c64f826d03ce1a1412b8481102e206c8a9917b08de194c24d810b05322b7c11386ab0cde1a3c31486c90e9d1aae20286150e8a289c3b6425380a21a040f381e103c6041408386970d2606a40f081e3034e163c5c94217800e32541a940af80a21a041b281e703c2078c6f58db3015e0a640858105093600d410b80070351085e66e81e303ca085c6b6815b0a322c942978e04842f04cc50e884716520e747028e1301bb194c10b40af80a20d946f58db31ba2327c05788171036454c56f82270c9a35b406e8879000e325206ec1e703ca180c66e803500e102be136825504da001c54b837b04a501460578d4300a236cc150888d04da09540578d4300a236cc15083651bd600b41fe8ab3102e457c8a989c715be089c06e883919b903760f381e103ca01e4225842d02da05cc4c740af80a20d94306861f09960ff4559888d0d0209b40f081e301ba34fc69b80330d561204329841d08961d8c05782568ec7205c8af8abb10fa355410b8d468e3f27ec3158d508d570144136829d0b161a142e0c37b087707840f181a681bb09b40f381e103c6079406e84a51b5e268c150881b22f610ec48588f911ce170434fd1890bcb162c0d445c184da12044398d0f0156058c59f443b9346206c8bd82a1094a07840f180d314960cfc2368481014e1fc219fc58b053b07840f181a881bb09b40f081e301ba0a7415581e503c20cfc136848110e6029c6848d0f0066268c150881722be454c21588a515bd0aae0f081e314f2034452840dd84da079c0f081e303ca24e448a88ef11fe0a8406e8daf055612044398d09015610742258407108e058c3d942ab83c2) (q (ReplayFast.packedGroup 6 0x2d2203cc0151982193c02681390c3618340f081e30c2a0ff40f2807906760ea40b48149028e28cc4c886c306561b8c29e871504921d343b04079802a3304327804d1a1201c401a8cfb15861fa468f404d9a12108c30d860d0816078c1fe81e506aa349c2b1854f068a29fc09e89fe8093153c57a4045808a0124026864d19910136488841f083a079c0f288770c9e01e40398227001e00d402689290a5a35d46b48d611a5e35f418c8af5198636042858425093612942558d6d08ea35e2212c60d0c3e265c21f84d10996197444c4319925235a429f854f084a36044cb86c10632145a488c1e703c2078c488809f1499265e0f381e103c6294404f8914809b07940f388770c3618342ae8cc30c9a293a024c1e703ca33fc660892910ee244a022c1e103ca01340228049132d244e1fe840b080a103c256861b0c1a15746878549133d1d363a68c668157006400980ab082e244a527cd690a9235c2489c53f03d2079c0f2864d0c8a332450488770a9235a2055c1e703c2078c05588f50146293a055c1e703c202ac04f8912933f07a40f081e303ca294c4cf813d1935330e0f381e103c6245c04f8a52997f27d43f2814a997b0d148cf42bb83ce07840178023191a0aec6674cbba32611a265bc97d195a32c60538caf815a2392656c1e703c607944be89730152237a524c1e703c60334063808d009d1ab6356830c939b32b4524497d83c607944be81e703ca273405288ec995b079c0f081e3195a293c0528912995b079c0f081e3015a02a447a4c8d804600a46624b9f8a9210f23eac0950fa905960f381e103c607940b78165191a2e7a651c1e703c2078c0f2817102ce2664646c8e1014e25ba5c0c1e703c21ecc64f885d053211bc24d810a956f152c21e4a4983ce07840f18ab71492029c4844a8d805201fc0f381e303ca03840698c9f191a058c65188e492a7079c0f18953170202945464c8f805201fc0f181e504b2327c07f881702c6470c0be8cab0152323a655c1e303ca25cc05389cc992719746494ca98b162c52653ca771bdd329609b8a771b6d1f1e1278405081e09b414b82570c9a206c56e91ca81c700a403f81e703c607943e387c5241e45743d280e304ae32340b18ca3815a237a64fd1cb22c1326e67f864d1a09325609b8a771a2d324e04c847a96171b0c5854c9183ce07840f280e101aa2382647c0a512f932360f381e103ca244c0b188ec976b194c90a4bad805e00c46d74681952e18340f081e30c2a1a042d54b9f83c207940b7816513312dce24d89928fef1fdc3d44b33803a10f257ec6570ce927b6283842b0a3227b257bc27304a92b8601691ca82c30cdc29d816095bb29dc2b74ac183ce078c5954abd83f62e6c0274a79814a29e253bc1e103c629da543c1e103c62a1a559c5a507952a460278b2a950f02440d34a778b4a02640d4404d83ce07840f28911009a238252cc52f0a25275e0f081e5157a275c0b587e0949733fc0898d2e946f014402d4a279a1e00646b44a099b2e19346b849df8c5e38824e0c49b080d269e01987af15bd0f2e0f081e30795215642a8c9b1b75263e205840f146d2156114885492c3162c21e49558cba18c444c492b920224ac05689548bc7079c0f081e304a6178c4b08b73014a29da4b0c0d101aa2b524adc0070b16256a4aec135003210f24add18908de126c129494f83ce078c2408253019a342a49cc85710ba454c40e89c723a610b619d837b0ec102be05791d2840b107c210844b0b16186c0f3861f03ca12048c4885710ba10b42308b33040910b60008009127108168a9915f040a10b46d74939973e20a46d749358c9e36343168df28f1b1e346d948f991f23322494c1e303ca14bc0ad49238916107247cc01319fd239e8fd80e4914b128c5a7489b8452081a41cc62b1ae91a0604c81a680e3079c0f2868100e120be00a801919811d2e30681e703c2187c265869302090aae00c87b284a7079c0f0825305561d2c056890901c2248a3a5c1e703c2078c47c80e111e90aae0f081e30152034c0538a4884a7047c05382aa823f079c0f18929015a23fa027c253009e047c1b2c6391949094e20783fd0c1a187c3a584c9105e0b4464f804f0c9e09b430d8461113620e420e848106ca287c129436599ba0d946f5489b8c36327c027864f0c3e1d2c230889b003e1834264882f111a079c0f18d43198a35246a68d3f194211341498b4f129e2a1c0538cfa9137103c1fe860d0c3e1d2c264882f05a2013c08f863906a20892129cdf719d6094c7154839881e0ff4306861f0e96132441782d1193e013c3278cd31b9a094c6ec482f809e079c0f0803b0122041a3a5c04f007e047c31c8c9f0d860d4411181f515f9047e0278825023d1d0e04883ce8bc318340f081e30c2a16ac1e5c0910351047e64f804f0c9e09b430d860d0c3e1854326811f0c760f2c2af856f0e6e126c26785e1152e0dec5ba874b17321ec432987090d7a1d0c348866f09021fc40d08d3b19a60fc468547f19a8633741f88d128bc3183430a89a50b550f2e027811f0c7600fc20783fd0d9220e4364804f023e00fc64f864d0c9e004441782490a2a14fc28c852d079635d43158d7c879722340998c4319ce18ac6774141894e0aa4424411f993e193402783cb0ade186c30685630c3e132c32781e30fe200c443c811f19ba) (ReplayFast.packedGroup 6 0x1504256429b814a19f468f425383c6079c1b1804519f6342c0688c9e83271ecc052885d027f11bc68940ab83ce07840f2801f004602ac43b82bb191a334c44f8091020e041466e849b053209e41bd8a8681eb04fc05580f5027e329c09b81e303ce0d8c33d88a3008a10f209fc67b01ea026453b81e303ce0d8c0f28877113e323423385bb028e064c09f811302fe079c0f081e3080a103c0f283cf0d02094c6ea8d7114120564326827305fa0a5c49281691211094e022855e832701142af8ce2828f29dc0f181e706c601142058405081e0ff464a843d095904fe53b889f03ca079c43b8c8d03c60d8c23385bb0226078c0f38363113e119c0f28877191a011447985a90abe29dc340837b03c607940f388df06c6227c2338877191a01146ea87c711ca02b424588ec827300a464688771a7d03d633d80f503c2078c3a180f503c60794446813905aa04fc69f8d691bde00a40ad85190a0504fe446804503ce079443b8c8d027e15bc21e8d70827f323444681e303ca056c28c853b0a0638843178a088277155c4fb41398266223407a804503ce07840f181e5079e0e5c16a85b7001e022c54b833b12be04e443b8ce3191a10f209cc04f008a37ac69f8dcd1a1e335c014825d11422174555895a81eb011430681e703c6187c09c8929027601346f584cb1a7e35a4014808502661ecc42e846f08da1d3c240867b009e0334687825314ca194c2c7404d8cf607940f38877027224a430d860d08160784202861f081e0ff4027804d1aca332407a8a9709be33fc5258919125a23cc0b4827312960a6c60c40f5827224a40268d6d1a5e07940f3887719923594027840f07fa2b0467f8a4b01ea069409f82cb12521d841068d750816101420783fd0c5a07ec60c413f808a079c0f081e512b623ac42e8b5b02c6243c4858251121103d6494804f158233fc6b6843b06f648e46978d650816101420783fd0596358c4ad917d23a50136446804f03ca079c43b8c8d027224a4099804d1a8621cc09f80f51582344a07ac1e503ce21dc66e892910e6011408988f10f4a155c2de87c501ea016209fc61b0c1a079c0f081e30c3e079426f898311e6274c0528d12809b04cc446804f03ca079c43b8c8d027224a4022861b0c1a07840f1861f07fa1ecc8e5885d1026013426f824918721b242ab85190f12310c4388cd3198233cc8c480e9179a2a9c3d88cce809b04cc02281e503ce21dc646888d0f6621740278139081e0ff409f817f12be013469d846f08da126c240894f028e0b2a026c139009e223402281e503ce21dc64687b310ba04fc0f1840f07fa46242378481093603340a382cb0796155c0c98425121a013469b43cb83ce078c0f2898111e2274432380a519f5064e319860d07fa155c3c48192828f051c39b85bd084104fe0f281e710ee078c20783fd198a334c8c4846f0902126c25380cd19d63304319895b05961cdc329850e827704e4543837b0796001c0488929008a03ac6f58d69059204cc5d68b810cf6373209cc5e1027207940f3860d0c3604fc2ae88770c2a16ac23a81e103c6323409d85bb06a701ec0d4413b83ce079447981e11342183430f80d314561fa4267413983ca079c306861b027e157443b86150b56078430f867b0796137c0278353191a04ec09c864b0a3216ec2818d171baa338c504811304e624b2281c045026e0fac28145bb808a351c2afc137087904ee30686150b5611d40f281e70c3604fc2ae88770c3e078426f867b06a6157c1e58c8d008a15bc43987b310ea1c543a685bb1a8e04ec697474d8cf6103c1fe87e905a11c560f281e70c1a186c2ae88770c2a16ac1e58c8d0c3e078426f867b06a601145b9455f83c2078c1e5867b152e079c2078a55120605a4540835116be027c53d80d10ec504fe30686150b56079451a81e115ca05a460281e3152a079c4b28a970c36183430f813e88eb2a5c30d860d03ce07840f1861f03ca157c4b28a3515ca2a540b48c05027f0bf433d84df16062f94027813f170e029467f40ab975a24d40554277894a16ca0b6c16d04ed10fe42a8ce7199a08ac667427783c2079413b416d887e05cc0b6923c887f07840f289bd02d22ab2212cdbf068a38da1d4c0450f850c6624586570cdd05862c6846c829337348c48dea828f155c39b40ab8062008c66b409f85fa2c0a03cc445088618dc2af4045808a078c0f3836309322922038cd6d094e35e2026c3451aa9011620581e7080a103c1fe81e5028e01e40268045163a193443b809e809b01e402681470c9a01c2022c04d0032051c02280ab198501e60268019028e000c00081e703ca24a404f8d7510ee193c3158a271ac235f429689fb083e1204245844b157a35b41138b4f054e128c6c084e11af101360a380030002079c0f28d1b0c56348c0a4809f19fe21dc3278a27009a01e4270852d13f6347c20f84810916112c4528d1280f3051c68d862b1a4605240f281e7013e21dc5138cff0c3618342058405081e0ff425689130aba152403c414983c607940b041479932078c0f28019003635746cd862b1b4214ec0ad409f905e23e2038c019002633243278d6103ca079c43b8d690c36183420583fd1ae215742a48147013e01c41aa80350fd234bc5618d78813f079c0f18a7f013e25220a3c1e703c2078c0f281730752027c418413d8a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24aa02dc09f01ea001c02281e103c6108c02f858b03560dec08c810100b604dc07180ab193e162c08c81e103c604e40d540ab8846017c2c58119009e273402280f5000e04dc3d9885d2396206c0f081e303560a6406880e10bc6047c0b580ab027337442c683971bcd02ae0f081e30846017c2c581ab06f607940f38877000e095c13980ab10e619346c940ab800e079c0f1846b015a02ac48040e383c2078c211805f0b1606ac689858d072e34aa02dc1010846017c2c581e103c606ac1bd81e503ce21dc04f80f5000e011402d8d171a1633044948cff035204cc0bf89f5001e1e9464f87eb0f8a0a6415482a11a3e3424319870904420cec113870f02e9016e080842300be162c0f081e303560dec0f281e710ee027c07a8007008a016c49481391992334c09980e2827324a4211805f0b16046402789cd020207840f181ab06f6027c07a8007008a044c08f816302fe3594071c0e3193d047e0f381e512fa32bc65640e38846017c2c581190202013c14c85e30156092202dc42300be162c08c804f139a07840f181ab06f607940f3887701ea0114306861f1baa338c0898a8d01c603ec64784cf05320a843198db7007e088411391bd00b50406211805f0b1604640f281e710ee027c67d8cc5020e04046a3411981320a72083c1e103c6162c0d58d430b1a0e5c6ac410183ce079453b8929009e34bc0bf8cb681eb079c0f280310271027e0f081e3012206a404f8a871726027c02781e703ca24a407a813319fe27340b18cb681eb027c2c5805f150e24a407a803506f600c4003804503ce0784080849b02160a640838d131702342a083ca8706f6013c0f381e5139a32dc02f8031000e01148e588130122108c164887302d245345c08daa8203017c018804f000e079c0f2813f139a32dc022805f0062001c33340fb83c6254c08f80a9014e29ba07ac09f0b16017c04884230c1a079c0f0861f020e041426486970e96163c306809f0c3e162c02f84230122079c0f08107099204143488a87009e17843a28676813f02440f081e3034e024414e858b00be00c43ea886509362acc003804506f60c6c01d8101013e15244488e1d1b6e375465182a3193d027e02f8031000e0114413814715ba04dc0b28ca5013e38746ea82a313ad02ae218841c80bf017c003c00703c2078c1a9405f815603d407d805f026e04cc6f789291ad1017e05580450f6621d40b3867b02a6017a066c48b0841017e07a80ab01f637ac0b385450a8201143d9885d023232e40f381e303ca0524027846f0902033426a8d0f195a017c05388e482cf02ac02280f501f61a8c3f287b310ba046429f81e703c607946f78ca7125237ac6b4846d090219ec322804f0a3203340a68cb11a1d046633d81e703c604641b18a90823303d405580fb02ce01146878119194e1ecc43a815389160d0208cc0f502d6059c05580fb008a013c6f589cd0f66120457840fb8a7e01140f381e303ca21dc07d808b012e0264027811900d21cdc24d815302ce05ac09f89cd0902105c0ad8cbb10e504fe0229193027d054e29f81190e6e126c07d8099012e013c048808b03ce07840f181e502a625bc4d088e1131a0694052899519f6342c09f82510d89054e29f81190e6e126c034844b01f6026404b804f011607940f38877008a078c0b8817302a6237c47287b30f4a21743e2813f00b202b42348cdc82a7183430f809101321cdc267849b00d2112c04b804f011607940f38877008a054c113816d198204fc02e87c910b905b60f281e710ee078c0ef8977195a105c3228b9882a7183430f80910132133c24d863b012e013c045800f03ca079c43b861b03ae078c11081b303f6190434c869302da064c0ef8983131225cc4c281a507aa139c4bc86e1073e054c4c341df808a029c0528cbb0fe1064e6608d1b046634120b6c04f008a078c0f28971032626aa08cc0fb0132025c027853f001e024404581e503ce21dc20581e3081e0ff4165824b03f610fc0b683550c6e112424d81df0132025c027808b008a079c0f081e302ce05ac4838a4703262a7207dc53f01f6059c0b592390232094c33d81e503ce21dc0f081e3009e06a40d3885b0816103c12583fd059a079c0f18b2b03f607da129d23903ca079c43b8045081607840f1840f07fa1fd433d804f0596092c0fd8b2b087e241c54f8a47153a1ecc052885d19f6035409f41198232227c0f3816b03ca21dc20783fd05a619ec30f840f0d6a102c12581e303ce0d8c0f081a9034e216c0fb86ab063107de30f840f0d6a102c12581e703c2078c202843f052e241c54f8ab5148e2ac414d8a9c81f703ac33d80fb2472013c20783fd059607940f388770816078c207824b165607ec21f81df92e2238c4d589ad247a029442541cf8c6e1c4207dc1e103c6046407d81a6823312e42b840fb86f629dc0f181e706c619ec07581e510ee01140f081d7081e0ff41688aeb0b52216c0ef898912de237c4ba87910bbe05c406887b3198a351c6ac81cf19f621d446381190a821cfc07d85070b721e820efc85b0816079c1fe81e50cae122c0ef817102e6094c4748303249607dc314425386f6078c0f3836303ca21dc202840f04a602940538cab13f20a5c17e83032496263a0efca7703c6079c1b1846308160784202840f07fa079447089a913321e442ef80a703be) (ReplayFast.packedGroup 6 0x1a6a0c0c007051105b6003883682d7001c1474167800e1e3a0b2c0070ac9058e00388ba82b7001c3694153800e1e8a0a4c0070e69051e00386da827f001c36a4139800e1e7a08fc0070819014e00380528233001c2714107800e0e22080c00706b903ee003819a81eb001c24e40e9800e074a071c00708a50356003841481a71154243841c8183001c01e80950886302c23f40ad800e12dc25c84530b9a19bc33a80ab85ea1d92053c4bb0ae102962c684cc813f04dc4ec921d0a0901e62db86c7072e0cec4f4875880e30254539405f8182258a02dc28b1875015e447915d09560aa44d782550d4e2e9a027c0950309013604881d114c1011685b862b2161001e0f181e71a02001c02281e303ca029c04880f5009a013c0ad85190f6621d402f87d100be015c02280a7012203d40268007009e24a43d9885d012e016c2408d471baa129416d405f80f201c402b804f1252078c0f0805f0b1606ac6f7858d072e380203cc057008a029c04880f5009a001c3d9885d00b61204444407180b6029c0f281e3009e056c20b8929001e186c306807880af0114053809101ea01340038099009e24a43d9887503ca078c0ad805b082e1464007860d0c3e38143e885051bd614fc2ff8442809f0134053809101ea025c04c804f013e001c02281e703ca01c40528dd11a8602ac6f5887719ba21cc08988e50f4a09cc3e28d9300ae089c55e40ab814e02640488071014a350c04b8dd1009a187c07a809f000e011430681e3081e0ff421187a90996483c05586c315120b44706874f055228ec53c817c81570114053809101ea013400387b3108e0264306861f0846132c03880a5012e013c007861b03ce079470985630a9e2aec1e5844b00e621ca052c0a5014e025c0488d3b008a03d402680070f66217402d8099090211ac24d84a7094a37746e686530c662c2c31440a5808a029c04880f5009a001c3d9885d2396206c02d8099012e013c007809f0902079c0f081e303ca462416d858b03560dec12b825904ea09cc13780ad1a6607fc55e830f044e029466288770c9e01cc6508d3f0f1a112c6a682a701550296053809101ea001c022804d0f4a1f1435187e5013e05fc1d480a500ad02b62ec81e703c2075c0f181e5093e129415280e101aa324447a818102fe060c2da87bf197221dc6594071809a016c0538099012203d404b8481000e01140f081e31aca35b4697825d2396217440d918905b6162c24d84a500e206ac6b4865306f618cc12c862905321d24352404d814e024404b8099001e186c306813301a624a436482d51aca35b469780ad0a5a303c61c853f0b160694026830d0ac60cec1a88204815b04cc06989291afa02b4069c133026e078c0f2856f1412056419689de814f016c0f081e30352069c053848b1725029e0f081e3014e069c1c981a90b160dec099809f00b6120453b89291ada013c6b2868504e635740ff832b1afa02b649481331071029e2e0867b00b6029c02280ad0062001c3d9885d013e120414e858b08da10ec14e8b930d9200c400380452396206c40984231ba2327c12b82731b262af411380d315121ec47098cbd1b65034e6e8860d0c3e13244328e0d0552350a068c6391131029e245805a813f029c6898099013e02b619f805e813f027c68b85490062029c6898099026e001c02289610539029e04f8d17026e016c2408007008a118c053809101ea33ec3d980e310ba09dc68740a783c2078c05385e500bd029e04f8d17026e19ec685805b0902001c02281e103c600c43d9885d0d3d027e33d8d0b00b61204003804503c2078c53b89291a2633fc099809f0352162c02f91890062464a04fc92919fe04cc33d8d0b14ee344c02d8481000e0114007809101ea33ec3d9885d231216cc2c5849b094a129c61c8d0f1a3e105c433405b8cf6027c02d80ad19f6029c38f8d4881571fa46aa40a79a7e03d400380450c3618346a3855d026e15243d9885d014e04642c585ba814f34ec0f1804f1a86041c05591890152029c53840ad80b6027c02280ad1a1e03ec0688d17026e152407488291a2503466878d0b196a03d400380450c1a079c0f081e30c3e079453b89290996344c67f84a5026604fc8e587b30b16206c42e81ab05b60dec64f825701a223bc47f80d303060eac26e886281f7016c0568d0f1a1632d404f80f5000e011430681e703c2075c0f1861f03ca03ec53b8929009e132c6898cff094a04cc56a8ab9027e245452887a905be0eac2d8920f0376039c4cd844f054a06041fa40fb80b602b4687809f0c3618340f0861f1a2e15742a480e90996344c2528ad881d3016c6878549026e027c07a8007008a258408c40ad80b6027c07a861b0c1a079c0f081e30c3e02b404c8a77023215742c5805f0ae2126c26880e901f62b5c52980a7122d03a620e844b03ce079406980fb01d223c207dc7e910f103a60f181e51302029c51140d3800e01140b1816b0f66211c21440ad8c3618340f381d703c6187c20783fd009e132c4e680fb0bc607340e5874f01a60b2c33c811f02d202ac2b186f1015a249c47b892509aa16fc383870d125e03a43ca8575110e1dda056c6f10156273408f816903ce075c0f180ad11fa25141d5820d0e0e1c3448e895712b20d8416e879510bd02b60f381e3015a0d4447d40ab939a047c0b581e703c6)) (q (ReplayFast.packedGroup 6 0x43da345c6550ece1ae437383970eae1d4c381868a8eef168c07147638ef6168c34c468b8caa1d9c33887b50d162eba3a7c6370aae11023a6c52f0d9209da3a5c6670e93167407146e588be107c2c180728d0b2fdc1a886390d0909a604b839312d2140c134445186420c9c06a43e38b4e299c44283970b6e1b9452082d907c6196c50884508e8b122c51e89228e6b122c2b881850e691d0e09b8ab68e7f16d41548c2f102d1cd6210841d09d6094a1b8c37118811c7e01e88668e2b002c00482a322ca3122387c39306091c3632c8b9b093a1eda383c2a1134600ac8f2413180be101409846f7802a05fc0998cbe8deb00fc31d82208dc3168444e46db837e2caa257c5a50132045423c8627096e12bc28a85170a8a15dc2e780e28dab31248aa858e8da7153c1a28ac280af12ac016807b0cae248c245844b00ae1f02055c767083a2f5c055866e8acf1cec34441878a8e46ea03bc03708be159c0c3812d047601da119c22904663f9a1face7b07ea39ba367c22904563ab2362c22904563b6a1a5c34b0ed91abe30486170ab91aae07d841c8c3f187c75846a98cc211da34fc0191c951a6e0158e628d331ae432a8bda8d2f12ac5924693826e2c4a348cc270d0b19ec3b041e183c20c6a340c52d182d013e0278095033612cc2b8467d8e2e1c4c1ee8b848cf731dc112883b07ad199e28b85150c9f154c326c52901c5027e2a5809e8c9711540714505888e30a422241038bee040c58244ef8b4a2baa233c08f08cd0ea626183a888fb01a423e8620852b01a414a862081f313bc07c43d38a8e1412177c65b07a61a941778b5e8c1b0ca4361860d06522e8a320c3090c820c2a323c32d188a0c24320c37b067602ba30fc62b1d59186e312822303fa088410c81fa8c2b0ca4185860d82b60c221f3c32d18d90cce2c587de83a70cbc0e9833301a90ece27a8672856f0d5411a80d484230fec1a6824a841b084410683e7190a0adc06a83b307ae07fa108c6150c1a08440fd460d8c2a0f9c6118c850c1a1e2c5c287870c0e2cbc5df87308c1b08341f3860d0c2a186a106c3e7190a0834611861506160c8c06a861b85d607ea106c3e7190a0adc06a83230c360834182461b990a0adc3aa80d48c2b0f9c642816a8c1b0e141ca80d5190a0b32305c31d00a517fe40c85e08bcb47648bd84828bc704cc42645e1810a1bd22efc07d0042044c5a187a48ba71b0c623803718da18e41a88c7b061a0f5c11245cd8c6e155c28b8513089224ec2f485c30ffa038a208c659082107961d881e48b8317a427480e28b7f04dc3d245bb8bde04622dcc2b504390dae637858306d631c2097c631025d16d60418b8e81fb0c2c07e830c8b6304cc0ff81fb061e089c0a789b30e0111f62f7855e83c3003c29791f50c4e11f40f0841e88731694246848709120264297852501c608141bcc5f30bee2322102c1af03520ed42e941e1882e1454288862703c1057e04c85a5040a0c6c0af8417087214420afc4870912107c29280e30aa612dc22040678d7a1bac574815d188a057c1bc80670685101e4e484ab1376101a07cc0f9160116a65148aa50bd2123c4918aed084215fc2eb80e28b1f0a8c54d40fd86ce03dc07e87ad00a509d617e82ff1415086610c821b04e906ce31d81b28aeb025c133c659050a2e6c134826703fe1dd417583d68adf0dd4125456589161f522afc41d083e13a41294191832201722a2c1a90d5e06b22a0c399128d14c609280c684a309241288c388a1f04dc45e4503861622dc02944e38d8e025c0fbc5b703ee2bba26fc2ed0f95136617c836901a904be3bc865b0d39018e27c8063025d06ee01b81ba862b136418a44dd871e1d641f1830c85a30fdc20182d089ab129c0428a92895b17ac2d54007800e284a16dc2db010e464a24fc6bb0a62144a24ec2f90ec9019e033922480bf13d402f447f95b61cbc35b86ec88f71b042aa851687af0ec41ec80d4823f0af432f826b0c6a2c8c1eb811e88eb00fc31d8221036607f40fd827587be09d2238c57115d603d4491446b8a4a038a234c00f08f603d423e44678cba123409c445389460a8c13c444f810e271221fc3450a9e05e221dc4ef026110a62a386ce884b100c1fb826904c6197c169441589560ab4473440fa07a18ac820440d8c563a4a205c8dd100a2162202c4f908390ff67e682311fad0fd61158e7087cb168c3ab43d58c5a3aea1e5c62d21bd0eae31790e4875312d4071439f893210821c4c62d1f850d862a980e286bb08a400b89a686a709cc00d91cd15350d0629b8340869717342104341892a108219fc66f05ea0a5a18bc52f04ed0c0e2d385b718a6221216fc63b0e6e24ec2f480e285bb021c03f8f2885ab17b42f98248859700bc10591df02f50b26331865f0f150aee1c9830c84fb09f415782628567129c618846e854b46bc46c851917a508f611d823d01a90a761a8830c85371afc32d8b4a852b17bc20e84e902310a3e35d852d04ef09dc28940bb8842107c24080ba8513471c56f4007800e306a13bc007180109d60038b6c84df001c1594253800e322a128c0070c1508160038c0c83ef001c18b41e7800e302a0f2c007160d078e00386a883c3001c37b41df800e26da0ebc00707c9074e0038bc8839b001c23841bb800e0d2a0d2c0070529066e00389508327001c55f4183800e) (q (ReplayFast.packedGroup 6 0x23de194858087b308e401b819707b208720c8c01502fe064221fc17f087d23d60158ba491e704cc5ce4581984e056c56943b786561af4509858104220adc1db830a91771b0445d48f1a2a2128c49848c9826a2d4a22fc45f1191205624d8ca88c9b205432648a5883e120422588a491df128c15188e4905f009441748ab915610f2476cacf00e5231e4638f2c91d72abc475911b094a43fa475c4ab094e43b2474c033238e467a473c1ef042d2396019844d237e1a2a44ec2a9193d1c6e1428bd88e2311b490d82128c1709cc3834313810e0962094c12906262b3446f44c38e222d4438d44bd9622182a1e3c4c3078d08ae74e8ed104563a32258c65d08ee12c425e44f789ee248a1e0c65706322bac1e086728d5714a42d282490d562272346c657182512fe25984be87830f042e344af81321694257847885bf1b2416f4593811e11c229ec6050c0e14f228bc5290b26038c34685168e93115c20c45c5883e105e2e284f1082e115c3a4851088d7172c23545c58b8a172c28848e3849219142ce846a91c300f422148df8072110a0f0c48d01320784102464d8aee193246ec455083912ee36182ba895f12ec25748d59196038a468c4930839232e29488ca8fdb22bc3f68b9c919f115420f48c988ba038a37fc2a30dfd079e32b80cd0916034c0f384770862248a346c5e70bde11da337c66f0d1a18a2463c62b1e61205622e841c8af720542bd4155807211644e7815517510b7e31d851305be145a45ec137173a46d44f248bb8c722a142ab82df0a25228e8e4881d0ae5228622c8ae8913f01f479d48918032006c0098e6e8b370c341d883088b27166c2c944b9891612e464946ff868a1bfc4ec488d9f9a006c77f4889868a1e2437fca2d0dfd221e0188133239521e6151915b0b1d21ce11a823701a921c61a38b3090cf0254245874515d610842eb804f0a79105603e8113082921961968c4487af107c643841c857f21044378c548563151c434405385620afc02983d717b1218e1c080d485bf00fc16f485f805217d242dc30b061a279c1b383f7067121660ab878088230e04049841101a917d604291ca85b31b1c186875705b2196c3fc4067865a019a2b9d1d30e46271a11dc23b0b7111262b985f50891215609b84d2864b0c944da43d198721d8456981ad18a60f42426c02d095626fc2da484b802a20fe09a85470a3e277241dc4a508691f0e29780ba8667303c340853f06651e5e186830b0da2314c62745798f860c22087c091021d0dbe1b4836f184d15762bc855c80bf026c03887d50982251c16181a30f2e017c085423d847a2a82165c08b17dd09e604182a1231a1e92070c4a7055209e206dc10b032a031a06cc02901b20b2c0bd86130fd6036c35140d99076211c21780e101b21ebc8a6483ba392250c06b914c907312ac1ce45c98d8e0c343ab830b077a0d9c06a44ad919e069c0d785c9095920de01380331d0920c657c857f097f12fc071482f84623122415c0151d09207e00a8e90903312343ea44bd897a038a402c7c50e011fc64f0817c8fb300bc3ec47ef86ea20fa3f3c2d116591f6601480231cc109361fc824c8fa312345b347cd80fa006435147cb93c62d4a376c2b901a91ba64fa87e5029d164e2c980e2872318cc1c845818dd21bb42c08a828f9318dc01f87c798da0d443e1c67b06191f06017817923be082a358c65301c61244358866e85bf170c3fe82de8f7f0c2c0ad8c888f6f00fc31d85bb85c211643da85bb08891ed657689ca86a701fc1a947a38056239a0c8c027032101de30b80768bc700c42f142b786d20ada2efc0130bbd0dae364836a8bff129c2ff441580661052159c085056510fe017843e818312ec060404d8c1201323d0c35118651b6601e86d88f3f04dc40f4795826e2cda3b1c76303fd08461fc821089bb1b1c26e44078106101a3c9c08115ed019e29d8066823f2bfc08f42df807e0b7a3c8c38d1855053e099814e8f1f18d43f746cd80561b323c6cb3b0f9906de1b781b683c316940f04789805e2dba2dcc03b0b711c7e04189c88df3009c4bd427d811a09f2053c095014d17e63198a0c855f0abc37c44c5898a1c7a1f4c5f907d11c4e32a8bae8be31c5c2f887128efb021c4c9449d8a561264149839b021a127492f876280db13e40368bbc8ef71f6437a476383f6108420e82830cee19d4329849c83231134118819112f50f0e01383c315bd1c36386841c8e571abc0f34055a2be009c02a89c28af71c6c3898b1f0d5e17cc2bd80e28dcf112c29546998cca236202ad1530fce05e402a85ac8d1700945aa452184860bb429082d2848f093412383690e11102e2f785f10d4904ae095807287ff102c1ff44fb8c5e39b21d9c4fb07650a2631790c08167021c059416580660a22095c0e30afa04b409582f702c919a6317913e8b8319a420e43f58c5e3b721d7c62b21690b96249835885c7117462c42d78b1645d2083cba10d160fd435c87670dce0dcc1dc8106836b1e4c1d781b511a2235436e882b05ca0b5c171893e87fb17c45b542e585ca0772074c4e90b8203a434c43d987b2014a1fac76707ea305420f43f58d721d9c373872b0caa19bc24a84910ec6038a119c3f504660ff2397c2f50d69041e32a87670d720bd408380d50ea61dfc3be86b50c2e1cba345c6550d721a2c31447038c5a) (ReplayFast.packedGroup 6 0x8a451a86c494b33d145da8f648b3f3c2445a859e93bf277c8764907920e1e9252ac01d002e39da526c137140b152447c48e79da6246c47349718c06406a48dc1331cf123a609a86ac91cf00bc35647af89460a8c3f047578122168c0e881a88ea318bc81546ad8f5e1ab21fec75107fa1d5a441c09303ed219600e89d08ef301f44f24465a33e23a4409846511051c4e0128e668d67025c05f469583922faa347c695187d121641a81ae81b30364347862d072e16dc00e801b1df212147bc468f8c5a16dc19d80d9003a006c47383970b6e138c7fb8f3b090b21ec16582ef8b46230214dc65517ae2f5424086a7090904be48d8a0517ad036634782d901b2162434780d9110a16dc1b3833b072e138c363865504021c4c1a788650c621de414d875305de162c2d187670ed6126c460833901aa0b2c359812f053218b47d18ef904e602ca432c62d1f463efc04382a3005e458c2df47138d1e18b406c8713072e138c7d18fc3010e26947d380330a8e18bc7e0886512363de42c582608e2722142db865504ea1d9c4a740d98b6e0cec16c84e30d8e1954015862d01b2434c1508a4f21ee295427190d30b6e0cec1cb86c70caa113c136862f134a18a4389912a81b316dc19d80d912e218b41cb84e30d8e29344c18449026a18bc4d2900510ca4402526cbb5217925c62db833b0c5a1b1c32a8971149a43fc52ac6370c5125c62db833b110a18b432a82750ece29344b8468f936e16dc16c833b0d1e18b47d680d922211a3e4e485b70676138c31690c9222243b44d280830d1e446a529c6a7135d29463178fa4949f1294042802b0542260c3f0854d02e21122526c0850d1f04dc47a42d993ee169c1f188850b6e0e5c18182d906ce1dac19c40d9826e152406c42af8932046c14382af07921a3c92f4a4b9f7e156c7e14a498c6616ea4edc9db0f1116ce25385b2948f18ac7344a418c563ea251ec7af0f1128ee319880c946b269475d4a338b161782516c62f2239184e2a783450c2528ae316900494530d147dd4a27a43a1e22511c5e5102528462f28982941b18ac88a4a09a1ee18ac87d49ff936e18b486449f983de07b43834307860e260a4f6c62d220527a63168ec693cb18b47a849e38c563d424f0c4590a5507de36381f693bf269488d49d78c5a44b2115c201045208aa1c2c62f0709274e7a4862b1e8927463168f78929f18bc4a749cd8c5e3f024e4c62d1f591afe35f863724892716316911a937f18b487643858c5a44aa19fc65512361d9c5eb8385072a0cfa4dec54717a126ee31690bc936f122c5b3489d810622724d6c54b20c126ae7c7862b1f1526a64c7905a934f3e1425c8f8c9343411c25c904e933f2fec82d499b9e3e00647ec49999122391c00a8efc932f3c540098e86932b004c79146ad85461ab464f48fd8842112c47e498d80ce2632206c40d1d1d264678a80191f9d263e315905e931b18ac7c749899e2e00647e849878056397a4c1c813103615ca4c0c3450a9e23a20d2c49b0b16061a064c1a5019125f601991bd14c525ee2458aeb0ae2162c24d89ec92f3019c4bbc62f1ebd25d63168f0892e718b480c49718c5e44e24b7c62d1fed25968ec91a711fd25863168fa28b3f18bc7b344b18b3e12c24adc62f21b923fe47f83d292b3015c2384957862e3fe24a9c62d1da1254631690d28fbb18c43ee494f8c5a3f0234dc0250d35252e31789498c5a44024a2c01b1061219e04a873510cd24fe0178742906318b47a242798ece0ce20f5c02b167e07ac13c40f5906203d246cc02b04f103d6400848d11b203d45514831811e20048d788d9155220c249dc62f225524de31691288e8f18b47d346818c5e441a2c4c62d1f6915a631791308abb0ab41594307a2f62e3216bc6250c4646943a342458072273c22c852506d623b41be836f04890ae660782d70d01098609a8b32844b191416b8c3883771b0c1a88935006e089411180d10aba0ae40dd82610ad20c1c2c487a10c0e1e2a49ac351191213c633e86e3083e1084278858508c124c631085050bde185c2674247807e091c591492f8a762ba4210844b09022d3a16bc53f05ad24b62518b390a32109a495c03b22cd24a6052887f0f291f2e09a87ca924f152c394492580461d0a425c0271095247625185e2923316344c949179326156421e4915826e2d6a489c1370b1a1352488c0290e85097e29f825e921f197c31447418e822e32486c031173d221e00e88868fbb454c8af87790cb600cc8cf8adf06760a6457387dd0d49242e29f8a588bd717ac26148698dea21a2484d1a513e919f6361867d0619241e593915303d631221f5c08707d6084a356c37b0d59240e4a18b4c8dab09cc36a4435894610d22ddc0390b751bfe3b886fe90d71af41e44717926e203a37ac58b0a7e0922224c02b0be90abe32a82872442104a123c2bd0c6a00fc3db84490dea0abc12346af82d62e22321c49d0ca6190a0c7c33723c614ec0c741f9990a05ac0fc45f190d61f8c0a7455d8c721c5c2f886af0aba0462480cb7f10851fb63f68a428f8f1b0c3e3455989362c6a1f6c2270dea06cc14c833b07d901be19b8ae900de0e9a223c63708b200e422341918a920642223c4470f6a156408c48ff9366289247ec51917a123ee09a854b068a2e74208d1df0f11064e0c9838b082123e64ee89b30fa5)))) (q (q (ReplayFast.packedGroup 6 0xa0660e80d506460e0456941838726025c0c181d9050220d2164c4030fcd08f60408085010e3bc20edc5f90479073e32a82c882db073c0b681db0c460b2636485a713ee0e5c2db87f90eb1076e0b686c92489073e3198b7502db1b240b685510c6e155c54286450b1616740e7849f03b60b2425a895f181e149415484c30ede17fa24fc5570881076e32286c903b6127c29387310f76130a2a8c16d0a5a1d3437984b50aa20b2422d85c512bf04cc7f0452d8d922ed2220c6330492191421b85c30a4a0ea221bc2490c8a11042e1859d086d105e32f8268859304cc7b9416d859218cc31b86c90c4609a4535841702da001c014852c882f18cc31b8a6b16fa472c315889512be18dc319841714c2425a535cf99216242bc84a845b215505b60b6862d208640fc7c0904508b640d2530d0b5216e050485942c98d920b242ab85cd150a1914007801f0b1616740e78b7d1326126c3a78a6b08aa1442164c5c50591293e28c830f0dd10b26527862b0592257e1478f9a85931b24147895f216a425c22d90b6839f09a457782bb0dc60d3c16481ce949f1b247cc90b1215e425422d83c92155171604b85c4919f20841aa45c58d920e4c15d8c2513cd1406312831686c316ec297825b0a0229a446783610b8928d63158fca941f18ac3168f8e93ff18ac7d249df8c5618b482849db8c56422a325c62b0c5a420a1f1cf990c560f8c7cd452d8c563e6a21bca6b0c95105e29689fb083e10dc20b49cd850a2b445cd8a1b0cb20be42e849cb9f0218b47cc495f976a42ca49dc62b0c5a410222dc45b055214fc57982b2921b146429f88508fdb04cc3f645178a4a145a337c6530cdd036e04480da8a9b00ac2a646478d7a191a192c60506491406307850091df04dc5d9485989161a321e0c48b0781172626e85c88f7f1b0c3df47c7826e243225ec4bd15a5121e24384208c9f149432747658eca248a0f0c5a503c1173636085cc8e5718e43e3471b8cb21c6a037c06f17f913ae2458afc8913122421044af8a161caa0afc15f095d11fe1dd885883b71b0c623406b83d201aa0dac1db036902b627580ac86ef0ddc23f40ab8caa02aa45dc9cd1f1522a6477903c82db05b445488bb2129243e319890e91771b241c9809715de22dc3a6828f11730ce41dc842484d30aec13483df12d122a601f828f0e0a1f764ad904c8f1f0e4c57782bb02ae23040d346f382663fba2a8c1331fd912d60998fe882db05b481e8f99216224ec364853f0aae42bc22d8bb52155116e25386f3085a1cfa192c5950fba30e20b6c63b007e1a4419d82df0aa214fc45d86c9010e116c8408f8b20fe1bcc83d816d096a08f20b6c63b007e1a441a6834706760b7c29f86c9088a1e3c0b680d51d1e0c944af8fd68de7290c37981408e970aa4159445b8c7600fc348833b05be154429f88bb0d92021c17685bb051e08f42fc84e904b6116c3a58871148622a4317888f02823f02438cee112be40a23a5d02712be3b7a22dcedb12be408a176c2df0aa200fc31d86c9139608f63a585950ccd05b631d803f0d220d341a382df0da2154c2a886c908b6038c2ca88b91872173c0d5838302da08f417688709277303c477c62f215922260148b64910f129c39f45db8392176a280c1c10a01144607185950a221f762e785448f270504507871e8d8b0aa40a08a0f0f25109e3018894867f3a344f08f1a837b01ac19f9073037a3e2436284a7055a021401586c700d6260c18384a122f6162c0be80e70b6616dc1cb81c9067606bc227808b084d06f607581bc884f02a478d433f80d606f4315839120e906f60359059037a41cc03584e320961b1c035833f00d623bc0788e8c837b01ac2ad907720b201ac6258e8d037a109c362c4e32095109e363806b0c5641d445a8fd500323c6c8b5833f94223e220dec3450d8e01ac07884e31f12293c825412f893214ac210844b0a3226f206cc4270a322c92062c62b20d501ae19f82d901b201ac062801b002e18b409740c989320322097cf5b22d63b42062c06b0c5a24ec362806b136e18b48888087037a3d6c363802f01b24064099888712861ab43d2881310ba44a4444826d018a08ac3c487dd2259031604486c7024203140e18885072e22dc0978338837b01ac4db86c50c5a01fc1399111037a44a4444893b80ce24ea444c65b0d8e4064443881b0c5e095c8958767020e0dec29b83e50a661ac219fc62d05b2036403580eb21ed06f603580d91106434c15184a3013a09cc0de80b30902162c19f893a8d8b0364035888312a10ffe2a5888907fe276a2fdd1d9234e31522cfc08701023cea035c0d9110601ac3168017003a006c06c859f22d639ec45a83f480d703644db89ff0c5a01ac2fd808714c917ee0178137010e472c40986c70d5a18b406c85fb14b245ac8c18ebb21fe08a43f48789220517ee40d8809010e0364139825706f617ec18781f301e21b12035c6c7026e00bc4ef8549146a01ec03f91690b6e3d44763833b04521b9c0354a35826e00bc2df86a30d5a457c8d2911b0fd223fc88f49df8d8e43b401e91671ea201fc35689de93ff04dc06c89ff0c5a298485e8549146a3cec8b586cf14ca16dc19d846494cb152409b802f11f128d60178137146a0362530c02f026e18b406c803d22ce3cec51ac0812396204c04885b722d20cec36782088d8b) (q (ReplayFast.packedGroup 6 0x2a0432e85650a8e3dc409a82a5034a3bbc03d8a78950b15947c84a8380fa29e2540c0990e6929fe09a81a595d606942b84a7b8d7a105a3f7c0990fdd29e609a801911f11fbe067847086930d243f74a6f8cba29bc128907094df29bc81d89fb127529de8e99155192d29be32e8251013229bc53d8e8c88d311a420e4a6f8cba0944625895520ed211653788e514ee415c8349067108a41245e582690d7a0312422d06714f23a2c42280f11f0d21161519067095600cc2a4884494ef29dc4724a7d8a8e30b449e4a7b94ea11c253bca7714e129e6226882f1026476443e4a7789fa219a0c8c1911f9d239653788e50f1629bc27788e494e7169461c82490aee026429484bf887212fa472d05920ca41cc4728a71813211c2472d071013229d474688e520961994134862b0d7a41d2472c2a3185a2392355c48d0d5646ba4fdc48b13f5003e00785710e8a4a5c4914a6fa07229ae2778a618132219c23844ef813213ba25fc4bf08f1125e013844d0fa507160458497038928ee1548352946b084c516c58d13ff1464919842091db152c3f648ab810a00843a0c8ab13251566154802106a505462c6877102a215643a048a18102021c7254387870e071c0d4460f804217d22e5c0870bc2129c1548bed0b69141604080210bbe1a544c944f580321c92074c2e301d1113e227821705463eda1bec62d1e5904b622c8039114214cc47684f5025a102417b8a2f06f904ae22c803901460b8422285ef0a0a185c095457d8b1a245a1fec58d056504ae2be860f025503a62e5853301d21d9c0cd84430bce0ff20dec1bd00d641c24f3d03b133318b4852495fa13e18b481c495b886e433c04380811e7d234604380811e4d22a616e9090850332141a682808fdf0c8418447dd9ece18bc78e443b8876041231fd0830c5641ea2e2c93b115116f631590ae8af309b42d840a381d6028a21bc08700fe3d5a0afc9df0fb904ee84a862b212d028e0af80a2815f1fbc91140a3814602bc1478360815f16f405186c90e9a160413b830f06460dc428c8579016a02bc09d85c51d9a405486780830dd102be2de86c904ee160421b8283015e243c31f40af8b7a1b2413b858106e202d4191857901460a3c37886c903b6130c1a280ae91234494315911e8987433431590c8827704ec261485b850631822dec15f0b7a028c3c5d067051e03122dec15f0b791e16316909e8b7b028c2a9c28f093f18b45164455976e31fc3c242518b4a02641284441818a419a1b0cfad0c563ec2126c03f063509167cb806b1f0d076e84f81b38c5642820b6cc770366093453640a38d921154051824511ee09dc2c0849f0a521494628844103b6154c2de800f0a89028e0b6828f08aa1b240018001048a23dc13b858106d60c8c05a8361039e130c3fc85790f160d142ca84a723320ab4409880f094245ec44780e50b66212402380a31cb516562ca8015003239522bcc63b007e15e423a834d10e51e2e2ab8019118d09160b684550e9a144c3db82448c9f0c3436881aa88ab1b24465827708aa193c471474f8d92216a398c8d101c5115622a88d08b9b115462c45959e16004c73e45579dfe004c73845139332224400b801d1c8914463158f3c898718dc2ab828f0d8217345428513001e16542ce85250a22130c22a874f07521e2c5ac83f90e610d861b0895b1c860054776495b8032004c72e48dd91ba397c00e8e5c91bb005c00a8f70917722ec00b801b1c8522ee72f80131ddd21c67fb862b1ff520d6770862b1dd11fe63fc8e5900323a023fcc013002a3c3a296c52d0f7600643f3ce530c56395a3ddce7b0c5639fa296c013002a14b23c7c8c700263a8c3158e9e8edf3a5400a8fdc8dfb40a431590308a5b3c343158f088a034144315904c896b422c315908082db05b421bc52d039d05b625a80070a0212d429684370ede021c0b682010b8a1bf23b7c5010a5a1b240b6802f096a23dc14782770b020a0c31f876f0f1e18ac7df86ad1f451e3e7e386ad1f491dbe099870d9efa18ac7bc46fd93fe3e8a343c81310362de2333ca351f89140633381cf0a0119c60fe8b1903fd199e51d8501896a14b42808437800e10da280c4b5000e05b425a88f70a5a1b2413b836b016a140231fc659050a1c345cd867105f213ca280c581061e1b2447b802b0c7e1404099902f0c56409a280c2770a32149404287b30d4621743f28501205a053c771463f810a0d1433381330ede129c15691990a9a203c4088171111e17f452186fd0d0e18fc438476fa05618ac8114667868a021401585f511ea204c4c18789044e2e6c757823121b5140626a85b30b16120446e8666816b00e422c84a910ee004427a80b514f902be10b80af04da0dec0fd830d0422279a1b0c50106c11c9659f896d11b112d616c84b50aae127c60784378aae18dc32286c9086e14945ac84c30e620fe439246f38d9216743c744b5896a19a63348f8b051e283a334c62d0c5e0a3c7e045ff805e17fa25ac28f096915461a285508bff04cc3564551826623d225ac4b505db0bb43168668896b05b42a8852d0bfe12d4315907b209a116c84045ff8c5a18bc4ad914108b644e22a8c2010b89149e32c8268896b420c845845b20a110c60408eee80c70a340314381941e22ea176d0890c5641fa16fc39b021a0c8c439416d82da0b7c17684310529) (ReplayFast.packedGroup 6 0x211c43443138062153c49e42ef98721dcc12442d1806e1caa165c45110a50ae6041807f1ddd070e01684ab104d05e632b83f2809b050483b404b809a012c147863e80ab140c61c404d809641cc827840520d2015404380f11f1a12942a48855210e16dc19d804d207e0a843f0404d81e204dc7c68037079a013202ac04b1d22413c2029069010e04dc2a48179207e070c00a80131fb23c7c11290870b6e21ec19d858b00aa22ca112c549026e163449441c38a9204dc01385bf1286015443a833b0e5216dc84341798a92021c0bc801500263f6478f81bf104a022c7c684a510aa421c0bdc5b710f60bbc1e741798a92009c04385bf01df457c37c907a809b00b4252808720f62a044cd892f0c95012e026804b01dd02a6147815e8097012c202804d209203c47c1802d015240d4349854920aa22b4561404b809a012c077ca8d2095012e0268e87004e101482484a3015240d434981370a922ca482a8843108e1fac8e485b7072e0cec10488f302f605e47e781c900960b2c542850e8153128c34981370a922ca482a88430fd616dc1cb89eb0676414c0bd8a95030e072403d8bea809b0134077840501e21e2c04380a9150e089429481c305c6238a0e1c087150e0894297828f0a7e27bc24081c30aaa19320e1c74f13560dec42640a9806200dc4f9808709460a3c16c80f1044a14bc294836b015214fc12488e30b1611745c6807310ae04448e189ab05520392054c087094645448ba89ef1082483c8ae89ab05522134072871f11e202a439d8f24809b03bc16880870d92013441b8225057214bc216858b049214fc0e183130122022c1bd8796885b20dc04384a3171a21742168e851f9a28044a6442d89462e3442b915308a610b434141c3810e20dc11286c9084614fc257831306f62b4c45b83d1035a070c19c4313810e20dc112851922a221048ae831305463a144288fcc835312bc2b185f30351140e1418bb8809b03bc16c82d1010e00c415c852f009a2fdc58b863906a20ce41b9867c809b03bc16880870062089428c852f0946013474a8fdd002a04cc42886f51325013616880ef010e00c411285250a3214bc16c84a30846153c8ba858b049231f42b1804d0a06178c42888dd08b63a5a281cf7108b63f7a026c03b079a0132168c423054a03bc20282d90d920b443428bf7162e18e41a8828f007619f43b08f8706e60dec19c890b10990b4620280ef05b241bc74580270d92108c83684550ee220947c382cf09560aa439f893d17760dec29f82d115a622dc3a68c0f067103be0778405137224ec0788f890a0640ec3d790770d86284254bc84710ba120a281c0f11f1200b42814a7f886a3e4a4dcc0ef152e26e23d7c54f068a1eba4dcce8d004e021c2518a9d15363f52281c423104a0b3c7c485030d860d44186837b14fd140e15480870946108c83b85610a9e2ec44f789b9127a213424086a720f20dec92f86c724c6140a54ec02710ff021c099801510fd2a6e4978a99a0ea18ac8384995932a3a522e5c08b0b952a5e49d80ee952b151c49646db822605f2077c40520ca03bc36d807b010645a47c346dba0ca108c1529067018a00dc2a4803100ce3f4c53c83cd1e3103be2028e8b084603bc041807f1f0e3c648b3803b054903be0138a9720720a8c54c906b15263f4c52682bf00262a548ae8f191f0e467412c916704da0dec36d80ef05952a6601386bd11d2019c7e94a97804e29340098f19152a24ac7c34a95804e12ac1548047165248640724a9392122d1a548c4ab055224f2474c01511d12a361478500950f00b40198f80914b128c540452f8a5e229421047f780261fda542c0811e292a0e2a4892c9503021c43fc2db10fe298a53fc5e5103616d2537c07f1e3124ee04380d98946152406c4935802a3f7a2bdc02d004e15ea47fc49b164923e600984969187009c00988458a8e23e241fc54714851aae04c86aa8d771aec18b481581321cf62b8881515d51b8e2c58aea8d070a8c8a6459b88460a92286c03309560ab449e44058846118c20282a488e718e449a4405950211ca1b1c099091a06fc1b184050a1915ee7488a751f1915168ae82be88e713bc04c89b7124211cc2a286831fbe41e474b8135004e0692239c9b701321b0c31c872b06a231b401d867d0af6166c371837306722a6421091af08e60812341c099124213bc3419071209a3f5c74780270e7a3c743b2c801235e04f6225813c8e7b151c03f8a788d07026449084ef15d615c42c5849b0eca009c226842b1082223c46186831fb229fc83946838ee21a0c39e86a70eb60c623b2cb151d191aae57583c105eb1d9417a84030b8e13aa2a2c09920ee414c7ee85450d5616a479146ab826a01fc00c87a50d46457c8d2897a8a8b007c18d43838132169453986ab187209241e8832508720e0c0e384790bde1512411d1b707a515ce00c883e854b21141529057206e208c82c865d20b618ac82f848b10d61af403387d501ea3f447c28f17131204d45a2881310361f547c286790ae6105c4d04823a0b618ac147905e854b2114152878b20ca40e401990670c561fa4835906d00ce151c7e9834511fe204c4578823041123fe8d391d9026a23fa152ca6f0cba0a9481e893b12aa1af424583c900ce410c3ea80f51f9a151c7c08f130fdf00b454142a594de00cc3f78955150a))) (q (ReplayFast.packedGroup 6 0xe463241518bb6054412e817505663f3c82a8f83206a04d42c68085094e00ac2ae899320a6111c37a42b384ba0ae42c682b3078a3dc4253855d060e1b0c7ee43c584ba0ae4159858d010e0f1400c8469094e157418387cb0d861af4844446991ba278477743c5826a097415c82b30b1a0f14253802b0ef90f1612e82b90566021c1e28f910d8617fa1e2c25d057223bc159c58d1f9a3e0409a82a90566410c223847309a90ae67ef9045026a0ae400c857b13c23c9215ccf930056129c1e28a3905b505d60ba8429209105d60a885db04ba0ae40ba802f04f210a47e98f8720da020c36185ff11d2006474589e11e3110a60c2825c870f0e1c4c3417584ba40e47e68f8101322b1c09a80831d0a11cc010889d0d460dec3f5817f08521b0c5d1830d061e0cec37b817503622fca214c6a30fd6410c214854b0b162f9c0bb42b99fbe41bc7c99045026a0264563802b01060ae474b88e918ca123431384688bb703ac12e4429a086249474242798a961bfa0a8c25d085209e401f872b02a241547c19053096f0214253854b10a9054609b803f0e5618ec04381511f22423425380290b1a215448b853f05c21dba0a8c137007e1cac31d854b096e05445b1837b06760c143848c6b14d912de09b83cd0256144c1e243fd85520ff2214c27904ba00fc395813707e241bc7e9906d0ee23e1c0149049010641b401f863b079a3c6409584b700323134745849b114e044c0a343f1849a097213cc25d007e0d5a12ec25d09c610b413c903707e2097482c904720ae021c15186c71fa204d42db8397067610a47c284a711ea0c1c2a689890b16176a214d057010e1b1c7e883bd81e21b4c2ff427984ba27ac32a86c70b6e0e5c442834714160ef413c43f1936e0976216905920c6097421483f082e7129c36685e109a6215c8a981732331168635e8526885310b47e890370852411c326842d206e23bc83044298b1a021c2148e8901e23e14253855d060e1b0c8304429804a23a451086bd10ea232482f43f184ba0a92174c2e905a61eb4635870e84bb10b482c90631fa204d412e90570b1a20947c28085094e134c3e5905f0d7a0a7482386bd05760d444d6429d8bc2215c40180e102820dec14e906084bb10b412e84df085a1ee47c290591fa204d474489f107e216842168e890f72026c82c8fd1026a10a212ed063208e209412e85df806e0c6a12ecf85055241647e881351d121b4c4f8889d04ba0dec04c85df20c21b0c14e45df912e1666616884889a3122c0554233810e134400a88dd08e608cc25382a9008e1e8a268c387010e472c3d988131036225442e84d1094e1c7c2d989af04da1204353925e89a33e044178f8a85f3489c21041e7807e18ec3bd82f90fb502b611888d880d3198401f863b03ce122c066873700d21ff405644b79f0e3a2c8248f1900420aa422943ed97be057a08ac097014604521c3c021004a3e02102c6370e81077e4448916839b0084229414989361fec2ef81c9029217a42d54149812e0e1c0d741478f4a200c310844b20ce0fb451b4103807e18ec0698c65028e052425b8103040a16640e680e303be1d22102c097040a2b22243c03f0c763e4c8378e97004231940a381491e4a0a6424d84528853121c2148f16890f1a6457684d0885310b47c289f107e2162c3e691a50a0e146424384d10ae10fc6564883d0902123424d8f1700fa0fc421487f68deb3f3c00a8e868c1f163445543c5810e3e4c74b8021094e0aa430787a50fee0b6c40d91c31e4a120438f83c501c9030622c85bb139e034c06046d39fa20054744418581a602640c280cd03361aaa15cd0551f263a5c79282b90552008461687f68183188c0604683a0d21994134457b926a3a5a290c09707262bbc45b88b8885b0344364842c88e720ac7e644519052224c4c94431810a10c21bcc8430fd623ca08ac6650b4a1fcc08a891f09a207861bc81e087e71994143848f0236148436f40ef92024542068c3f320e6012c0689069026e15240778f8d094a0214269845081df152409b804b1106024c8b490871d221ca4077886c88a3138c84340d187e641cc2118463026e0a9402586650af61144068908488a3012c04d81a487e70fcc271804a87e7012c1f9845120ca1a0c7c4847320761b4c83b86c305760cec511919888e7012c04b84230d060b3c025892108e641942519079084641dc2b0854f0ee231e41c984ac8d07419483c84a300962f8481d839d20ee19363618526873b153c1a28901073911461f9842308c61144472804b0cca03447c484ab0096199483c90770c272ffc18944518096118c1f984230f7223921f9c3f30d8610b6293804a87e70fcc32681370062012c216845109461a4c0c390450b16184c0e481d888a304dc2a4906f20720d145218965115d0fce02583f30d860d4415d43f38c9a012c5f084230ac210b409b854900961a0c167845107e641bc2c5877103b20fa463c46e38d7a09a2341c0310d262a0c0428f928c9b012c281c09b0a06026c6164563a07615564db81bd20c9140e3718b1489bf025c49041b9893214ac143811b09be06e222ec0810026264a201c66501360fdc20182d30df5114e03e87f688a3128c2558f86885b4234349906c88530a641368c3687e710a41f944058f3602ee28c80ba87e729fc7c343cf894624621b5c8a3060e) (q (ReplayFast.packedGroup 6 0x148a1d6c03f0e5501a603489a50de901a6034854d075a134431690ed053643fa268c54d12950eb627189ba80d32314268806912950c6618c84f707591ed601687b4905f419c8389081103f129440f44b18962117a415cf1900323f4a05dc4a5005a02ea40fc54909a5203604182428177151c05d8b388fff007400d862d0ffa22d478447fd8c5a1f723fdc2730e3d1fde041808500fa27cc79c47f381060214863411f80f6020c03e811e88ef00b43d98875108e248c32b848b0896108428c85070b16270423b47f1802e006c00280030002121c72a8a951cb11f867648e5506c639f23edc135104d1e1e42388750f0d1f367e28fb5086a3efa228c4a5010a00b422847cb889a446a08fcf39023e3d4a3e0c92f20411ee603e8f3889071e943d4915f2366120a3dac085094a24623d7c4ab094a44823d6c02d09560aa43f8871e8f47164c45d47978c6a1974314478b8a92125a3c3cb3513660f4a07ac62301e91dee42291248ee712ac0e6460fa10e3e343078e908edf007400b8e7486b301b41ac474f8f6621d442e89ff04251d2600d8f448e83469c464473f8b0e1182397c09b08e11c260438b968df718b47e245238c76148a089c02100fa044a37bc1b90975148e0f380cd8cae122c06683190a461a3214dc655094e0aa4041829b04da1c7c50f88170902200c5298bc28deb235c4a546cda01218ac80246a78e8e3e12089c113146d05b601f863b02da1c2234cc04d103e1a560268fd88ce70a3c4a546619d7e18ac75d40f7803603da320c0871509188687190e908a63ffa2edc62f0c5a45022bdc4a310911556026905c8aa318d4406454d8c7610a2282c04d0c7d12ee00d80171c9d12364a589a8890f006c00b8e5088d3434c31590d688b7180c75c4453803a2472222c01d002e39e221dc58b00f110a6363924485130a2482343f181a2411a1e2c6550d72041c3b383e503350ef60188a94875b13ac397831887070134839433f809a421a09ec4990a5604f421042e980fe090a15cc08704490ace00d801d1e050a7600d801d1e010976860862b2179090e0188a4c81ef01fc8e680f6846730f442a41df83a216aa0c2c133004605fc1d641478c5e40c20a1c9bb208d04fe435849e822f067486941158876043a07ec07f13c903de03f890480ab05ac339404d809a0b6402680a30cf210b407e8f85022a40dc15680550d9203dc15d90570676021425391990a9a204c0e4917b1466076208ac055009a028c33c842d01fa3e148318fd10d9204541c980970576415c16788b7069a0d442538c6f0f0e41843b88921146205fc7444055809a028c33c842d01fa3e143649047027e40dc12188a30c8224e444b8143014619e42168f850552418c82b82cf094e1784344858b022e01520a1c383009904fe09f804d014619e421680fd1f0a411c83182d120c2116c1c19056827f01340518679085a03f47c290470106418c7e886c90da604fc2ff9036827f028c33c842d1f0a3a248238143027e415a0a1c0830d92028c33c842d08b60a74830858b17ee293c61c413f81463a247c2904701061694124890d187103f607e804d02071b2429340fd8cf210b402680a3208e209481b80fd010e19e4216804d01463f4436483bc81fb0134074c0a30549013607481032076155407480fd20ca41e4081903b1faa013433c825d0572077c7c48133094e0214156844911ea225419d8849097641da07ec1030cf2097402680fd01ed040e026867904ba18ec5b880e90cf209740268fd520f2040c8328be11f12129c01f82b9012e1cac099907710be225442482990cb204fa081c67907e103a602684e30cf2040a026c67904ba051c0ef8143030a116402686c70caa107c20e80e9016a160c1eb40e988b200e4074418588b200e431b82e10f6a2c3422241438cf209740a186bf0099050e0ef8185028e08cc0a18fd520763e2483b8e8d010600542a842339f9e40d47c190530dea41240428550828704dc0c281df0fb2051c33c804d05d20acc151833f0ede152c04f83450f8208cc0a18e6e867f021c36386ac85670acc174d0391f0e3f4c8368e8b01062862159cfcd1d0a04d411941df8cf2176a0c2c679009a1b1c5ee825c82e7021c53741518a962e0c34a8742828f19e44db804c81ef0e4c46d82e901ed040e02681490206097407585bb030a05440a3858d026e077c001817311b9077e0a485bb04020e1c0a8858d026e0e4c209843113261ecc25388751ee223240588f8e828f0974081804d01d605242dd818502a23a2c7e981470ffe41b20a8cfdf1f2615ec74b906f026a112415688130d1642020a4c6230c4a09a20a3c34511d903f61c980fd0c4a2d72081c04d020640f431586590dc64102081c04d012e0e4c12e803f12422f841e6851302a2040c2c68431026e077a081c04d04ba00fc395839317c20544081809712420f342898fd31f0e3a2c8368f19026a00843b8807d02261f340a485fd028d040e5f0810304b9054604b8921007e0f342898fdf1f263a5c7928135090e129c282404d82a2412c83c8fd504ba176c7c482b3207610a483282b90266013215cc019002a0cfa026c02b01061ab43d986c3112e0132159c1512096176c7c48083055241e47ea825d0c7600fc39583cd20ee04ac78d8771026600a474685130f9a114c08985fd0936129c0c2814682eb) (ReplayFast.packedGroup 6 0x25c45b834d064a03fc29f86450492167437988c1034e0eec628827d01a903fe07f86c905760cec01691230956137c3a6842f1d9a0de480a40ef89de003a06bc171001e028c2a780d708c60b3c16c80ff0146153c3ef858b05de0b5461c896b0902115404286c902ee05bc00e81f112ae12942a7802d0ee203bc0f78be302d20dc4518416f894a021422885e312ae153c01680ef02de07ba0bbc25b0c4103fe36482bb033a1f7a06bc0ff00d205c42a7802d001e1b243a68527219643447f984ab1072007409983131086178c3f580d70fee05dc0bf8ea883df12ac3b88ae280d301a400741e193f6076632b848b08421a3427b8516833b162c12486d103b105c600780a30ce504fe883862b21fd03fe16c800e819b19f4147837301630c5c19c4077814626fa034c0a30b4a02641778c7d03c211e202bc6bd065a2bba007c06900ee015c058800f006e00744b983cd003625e2058c00f003a0014001800101620b441c480cd01fe22d44a740ff9eea3dec54a8f7e8163006c058863510d61fa43fe852b0932112c210851905da00140008823166902c6058813d00360014001800113ca12942a4892d09a63db2058c13d0ffd015e03480770bbe003e00b80030002003c2228e6700ae3b14252892f1721015e0078593090d003e00b80030002003c46e87a31cca015c735863510d613ea02bc4a3125e13ea007c01700ae18e42fa80570d8618e400b80050006003c4f5875f016207bc54b881f103a3b9438f8eb48163005c25d8ec9073e146434b400f80ae18e421187d70376003a02bc01700ae18d42fa4057802e0014001800101fe015c09f80b102e23b3440f8eea82e3151c05d8ec90e563b3a09fc1b90fe21bda02bc01700361cbc09f859308e2015c72a413f802e006c2c98e4a81ff26dc00b80050006000407f8ecd15063b8a07fc0bb13d102c67578eb3152a3aa203bc07701621624168813f09be00dc2ef80ff12a20f343169111225e44a489686c51eb5045e35e838481ff0b8c1cb83c5070902c603b813f00ee01a405881710b120f2c08b80ff22263b4c252856907ce406c0ce912881ff0d4436182a9095600b4186837b01fd045e75590d5095618bc08b90d687971fcc1fe8951126e0aa4255802d0796445c317913500ce407c0998a80879712ac01683130bc644643e083ca87fb1b1c4f585b7072e0ff4639417180ee162403b80b100d224dc4ac895081ff2274426817101fd045e1f381171fe90ff63b38384816301dc03484230cb206ec39780b11f6e3eac7dd84a309c6184c7de40b188461cbc32c81bb09c605244b480b105320f2e3179137226244d43d7831280ef01dc034892100f6090a066c62d09a23f0a03bc07706ca01dc1c4806900ee033431a886b05da1ec4363863510d6127c41d83fc871318d417040cd819a108c462829b8916108420e87450cfe2162066c6bd0f2d01de03480770c720d4421189eb09e231b203bc0cd00d21bd403b8389079618b4176913b223e019c14d9027228604d43da407780ee25842a384230c5a253c4758e691f5a019c01380870fb63de203bc0770e391cae0168a9080ef020c2a3813700ed1c762a3862d219204dc41446f5819a01a437a83890e3a04d431682ed00ce409a38ec59308ee020c03e8f3e8deb04dc034803103850d2e041889e801f003c32b848b063218a416486bd0695070e0d2807b108903360348423037612dc034872f09c6070c1c481b9026e152406641c380d2070c31684d18f9a3eb20e1c547026e06e4066c8290ef201de01681c310521f4c3e58ec880d301a40668077002e0b441ea41bb8c72307c5b881ba80ef005c00d80771d7227cc7a1407789a21bd44f9872b0dea0b3c00d82b31de63d1c7a587491e82019c03b8949094e1cb42b0871d0a9631d2395c59312891bd600b83d4819b1edc034863b002e03342fac62f0c5a172e4358edc82570eb44628246819b01a41d68017003a04ac317862d1dba019c73d406980d203343a34523826e249a066c069019a18ec170c86b129d047e7e28b610afa3eb2066c3ad00d2153401f82e1023e04ac0668fa116d201fc7d58c651ded03360b6863b06760eb40f3862d129e3f147df8fc31f4639a403380cd0a96021c3f68f7485c30eb408f812b0b1205b419d81e7075a18ec09b862d129e3f147e18e6916c2019c0668a5b0afa3dd2095c03f0c7604ac22c82e118ca24c208fc63b0162253a034c069023e134631a886b129512de15e865f12d101a608f8069027f18d4435838480d301a409f8427810a00a409b857c827f047c31a84b9027d01a608f863500d20ff643585da823f047c03483fd0c7229c40dd8703084e18b487688eb217a163401481370ef9109e862910921ea020c1548029026e24542df85f506a621748e1881b0b963d321feca71023e01a4213862d220a43dc88190ff21da0ff485e4427823e05062d0894a823f00fc39584d100d212dc08f89d7023e1fcc31683850f6e444489791291da2434c0338141084e406208fc11f0f6e18b488f913b22863b7c09b8b8a823f00fc3168523023e446c89e858d1221148e01f8029026e0f34291808510be15f440d8f690ff64382291d0c914763d4225bc4b70c7602c41c244b78c7612dc05882ec896f134431d8069016218bc316849f0bb612dc89c411f810a0f3408f44d180d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc34c8175133505be041802b2396260a072c0c701420394033804d02ab1a644f0899a81cb039435e844900ce01344c1904e81cb04d4033869481af1ecc42e88751469034635e890e818f18cc43580a0815b019c0504063879a14ac24c81bf0116031c031819e814301e44d480a1015a26dc22040ad815a035c28240ad8142138c05080d701a202b206bc9a501410346050808b037e05ea056c02b008e1b1c1cb8885116e055428082a113061284056864b0c56129c79086db1d2502b683d8f1d1d1e129c36d40a1896a034406b816f015a028409b8085073e14643cd84a70c7d028603c81370b1a021401581710c9618ac4ef82ad094e3c84059891901420392056c0d102de035c056813702be0e7c28c821310da454c5e687e905d902b60ce90511e4218cc2dd8e93002604dc0568176833b18ac0bb417d892a14e421040e581ca2e320bbc6330b76163404281691d1e194c44c892505d905be25a80d701a216340b7817721060ab42ae85e12112215c22391531d261a2c83e417780f2034406b816f02ee023632c808c82ef18ac09b81718b1a00ac0b8907b0b7615744cf4171a0f61f7474784a708b905be06880d70cbe05bc0468f210c66163404285bb183e3a4c8448013122105be32f808d01a2035c04286330b7616343158c1f05da3a3c0b4892481af01e44d440d188820344065c4b90d55031621983c080f302c40238079018a40ec21182a50d7a10b42f28983082e412a062c079008e031406580d7085a196c54788b520863f3409a80ba8197031403c804701ae10b4822883b208618c43658b7b0791031603c80d7018a032c0b7813502e2151c15888430bfa10b432d843b0fbd05c645a8fdc82df138c35c80bb1422414a095c58b07321a3c10740cb80f2035c062842d0cb62a3c03c40c581961af4062812b026a05c40b7905482e3129441d858d060e414a095c0bb0255031635e80c482df191c7ef416d8b1a0c1a095c085094a101484640ff810a207a06bc42301a1032e270842c80f3035c05880470ac6011c06b859b085a196c2ad82ed0a8e0ac43ef88430b1617f403c408d811a126420982870842032c33a85cf076a1db2077c0b11531035e06b87e90859039e361826881af011c21180b1054a0bb406b862b20e220ec84040d7a0ea20ec84540b1851e02c405189a8816310b4058865d04a1034602382a4816302c436480c5882e10b2058c047016203a4034833302bd02c681c83330b8901a625286c906d5011e023800f018a01a436183ad1f0a1ec42164047801e031403483ad01ae011c0dd83f0808f031403486c306a20eb400780d701a21554186837b0ba63a2401480b1026e417415485b5113a205c0238013238605f478b84a706c6415a06bc0c506ca01a2062c00f01461b2406b842d062e1552058c6c30f924162034c069001e02c47c48a711f0e23147c980c51f0a12dc15c8f82818b003c0588a711f0e01a47c488c51f2616343db82471f06021c0078e5f007e3e4449283cd117502c603480b1001e18d407740b181ce01a400780b120c212dc829808314e241b425288c504664232058c0e700d2003c53888c5096e03fc01b83cd016230f409b812b0176090c417882b00ce0312095c13720b6418c82b858d099a2444240812b131103fe46284b70c6a30f409b816d017603fa0b6c13720b6411c831905701061634052891109021b4c095c8bf131d039e0348635001e039c077d0710c5621ac83a40e7801e01a431a84b90f6e00fc073906d079a265421384292119039e007806902561edc01f83cd01de019c05884b90882269407381690c563a4c0098f2082d33a3c0098f1c81cf244421389db01cd03be01f83cd0162144c07740ff90d61102077c4b90c6a244446280e70c5603bc213886b211503be435906a81cf42042c6906680d3003c0348f8d009a26347c540e590ae470c0be40b181062fe2034c00f085a01a401b87b7063602c482e4069801e10b4034905d14e202c682b82cf094e021483090590ac2152c09b84d320c61b1c2db84e3208e0aa45d8821b248901a6007803f079a093403480b102da020c19d80e501ce3a44842907320f6296c34a80670c95039e026806715320aa431d924505da04dc2a58441094e2d8c79281cd1d2d0396126806902da0d1c01f83cd0c760b2400786270d8e1af417f80e51d2241cc8348f1f026e004c30740e583ce013423e9231244a07040ae876d0f7902c600789972096413c824891307da4152034c03f0e09003e0078069016218e417040b18162003e00780d701ca01a400786c901de0c5c0b889c9010e18bc1478fc91f8e114c7be40e580d2003c072828f14a10396081800e80d3003c03480d78d921ec2066c4a50bc501a600786c900d22fdc58b863906a20b64066406982e2003c034854f01fd01a606b8069001e05c407280e701ff0a3c17640e781fe006c00e80170d920a3c0b480e70fbd05a67a989f30fc103fe36489c5010612943ef83330bc6039e2c591f50ea10396041802d09560aa407f8b3d109a2104907915d111e039c072871f0d12072c138816906fe1cac39d91750c5e0a3c892416989ce0b9c41686dd0c5a077206bc0d70163003c5fb863906a20b6433e83730d922c5c14780b081ff00b464e40d782e2003c06b80ef01fe433c19983aa81ff1b241c982bb15de) (q (ReplayFast.packedGroup 6 0x4400f862f011a07340efc69312950736317862d227102368a2910d011a04dc54180811edd072e0598233009218bc0e5894f0b1a18bc31691390bc221748e4831103da244a0e5d1451f963ba404682ad094e04dc0e68f6e834310547aa4199870a08ca059c0670166065624f82328167019c1198385016600cc02482330c5a18bc0468f670036020452640b380ce08cc1c280b3046629244a540b38466012460f80b302b318b41fa40b3846601240128017011a176c17681cb0b1a02043a140498166066453080488167019c0af8a6100ce086c0318159070a019c0ca862d0c5e127c2ed81cb2272163413982a30166128c075894a832b019c316862f093e176c0e5894f2272129c2c68273054202ca0acc06704360e14031821b02b2019c24f85db010e03ac112894a82b305d43f48067093e176c4a782ed13f21634015874280c7018c1cf8535093214ac044815909f230220acd18322d61182098c5d703bd012603c860d065207f411381a103ce04c486990d700924362098c0790c1a0ca40fe82270342079c321820105a20a6409880f1098608f4112825a82630ca40fe81ff0ce204c41b48375060a05640ae819506861464164804085a300cc10382c38bf6204a0f3d0c1217a42ec5e090c2834301e419481ff03fa089c136860d0c8606840f380f105850b3e894862b22610b0e16187071f6a3eec0248fb885871c1c33381750a9208947d68fb315ea3ec20f3c1a100660ca40fe822703fe183432182010ce204c41b48375060a05640ae837b032a0d0c28c853500820b0c1af82990546042c24d81e7130244ca161c2010ce20fe40ff81fd0c8604c4019828b05860b34164c8ff02150b0e0f3810b05320d7a0f3d297098e157a0d0c32900f2190c0f380f1065207fc13681fd040219c4098835706d20dd400f830502b205741bd81950a6a0d7c14c82a30216126c94b841d0abe120426381a121dd0ace04382b180661a1c25191d922f60c02157ca0d22210a767dc862b1f690a1e878862b21d909c63158fa683cf079c0c7ca411f4d01e629d91e315d22ff445f8337031e19b403c41998332122c45f80ca84133be40098e68833309c4321820100ce0ca40fe86150c4a16ec338836906ea0564182819922f2185431285bb041211a411e82010b761f6414384c30b7604dc06b862b1d62004c79e42878b76432479d8ead026e09f600980d6841308043ec832903fa19c41b4830506f607fc136860d02ea095c40b915303fa089c0f3820904fa18ac1a28fc884fb0d147e1427181d60ca4033825b8cce079c123423d847a1ee47cf42518b1a4622123d0e10c56439a119c21b0466019c32c8246849b08041524247935210b402b8245858625a2119c0570db2086e033821b041e2a640af8201054a021c11289a88437420403389da83e3004c174406f80de07c202fc3a300bd083e075805683e3478c5fe80ef05e215ba0f7c2a100562a5c8e4881d040e25b44d141e783fe07f413682270e0d077611c83b6839707a43fe41138026044a0e2c6110389070605182ee83772344454419f813e279a0cec29d132105ee159898882ef028c63e417581061c220b8c42d0aa905be35b8348825700d419e40ef866e0e9a030c061008d02c604f903a815b14a4244400f83d2003a04fc825008d002e005846480f316141bb405780f2015c04f828f1f11027e03c8057008e02c47c28a87085a027c35c89b7048a02b4331841b151e22d4157812b1f223dc477784310a8e2572058c057013e01e405686b9121e3e3445a804c813f011c0778423054a011c0778a8700f202b402b809f009a3e3432f8f71026a3e4c5478f910a8e1ca4436887522be2cd4225852b016103be02b809f009a3e347c2807901a202b2058ceef08620aaa056c04700ae02c47c28a87085a3e0c7c080ad136e091432d808700f22a3c7c88547116a041c7b88519026a26f44ee844b003214ac77740ad808e02c41528057015a3dc409a80791f063e4c02380b11f0a2a1c2168f81010e16342708f910a8e10f400c812f1ddd02b603c8057117e02b403c8ae9089622fc24080571f26011c0588f85150e10b47c1858d2312215c8af8b3509c23e42058c0b100ae01e445a804d07223e32058c0571f063e4c21180471f02027c0268f711f1a269c09a86331f0e021c2dd838711ba035a056c48b1f0d027e03380799356015e02b80b1013e01e4056904b20b20e0c0688a98815b02c402b8079013e011c81d80ad0706416425c86330d7a41940428fd50b763a343018982815b015c077409f8162015c0338a9880af01e40238057013e02b481b804d207e196c319841b0b8902b6023805700f240dc04f9045009a40fc25c9039010a18cc7e681350b763a1423980a18042035a04fc067008e171402bc079008e028402b80ad013d039608387670cb61ae429b85330d620e5c1f2409f81ca027a0aac58d026a1d3a072ca7b0aa9027e152904705423f442aa80e5131212643f4842120c2146404f40e58d7a411c09a84491305031e04d873480af0284063805701ca01340aa84e3209d05564db804d20d23f6409a86b91306055422440e580ae22d40504057818e028407286bd02de015c026868282df00ac042805702de1acc34c416f809a3f6409a80d7067d039606380a101ca019c0268fd920d2413c09a804d0d7a) (ReplayFast.packedGroup 6 0x2f40df81cb1e7906fe01980bd035e04d40df8081003215cc19686a3234a0c9487487e921c5072e0408130835f02f40c1c04108d102f605e80f1030601240d3804103060abc09a81af1eaa13d47d841af826a278c00c862b0e4a3eb20c1c0bd030607bc02480f10e1a07bc043813106e23bea0c1c0f1008207bc14e40bd817a01240c181a7835e404a0c1c183017a00cc09a81a703522ddc03f8f591c9e09e44ad87bf061e07b40d8c51f0be22d1a0d4c01906c5069e0c18135017a00cc0d381ed1eaa448400c87e90ef5069e0d3807f1c9e3d4c3f4854912b60d1445e41a78092069c3618a890b2a090a0d3c033034e15cc11941a79c9e212c7ab4183817a010415740c7867e407205ec087030602f40988049010e031a098c019048502f61598041009202f473c901b0fd2407c6259018817b0acc0438041017a3b5489887e9142e44d205ec133008207bc3158fb5030600640198c4d0f8a024404380330d461f94020825b02fe16c405e826d0362295c1bd81ad0262069a0c1c2b3010e01040248183039606a415c8f1083970ae47b741a9810e0ae45498e5a83073d743f48182832b006428f813507d5060e7288f07142e3d820a9cfbb1cce285c7bb414d8bae16aa09fc6c3061a06b40d5834f01220752063c22503e23a0a020c0490d9201041ba810b018e0e4c04b8183116e0f6c13180d482171b241cb8a670b4e27dc1e8878106fd03ee03f8f40818f160418e86c906ea010402482770f0214a40d480c70146001c12e80a30d920dd4020804904ee1e042c0802f060205342948007040204fc3b181fb092211ac1138a1b05d60bdc471815305aa042c1c380fb06f6479c7d4413f81461b241ba8041009209dc3c08581063a001c136816b071a1e443b080910676065207dc0a3000e14fc315813f220a1bfc88140c78d9209dc29480c70b4a026421c8249083a03ec23c40c78b020c7436483750082012413b87810a52031c0d4c2e311c606a41c340c7800e031c18086c90082012413b8581061e14640e583770c563cf47fd8eb101021ba2063c581063a1b241ba8041009209dc3c085290602031c07882e311c6142c32781a9871a052a063c6c906ea010402482770f0205342c0831d061e14a428c8007018e07b41c483790352238c248876304da05ac1c687910ec2024419d821710f23f1a0d4c041000e07b43648375009209dc3c085250066028c1c381a906f6024415083330266327a063c6c906ea010402482770f0205342c0831d0a520ac447184910ec609b40b5838d0f221d84048833b042e0dc443c80c685631b241ba8041009209dc3c0814d0b020c74292800701460e1c0d4837b071a01ec048816b03f6089c53b83610562031a0a6c6c904ee1604141831d0a4a14a4003837501460dcc1e480d507b60e340d5859d01c60b8c248814c8603160418e80070d9209dc1ba812301aa05ac02d87630d5e1244311830108d50e2678686e91cad0e1e36480a3095e0f441bfc0910c9d0de600c80131cfd0dde79d80811fee437c50b8eac86eb0c8c4da437385162c3a180c30108f50dc63158ef886c7005472741bf8c563cea0d7c62b2021053620e867f18c1052e06a816b18b502f60a686d7029501063648201011609dc46585810a4a0c8c18e804106e20f6c1c681af0b3a117c3984041817a01020c0c1bf0c85048e36480c3869e0d8a020c0a300820f3205ec581063a0c8c36482770a4a232c05e80d50302048c0fd82e505d6235447182d50bde042a05ec58107f6286c0fd83db01121b2413b85250f220e341b980bd018612f446a8ac502150dce1ed838d0b3a15aa1b8c0d50302316a1b1c38d061909461f5885d0a32281c128435f80920dc41b180191e9e3d8c159835e86c70124807902105660d8a1b8cf430032400a1b5cff100323cda0b4c003000205a21b2d00100323d021b1c35f0032407c2ad901a86bf3d842ad8f5c869300540098f0686872d5c894433f8c564062196c4a3065a240a19ed1cb0d0e18ac3928a4a866f021c03f8f04866701248098f7d03de4022196c48112f90c962c688c8863f0a644ec43138eb20fa40d54311802a004c78041398cae122c09c41ed810e07b213dc38b10c5098e13d81fb05d6098a183c6b509e61844634879c8603181c2f385ea85ff289c29142a185422fa2178c02b0e250bbe04280811df10ba603d917905910b9e0b581fa859305d411e4169a39220745bc404980920c0c024806b0592015c07582c902d2012403588b513510b462258112849714d453441e78c563b520dfc49905260e6c3ba925f00b6092a0dec2a3175505a60f381bf05920124035842d03ce1504024806b059208042cd81e7037a012445a806b085a1fa432d86410cf2033c399820105da16dc44280f1063e0d541ff824309ba05a42c586490f290b260e68048837f012421180f1037e1d5c1648253133a1cfc20f42c98112124c29842ad9ebe18ac7ad425b9daa18ac76842339d9a07c47ab421b810e01fc7a741ed80fe3d520f3c04900d6073402b41df8c563ac20e6c6c70c29072e75490c91896433a0ccc0251d85065610b818e818f18ac7df40498e9a0122046c0810449012604685750091023602480c700ce0232059c22907a902360ca8199016608cc024808d0c5a18bc2ed91390d66077a046c0b3046601240e5809322f2))) (q (ReplayFast.packedGroup 6 0x491402080490402016c00282e300720024002405586220a7c7394005800a080402d80590caa010402485b7110a09d43b481c90cda07ec2db8211119d00161008181000a016c02c86c7008201245da822f08d221c409a829f00b21b1c32a8049040216dc1cb811902a60cec11e87b30bba21d411381fb051605ac2e4877f0b161d4c283866d1315001602d80590d8e491402080490402001417180090073127401c400982d20162002c05b000a0124100818100b204643ec4005801204dc1008181000a002402d8055009201644a08c5f0d8e195410085b7072e0c4c03981190676162c8e587b316ee204c43a89c71ef623247e3405580b208040c08941000a002402d81cb10ea0124100818118be016436392450caa0e5c18985a30b16141c28c841f084218f422b8100800b0804024805900b6060408c86c700122ed401785b70676001402a8129026a1b32094c725031d0466048827880ab0804024805900b606044a08c5f00e61b1c0048bb5005e16dc19d800502a604dc392805480e701ec13c405580b216dc19d800900b61b1c2ee8845044e07ec0b5879101220cf47e440058ff206d40f780050f0e47243dd884f00263c22004c05b00b21b1c92280410092080409f849d00120b8c01cc63d0952273c22c80390a7a321c2c18073023204a2004c13f093a01644a086c702a6010410d805b030a002402c83970d8e1954024849d18be0c4c2c585b70676010492282010c7a0abc075844f037a09b410581fb1026084426c917b140601520c2c0590b6e0cec0248041093a069c36392450e4a080431e8249030904fe02c813f02d302f43638bb50caa25040a5838f0efe1374930875307be175c17180f10b46132c22f85c10d4104fe02080590d8e2ed450480590d8e01045da8183027d054e18e8821061104fe0248201030201644a08c5f0082086c02d85b7104204fc063c133018d04fe02c85b70676012402082010302069c36391cb0bba204c11389c703f605ac3c8809102a5016e02c86bf00b6097402c82510f7e0c740b581fb044e010402d84690b6e0cec16185ac80b701640bf86bf027e05a409b805a82d300cc012866080b7016412887bf063a05ac0fd82270d8e05fc09f87e9093a4914024805b0b6e0e5c19d870b0b5a1774499881303da0cdc2c5874080b701644a082510f7e0c7406a805b02d6497c24081fb044e1fa424e86c70d7e491402480030b2a05a41518c4910ba203c8ae825906f6498438589330b1646241b281a904c640442268e7682ff02f44a08251029504fe02c86bf0de201043f4849d0e660d7c4a082510f7e0c7406a816b00b6497c240813f0082060c10d80590d8e012412d824111ce05fc343413f80b201243f4849d00821afc0c1821b0de21ccc1af8b770f4a444c76990f9027e1f1413e429f802a1a7a14ec323136109f61968342845f00cc1174279928216dc4428397090a0c74631426380920d940e58549108e270a12dc133203509461c7834f24c1092601285dd0d5a08c4894417fa2f605fc52e89708483431c8079113043617fa0d3c349034e39e20e3c32b15a10166120832b15a201620d6c6050bda071c0d6424180b20904123c659050a317405e81ff064617440a5830707160b04132424180b208044e6423f87261e620c6c617031908ce62f81ad8726025c0d6422f804a3a9a116c4b90535085e2458319084230443b14199806606620f7ce7500263c0a0e5c04902d216520e4c2f9083906d600c80150fcd01665358058834f0d2400c8e50830700cc52f412b9ec21fa47ae40bd863a090202cc00700b2130c0208049017a060c01c8459139e0f5c30b86e50b0615dc09581288307190c05e818300b2012443882e901d6091c34d861f026a005406b40bd80b202f412e4183830601660038058825700e42dd8459139e18cc1eb853d025615dc267844280b3190c02c4195804a06ba02cc195008201240e48195036a0164174802f0092069c09a81a90e4a2ddc0e58a1911221fa40758fae83973b2c3158ec6836b065402c8041009206d40e4c03908b2273c1eb83ef0dca15dc094c23f01d604a20dac049036a1bf404380490f7604dc01281c90c5609f478641c984fa3c220dac1b5026a20d400a872501d6199a0dac02f026a021c0d781b51cae006406b41b5826a147c31583eb0032394a0cac643017a0a1c05e8059032a0124366813513a6006439280f1031d065605e8059009200bc0ca86cd010e04d40d7801516ee286488487e9221d06567268ebf1d86065473a418b8a3e0faa02cc0070c8601620c2c0eb1ccd05fe22d900280b3010402c82ae827f407c3f4901a80b302f4020804900b2031c024813f141214f44e7413f85c600bc0998a0908b212a408c848111be126c16d8019055901660208049018e010410d81cb00b2053409f405980920d2430485d50c0e14f41eb818b0842112c2408025009204cc0bf860313ea06fc50e87250f4a2ddc16d881b0fca21743e291890b621c0402c826d12c619ac4b3866d045a08bc11884db04aa0c5414c829f130a28fc39c81b4827f01240208349004a04cc4fa81bf0e4a1e943f2837b0f8a16c41488c5f027e06ac0d681c9012228a40c241cb8082096a0dfc13313ea1e9452b87e50f8a15e20d7c135010e00545108250817b190c00380bd098602f40248871035e) (q (ReplayFast.packedGroup 6 0x1240028057145601240028057003a048c0f540db800a19cc02b4089800a1a9a034c03900d20224041800500ae18b40438fac8113001402b80db011203dc316804900d603a409a901714221af40a340e980d644ba06dc00500ae036c07b804901d21b0c35e8385026a18bc817883b202503de4fc81ea81d327e4316804913062b8407480f7202212940b640f78092284480740e9826a284488840db8092001402b89d10066001402b801d0c5a3ed409a894310ba3eb4056ca2d07d50226002805700d61bea034c00500ae01c4034855280e30014334405d812a1cf201cc0ad00ba00e403880890b5245ac017806b0092036c3b780e9045203dc47d900105fe403207bc049221e43cc0ca900a81d33adc7608ec3010e163449f40db80d6012406d822901d203dc09b878923921e1a07bd015057240ca074c1350a92126447e852a81b701ac02480db1cee0ae474140db80d6036c09a812e81b73b3415c8eea811345ac2d48049005e036c0448e79203e08a437382a681b7111401790fd21d63ae40918087045228f2044c049011204cc114862d01b644b2044c4451dae3b1448d854f010e1b9c3e94071809203a40448071024629d4044807101ee09cc02480050a260254035856501fa00940cc8ebd1d820a8c2c788171006166207ec62d00fe241c31780fd0d7a441a07bc0491e9639340888f0280e3012453a809500d600cc07b807f020201c409282a30daa08a47408a7d1d0504963168049204501c602480050a2601c42c587c6820303dc03f8033009229d40028513012a04d4626894322be21d44bd40f7809229d404a80f71c8a3c3c1148547091615c43ea849b1e160a8c0b240f7806629d404a81350aca03dc15181a5006639641148207102647648d3897a81ef00cc0d28f6a811329d404a818301123d0c75c82290daa43e42608570811329d40c180f700fe012404440f7812a01ac7b08f631ca208a424585710faa126c7ae82a30e2e3122074c0f101d2012407b8a2b01f600142898135106200bc31680fd0d7a252a07ec12904523aea07bc04901d203f44ba862d204e049431286270d7a012419b813700660124002851306a603dc4838100824b0cdc01980050a26024409b835301ee04a41bd820302a103f607480fd010e10dc03f8e4f022308a447d410185320dec02480050a2601ac04884ad024a1a9424d850e81fb03a409a8033009200142898a0481d303c40248703043602264a9862d225a285c80c403980ba01240568005040205c4074916b1032022409b82a5010e00e4097812a811300148328087011103a602e80ad01fa03c4074800502e60124080811120c204ae7e88a191d11044600280490a2605cc019800502e2196c09b87b3116200e42a3843b087900e600280391d29040602480050a2605cc02680cf020241847e88d8f1b16415c7449063026a28842c6802512322174440843d02c2147428d854310c1040600280490a2605cc0198005026e211483682b9211903a60028173009203c4044c00520ee3f5482c8a171d19017602e80890193122c0278420811302544db8aeb07821fa417a405d8d86012405680e9020204ac044916722d6007c02e8a890a56112c0648087027a43bc80081111d6d032603586c300920324091876f0d5a43bc8039109032a3af2064c06b00921e7c00b801d14aa0894741405d82de1b0c3788049088a2a24295844b00ba021c47380c90452048c096405d80920174762900f02230a8c1148701074a081a064c52b0896012422286c311ce08a4096825b05461c541e1837b02220c341a780c8825b1ab43d28805203504ae024812b02461c0c07880fb000a01240bd806b0d8600bc35684e11d7a43bc80381af221104ae078812b01820124002851314c904ae02480050a2600cc361821b1512239c114812b20361b54783412b80661b0c37885ff026604ac094c0f70e461772080c005009213840b840e9815a03a48b58049093214ac0e484210afe320a074c6c3009200140788513005e03a43f48101025204dc017825b123608a436a897682531ab42b48681024b01ac3179145044a4482091c1370266400a07dc08701f503a63618049000a2a240b840ad851e02b206dc411087d034e23182a4815b29cc05680d2807300148308fdd007241fa069c0d301d2036c043849e81d303c40ac80d281b7252c02480050c5e18b41768a172049034e07880050402034c04380e881a7001406d89a90092034c002862b05da285c7eb40db800a1032056c0ad01b503f60028463049902b636080ad012a169428a8525097d036e14780dd01fa1264210852b0afe02241278201002202248b4852b09321b040918461252e049417280c9051a22dc16680da81fb03c4002804902e203f4080c62f03d903f63608049000a144c0b8862d0c5e40942ff913881a700147ed8e93007241f2060c00502e6021c07e408f811e46bc40080d317e21b840cd40738952273c060812c80bb445c270911280b3163402c405b828a017202cc085110101461cd829309320d64295404187360a4c0c084990a5618041ac4039802a0094099805116ad002675d80131e89001610080590d8e222c0028395053a0a1438d826524c207ec1ef836905d609bc169400580b2195436380410092001424581c902a6175c3b484dd02d613aa002c0590d8e) (ReplayFast.packedGroup 6 0x61606586c9141e001430a8f9b1efa061413b85811df614641878081028a1ba47364185941e05bc32140cb9f62032c2778fb88197032c4db8fca819706147d287330a06032c7d441858e66061402b80051f36032c7d4818d08ce25543c68efb1f9239b403f88c2831b1ccc10b4145990a08e401b897f032e0ca40a2418b838a07220c2c00f00b63e6a0c1c20d07ba21cc10f417b851e05ce7cd862b1f3105be0e7855107c605b6002806b00ad04fe642813f05cd05966428165183a09ea0b4c1fd03fe0a444394165983a059413286190dd9059615e826482c3009c422415980722dd20a8c043002a155a0a4c0491ce9014e049819304d6014c185404d809a40fa0a3ca750e5d05165908833031a139209fc23502d621cc3b5861c826321cc0b588d28253047404f40f583ca0f6206dc3410662194c31a8295007e17e422b88cd01c60f1c20582c702d60cd406a40b3813e40d2047cbcf0e51023600280570db2036c82a40698c5e3ba201cc08d008a01a431980b301ea04a4002803900ae03c40478e8681eb011400286330166189401c8417209902ce03480b3026a011404680330c6618c403580f50c5a04a401c90c921be43842a3858d04c204bc2cf40f58c5a011407a805b0c4a04c420b8f3a826301a43188045011a02cc09a801d00b604c486f805f00fa3f0a098c069008a02340598135003a00cc0e140b3808a18cc0948049016600e44b740b3800a00e47e7408d808a01240028633011a28ac7e8408d808a023431980b30253189420b40b380b626ea046c08d008a0014319805701b60e8c823408d80d201143198631011a02cc4f688fb07a902363198045000a01a482d8e89046218c447d906080fb01f423b40458c6a01142e280e5008a18cc31a808d0243426c083c62d206d0236034881500d2041c31a812921621634090808d1e5904a60348107008a18d431690450b1a023478981218a56112c3ca4107808a18d44af404580d218c431a8625008a04840838a6b2146427c09885470c863ca40948e9b11f201ec13381ba825301145358635020e01a409086312146190c794854703b601bc7f181290fde3e5a094c04514d618d408380690242190c79481db00de3f8c00c83a30376090a083c625020e04a431a8045213e18ac44590a0820f048402280690c6218d431289b72146427c74d81071fc601bc0d941078a8e1be442191a502620f4c28c89d5020e4282098c1350c2a3f8a094c48b12461d1425885970ed219bc35441218c6618d40228a6b2131040603d826711a1011631a863300d2048402281012136222c0944101824201a431280070c2a189431a8631020218cc02281310c563a8a098c6310c6a0e5c2db833b075e11340138547166a210c2fe82d70ca204d47f54101a15e3a7c85686151fce212c0438100808b001c022812a825b18ac7f34045800e01140c089cd11a20892095d09b025318ac84e41218c6618d40908125a13618ac003909c824318d40348121024a071c12341258c4a01044688615044a3cd40988fee8247001c022412188c605a208dc0411e5501a631a8069214a046c05880070c5642a208dc635133201a608d800500d2159402b411b8c5a188c312805b04d2434a034c0050c4a188c03480db04d2412a034c633029201a44a84111a13e3e6453a8e9e8203105c84a40fd826a00540c540f9a1422e2c85b40f38d761f0c7cd40e983d2007444640c18236123c55286df07e6048407c40ad80423a82047c0050092064202dc03901b603f402d89e101d604dc02480ad03d618b4024806b129e39a47e28f79011e06547d640ad800a27e446e405b81fa036c01c805b009203ac31685bb095218943198481015a01fc00d827301d22b1c06040e980d63f140749028818303040f588a3026a217481185b3202103067df8fad01e64672056c0c113f23be202dc0050092144c316805b0202009411480ad02221b543058fbe82230124060cf0901d23be2056c101004a016c31680050092144c0608229004a1b5403f804900d6408c89e80a7026a288488d885d0159030600280490a2601247b28f09026a029c0608906820318b400280490a2603ac73d80e91cd1016e316862f000a01242898633020208a402d81110c160b82088c6790846044202dc229004a18cc25c86790c5a18bc0248423098a1fd4225853f0182044402d886b2049016e1398135239631344ee88090f8a016c0f941118c5a18bc7b386bd14b1040631985ca81fb036c01c810113c200e406d810101fa036c3168039014603ac17881110b52028c0de822900d6048c103880f111e204c8bd912f1f6a44448f384a70ace1782080c62d01fa049408082730c5a01ac05184a9088e44a4897848b225a44443c980eb1f69049607e862d01460014115812502461b540804125814600947684123814644a2088c0a31da104060518f5a81fb18bc3168633014621ac89540f78092013206dc039000a083a044c02501ad00e603480390112036c002805701ee18b40248133026e406206dc6c9000a015c03581e08113001402b87470112036c0198049000a015c3168fb51ef23efc2d4813505460d4c77c40db80660124002805701b618b44aa8fb51ef216a47e181351df201fc42240db90ca015a044c00500ae27ec4a74069807201a406d808881d304d40f540898112)))) (q (q (ReplayFast.packedGroup 6 0x100445b8321059605bc1bd836d0eb61bac28c8188816b273c05a80bd145d064e25189931126209a091c19302464112072c1370f1502ae07280aa80cb04cc032411987f204620dec00502f906de02385208323001c0c841b580de0642095c0a3025506ce080864281df07d41118219044102be08e80ef15d2161c05741af8bee17cc39b41a5868a153c521406580460194380418b807218f20c0c041024104ae147812a808b01141e4417f8506171c61c408b811602fc05191790932062a01dc03b008d05460f88f2e827f155c0a881a482330fdc1f081d68217021c5e341018d8e4914080863524c604fc04f410182021d3416c89410082042a080c6c7248a22142db83970caa05640da81010c7a046432a88850b6e0e5c363924502b206d40808367049617340c084dd06a9046644285b706ce19541cb86c7248a05640da87670ed6040419c80410366317c08c84910cda0c4c0c081fb07de18f405a8211056d04060ac86bf02020014024806b02e104061cb85b70d8e491438589330b161afc0ac876b0ece22141b384e3136e05f407081af0202424c85290a7010e00c4251846f10ae457c215844b089a3a74171817f03020ce429a841e82031b1c92283970d7e16dc38589330b1626dc0be876701c206bc3b5888506ce19540db8339008206cc080848108da46cc15f41b7839a17120dac2750e161d4a0d9c1c90842170c4fe41af8c56426a0d4c28f034f04b407041a5803239220cdc62b21550666742903d092e40da0cac3b9076210920c9c62d2161064631580e08303175c3bb40f38b3a07442b540e181c242cc07981590326410407983030082066a079c195213a064c82081811d46063c84b86431e6201fc0cc90a909de05f4078817301e600b47f58a97003206443d94199a16e13f40ca909d031e425c15c8a6102f906060ca909d0326410407090b3031e425c02181811e6201fc0098199216e08b40be81a5215216343e341918326410447b8190834b064c820804303023cc40c7909700fe23dc2c086c904ee293c7f541999e62004c0c7909700fe009c0cc90a90606066e0c990411282042a0ccc0e12166064c820855b216a066c422419581c242cc31985bb1d46008c0ca80e1216618cc2dd8ea3032641040c08f310026063c84b84b902fa021c5da80a32152035c36390b6832b028c0ca41938c5a42b2070c5c501c226dc0be86790332064c84e80eb02e61b1c1ba8397039a3fac35f849d0caa3cc462f83130032162c26a4199833606620c9c0e10cf2064c0ccc1cf2151064e0c98ea301c2063c84b89b702fa03c40438173005a2a540bf90b4832703840cc90a9031e425c0c9817d0fa207c4798419381c20664854819b004e19e40c790970946064c540419b826a07347f5419981c219e40e740e1831e425c0708173033242a4051909d09de05f404384a301e23a8c013852f10fe3faa0ccc18f212e06640be90b701c205cc07582b921390666070817301f3025409c40e181f203840cac1372151038607c90b709de05f4070837b148a06460998fea81c3028c84e818f212e0384443884d0b16097c85a40f981f242a40c884ef02f90646051909d095600b40c79097010619e42978feb150200640c840f9819e0664751819514e203e20ccd0b7031e425c0cc817d0b1a03fc3a5909d088e42d20ccc679042d065633c81938026064624e8f30831f15d42e2418d8b1a1c420c2c65f0489060e0f485c482fb1e1481c800703b505ee078817282cb093c0dd8083230605ca061c6c30185057685481318c564292017c029005e05ca08fc32306561b0c3d081830619036e642834d0f9e0352065c04701b6001c065410d9df201fc7d140db80e2011c06d8165021a0144315813081c7014403d80e2821b011c0288145008d036e13880a301b618ac09b8fb481b748e403d80470a9a036c365821700a218ac0238c570412047a071c2670591036e06d8185031e038c0c280cb0c56011c08680db0c6a0474568807102b9038e0c280cb01c618ac0388fb481c7061406580470c6a0474523830f030a032c071862b03623de20aecfa7026339a477c8fb503e23e8a071c0470ca618d407e82c701c6107420f849104a61e0c34e866b23d103f6197816b026207ea071c04701b618d408e88c500f205f432983f70eda038c2488c0681c7011c197922508c214d4194815c81b7194c31a8047007e0a5423a85f908ae08dc06d817d02620ea407182c708161cda06dc04701b6032c25c80a3118a18d408e81650c563ed47e28e691f5a3e8c5b080fd1ef1047e051811f1f6905ce0b98007139505be06a8c03059501c60b7807102f505be0238581064606340658c85014609c40b7834d02eb21cc173416f8ec20dec0238c850b020f64364818d019618540b7862b1cd23de40b2864303b200540138fa302ea06fa0c6c047031a0a04509418d830a05ec002805b12c2015a0c2c047029f284c1a8834d03ba07e2065c0cb026e3ee4099874d1ef9032e7e08a0f00a206147dc80cb1df602040a78a0f000a3e6c62b811d0f1a3ea431c8fc7077a3f220a7ca0f1df639b400980cb010200147cd8e6d030a3ee406580230b7e1a8c8af87c50fca053c0fe82270f163ea414a857d08963f2c38081cd1ef9053e0028f9b1cda0c3c1948f7d029e16c428c81b7083e11d4225887d1f51) (q (ReplayFast.packedGroup 6 0x7c0558021001e459c1be40ab8036059c1be852b0156116474c40ab801a1af4022808700e214ac24c839f23061164055851902e605bc09181370f360fac25380ac8037006c04ec62d0c5e03840338fe6803701c431680b9026a006c25c862f01c218b404e807321563a7c053855902e5006e03880790c5e038435e8bb50c5a42ac0e38167013a06ec0be81350172006c05b8519139e3a7c5c5800f007a033c394854b0046081485740cf82ce02740dd8908816f059c04e81bb02fa006c1f5879b094e003c07880231d3d01e60be858d038d01c600681e9033d00d603380e88013033c004809f024100260048079000e274a004c005024a02dc03c803501ba001c03b807114d603ec00480f3020a18ac75d91050206440a082c079006a0374003807700e229ac07d8ebf221a442c081c58d124903ce0068007141100260098008806b00d40a2400980f23afc315800881bb3214931894102e902de53580b680f30144002818080e30014038908f00a2003406e807114d642e485d8005211e042c03c836b104a3e7408090c50b1a244c48890bf09c2430a06ec07104b9036e1a6838d0609033e02d8071000a050a05bc007050d01c60b38049000a050402b818502e101a60348071016e027c083800d00e202dc04f818b00d2027c2e2862d10d610b205bc07100d220940c8407181e201a474f807100d2059c05b8ebb019e3b1c7568edb118a0ae477040cf9d8e036449588a080e3003403480f11d3a3b4404f8007001a079a01ac09f017a00d411c80710eba2c840e480db0439024e006815c80d3003402d805300d203c4755406980a602dc006806900da00141d18e8d01263b4c01c865f0c5e0d6c76a4093801a3b6475c8ed709460e72034c00d012645a47624053816e037407980530126001402491691cee3adc66f8cdb1d1604d40348ec9020618b4067410380da3b3c45781a480d300340028e8b0072197c317835b1d95014e05b80dd01e6014c0368093000a196408183930dc6251c216916900d1040e32c85470b1a04dc284886d22a60c7c4b44053816e0374079809322d2037405b80f3012607dc00281491d123b0c09a858d0c5e014c75f40f380b603cc8b58ea7026e04ba079c05b000a03cc03580f11d0d03ce02d800501e23a9c1178e871d6a3aa402485470b1a22841308e7281df0014024819c81bb03c402d8005016e3acc766806d1dd601242c68e951d0204d431780531dcd033e2a3803323b2469c512842f07a614242b684d70bb216bc2c840b7816e1c8423180cd0c5a0a92066c005032102de05b8721017229d40c38eac80bf017c06040b982ce425205bc463019e016c39081108153027c23a8295044e112c03240a388c6059c0dd918316f901de04f8351023e31b203ac20102ce167c1a5810d0e422e52038c09f065225fa036c88302d9012e4958475052a01b41259239007e0cbc08e804b01de01c438c84fe80e3055c05c8420809707fc05b9230808f001c234403b8f5a01d4203402f85521dca007c00f02e50036147807700b6011c0a780e10c5e0034023814f00ee016c3648101062e190c06e804c801b011c06e800d008e053c03b805b01c200ec081862f00950036023860d00ee016c0a781a9008e053c03b805b0c1a30d406186c906ea052c09f816b01ba00bc27782dd02fa00ec0998193001a3a841d087e30b6100be023814f005d011e02381d9013e011e03880470d9201dc02d8317035213bc0be82dd01c2231c00c807700b600ec0cd84a30c56178c8574071808e1b24051858104ee11fc03b805b062e06a4191815309de05f416e80e1020200ec1b980a901aa006431590af1902033403840a9808e01dc02d88c6808f04043218047014701dc02d85c4808f24ac023407780761b2408181d700ee1ec40ec804a80ef040c09d8103000a02a201dc28f00760014051810300b60a2201dc12b00ee1b2401d81db05bd00ee095803b008e459c03bc12b0d92040408181db03b2011c01d8077081210041b7834705960a5c3778691184e05fc30e40778d9201dc23181d901e626d419380a3091903ce36481d9008e00ec04881db029e028c06a81c901e62b4c084810f020a05dc17981270b3a045401d80470dde088431183b30991042616a81a3038103ce0ec804700760774048814f02020bf407981e10dde088431181cf02120bcc17d828f0ba1073e08080a309da13240e784e910b619120f0c10103b2011c01d81dd029e0bf407987ab0d92076c08180a3042a495c26c82f70212078454584c883c3040405181cf09d21914141867683bb02440a78761047616e417b81150212068c0bb41d98d9207640edc38d031107663648375190a05d20a7c68506a22fdc08f803a80ef028c277807720ae053c051828683af0a3c0f4810302bd07461168216839f18245844193810e064a0e5c3bf0e4d0146495805083930ad416280d482770a3c09d41c78202048a0e2c62f038500be00f8357005d070e31680492049061e02f804901810326012889a818b04d40c340c18182026c33289b70ae212cc06480c48183059c10084030182026c33288db072625a413f8bf50909063e0b380050d2a18bc0c785a12049063e0b380050c5a1a520c4c34d0619056e0f2815a82cf1c140b3809f0b42063a0b7c017003a019c73840538cb21af402983f90812) (ReplayFast.packedGroup 6 0x5ca00dc00b001a016c21180110162410c2a3801b02fa021c0cc401b8846004406940179d3a004c08d4011813e001c005800d0022027c412801b0f6e248408e80370472065c004807b0072032c10e826d0532005c12a8545059d006e412809f003a0144065852d003e002408080450036072c62f401f80160034041802d003e29c401080c70905008600682ae803f2034005401d8052027a008c011013d006e006809f2472013c04c81ab029a179c2f4873680230d3400840178076002a008cc8502d20c8c0ba400b8016004400b86d90d6606e400681670092007c0368201012e006c00e814d032a08ca00ec1670402025c1c9801b032a06b424240178022002c00b816700da1b640688021000a015c024801f0c5e18b44a7849f0386022c01582ef003a0552010c0050bb6015a00bc0110016059c00280210db2034400b40218a4e00340b380050092045c1c1401780ae00341c2400b80221684008800b0012005c0108167000a015c3178033093e059c02480c112aa0092019c1670092404c0a38e7e80430044005800902ce00141c08057006600f400e80850266120a00bc01102ce01240058009002e00840c78167000a015c1c08085036e189c4b4829902660d72010c0110016005c0b3800500ae00241c0865f02ce25a414c8a230191005e004801702ce001402b862f183e00840e18025813618b43178167006600140068aeb0ae2162c24d82ed018a44aa010c167000a127c02b401782ce001402b822900860124060862f070244840dc81a0801700240088021004a196400681670092017c03680050726039c11f8969128e09b414c842d031e032431780170452202c4078811100e223c2fe81f3061e1c3c19d803f001615a489a857b226d002e114813506ba1524005403f801a449c8909115107e449201ec1c502cd00960b38009000a1af420b842d0452005c35e816707262bbc15d88b7061e0c9c19d8163233e3084405826d100e07ca010c0110c9a01a200fc4b90181006e04b816704021c3c5778c250c4e08fc57d89688023003400d8011008e412a008c01f00420014012819100220024010803f007a014c5388f9f1fe6433c01685470095014e01e80210022002431c812900a20154121807b0e7a0b22025c05101c629e479c403f807e001c010403f88c600f40108011001218ac0658ffb00a2038c0168a97026a0aac79e403d804200a619480db02d1009600f8025104a008400281b4804b007c0128825004200140788e98804b007c0108005002200240128015104a03e407280410375009600288251fc1008600680110012006c04f80b300ae0fc4024803300723f3c5ba8135054a41543f4905300a6151c226808e8023003400d8423002202cc02b80211342012401e9167209e41247e780ef0072190409a85bb1d0e009406b815901190046014804b007e004404880ca8097001401ac0eb02e500a6066803f052a315c23a844b044e00d4028801100f600a409b80550f6621d442e804b00ca044c780404f88ea08dc11a803f0c762b2c0ad867b03c5012e008807b06363aa451a81011d69011601f863b035e04640ea4035807e11d411382950896315c31d8137015e00d408981de806b18ec025803f015e144200fc01b209a001405c80351f4604dc02280090c7600fc14a8475003e0044225822700f601940898ff700963cea022c04f008a04dc01a8fa300b2006c8268005017201dc003926321be02ec0e890c880b30fec00d904d000a02e401b823912fe03d430d8188809f011400d904d000a02e4027823505cd013e0228137006a3e8c00d904d000a02e406a87550eba089c756804f001200fc14a8011089601ec08980a91e76074c7fb404f8036413400280b9008a03543ae805100ea03f402a8242808b00d400d904d000a02e41988237065e43740fe84751fee0c3c00481b100a2018475640358036413400288250171008600d80f70165007e2dd8eac803707a404f800f006a006c01080ef00d601143168f3b21c2436c00f80090066013c864807d00ba3e8a027c081079d007e02781e902be18b401a809f001e00840778637088e007c0bc90c8809f07a40af86bd008a18b486d80211e7600d400d809f001e03bc0278ead0d9e016400f90c9014e248c1688fa280b3003486f81e9013e003c03590e1006a00240c58435178a18a2027c62d21be011486d81e9013e003c03590e1006a010c027800900a6151c2868fa2809f07a40af809f001e01ac31690e1006a006c01084a9139e01cc240851921920ba40c6404583d2057c006803910d500d600689508043003431681e9013e003c03585a9073e126428c8021006a00248c184a92192434c8708fa30d36006c02c4035801a14ac225839f0a3218b45a490d2804307a404f800f009218b400e8ff6803f07a404f800f003601ac8708ead0b3e022200dc1e9013e003c024813512dd003e006807102ce003c00f81bb0c5e038435e862d02fa006c004804501b242aa00fc071003604f4004400f80360024038876500e2027409a862d1e5a18bc070801b0c5a122c038801f001201f40078095009e29d42b884190936112c0108a6300fe02e2010c01b0012009c74f401f8b5200d40c1401b80360df42d4818300e204dc0be8079003e028c00d80710156005c35191a506fa28541cf401f8036))) (q (ReplayFast.packedGroup 4 0x5940de801500821d8c13681370f36084c437887522ba008412a87b301be00d2010c0110f1d007e005800500220384000800902ca06f4240862b012642bc09b81010a9602940914015801a16ec25489cf08b202fc3128007017a18545178c87016a21dc3d380ed11c1000600a801f00420002012c0ff038d00860028011000e024c00280110846010c0348173003e00840e6812301fe29ac0de4021800a004400380e1025a002c00280110846010c0348173005a020c00380e10b7a001400880e10ae618ac0208f2c803f04dc00f401d800a004400dc06f012500560068015002e04dc058401780b6002a00ac05701e20006005801100b6006c00084730007019c2074001801a002c02d8011002e002c02d80110006000400a8787103a010409f832903fa07fc136825706f60c141b48670802b002c02d80111d4a004c00a8f3300c63fb200dc00b00b6006c00e80210486002c008807b010e04e40de4021801a002c0088e9d1682429c0208f2b005e05cc43388a502f9007600e801f801a002c008805b000e057200ec00d0016004402d803916ea048c0038423003a3a94013801f0f521ecc8d98875146a0a6c0de401f80160044043807f037a119c799401d801a004401c8b75000e007411681bc803b002c02d84230022021c05d816100d2) (q (ReplayFast.packedGroup 3 0x1fa4000401b801600540068003000a00440a88ea080330034001801114d606f4002802500060044002817a802b06cc001400d801a002c0018005002200540048a6b037a00040208f2b0062006c7f2813300322a0425187e9214d006e00e8002802b00340088003000a00042238e9d002a006c7f24015801600340118003000a00440208f2b002629ac0de8087000227d409981bf0fca1e941bd87c517460c74061816b0b61000e005805b002217140088003009a138400040038022000a000c0010012083c53580070022000400280e1003e00840808014804300340028011026100560058011000a048c21085190012) (ReplayFast.packedGroup 2 0x170022003c0068003002200140008009026a183400381a680130024005800300220332005c00b0002000c2238015001a004453581bd010e001474f8f2d002604040758123014205ca004c00b001a000c0088a6b037a021c00480d90012007400c801a803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40821 : (runProg 6 (evenMask 217) (s40821,get4 s40821 0) p40821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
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
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h75 h77 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z7257,(R u1 Z3 1)⟩,⟨Z936,Z4997,Z936,Z936⟩,⟨(R u96 Z1648 96),Z5686,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2465 48),Z6598,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R Z7556 u116 116),(R u1 Z201 1)⟩,⟨Z1126,Z5133,Z1126,Z1126⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨Z2807,Z6762,Z2807,Z2807⟩⟩,⟨⟨Z345,Z4762,(R Z7784 u116 116),Z345⟩,⟨(R u89 Z1287 89),Z5338,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6035,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3029,Z6905,Z3029,Z3029⟩⟩,⟨⟨(R u11 Z568 11),Z4915,(R u11 Z568 11),(R u11 Z568 11)⟩,⟨(R u89 Z1497 89),Z5473,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),Z6226,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3255,Z7082,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,Z7277,(R u1 Z89 1)⟩,⟨(R Z985 u81 81),Z5021,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5715,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),Z6642,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z259,Z3830,Z7609,Z259⟩,⟨Z1160,Z5195,Z1160,Z1160⟩,⟨Z1988,Z5864,Z1988,Z1988⟩,⟨Z2837,Z6814,Z2837,Z2837⟩⟩,⟨⟨Z380,Z4798,Z7812,Z380⟩,⟨(R u89 Z1337 89),Z5360,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2158 u34 34),Z6088,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3066,Z6956,Z3066,Z3066⟩⟩,⟨⟨(R u77 Z659 77),Z4932,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1522 32),Z5543,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u77 Z2336 77),Z6390,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3317,Z7111,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3645,Z7498,(R Z139 u75 75)⟩,⟨Z1029,Z5053,Z1029,Z1029⟩,⟨(R Z1812 u97 97),Z5750,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 Z2640 50),Z6712,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z289,Z3868,Z7657,Z289⟩,⟨Z1189,Z5227,Z1189,Z1189⟩,⟨Z2019,Z5954,Z2019,Z2019⟩,⟨(R u113 Z2933 113),Z6854,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,Z4825,(R Z7841 u116 116),Z472⟩,⟨Z1378,Z5378,Z1378,Z1378⟩,⟨(R u11 Z2193 11),Z6136,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7001,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z704 77),Z4948,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u96 Z1560 96),Z5573,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6436,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3341,(R Z7160 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z173,Z3672,Z7537,Z173⟩,⟨Z1083,Z5078,Z1083,Z1083⟩,⟨(R Z1869 u116 116),Z5786,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2724 113),Z6735,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z320,Z4734,(R Z7677 u116 116),Z320⟩,⟨(R u32 Z1216 32),Z5290,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z6000,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2985,(R Z6873 u116 116),Z2985,Z2985⟩⟩,⟨⟨(R Z511 u66 66),Z4881,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1430 32),Z5407,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2239 u75 75),Z6182,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3181,Z7020,Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4972,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1604 96),Z5628,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2409 48),Z6484,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3399,Z7215,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7262,(R u1 Z9 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5002,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5695,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R Z6606 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7564,(R u65 Z221 65)⟩,⟨Z1133,Z5154,Z1133,Z1133⟩,⟨(R u98 Z1955 98),Z5837,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6797,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z349,Z4769,Z7793,Z349⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5344,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6050,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3041,(R Z6911 u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z612 u75 75),Z4920,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u77 Z1502 77),Z5505,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2287 112),Z6352,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,Z7088,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3566,(R Z7282 u116 116),(R u11 (R u1 Z99 1) 11)⟩,⟨Z992,Z5030,Z992,Z992⟩,⟨(R Z1787 u33 33),Z5728,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6652,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z263,Z3853,Z7615,Z263⟩,⟨Z1164,Z5200,Z1164,Z1164⟩,⟨Z1994,Z5868,Z1994,Z1994⟩,⟨(R Z2862 u54 54),Z6821,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z400,Z4805,(R Z7819 u116 116),Z400⟩,⟨(R u89 Z1341 89),Z5366,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u98 Z2167 98),Z6096,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3078,Z6963,Z3078,Z3078⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4936,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u32 Z1532 32),Z5548,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2341 77),Z6400,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3321,Z7142,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z154,Z3652,Z7504,Z154⟩,⟨(R Z1039 u116 116),Z5058,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1817 u97 97),Z5766,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 Z2644 50),Z6718,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨(R Z296 u66 66),Z3873,(R Z7661 u116 116),(R Z296 u66 66)⟩,⟨Z1193,Z5234,Z1193,Z1193⟩,⟨Z2024,Z5962,Z2024,Z2024⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6859,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z477,Z4843,Z477,Z477⟩,⟨(R u89 Z1390 89),Z5389,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u11 Z2204 11),(R Z6146 u116 116),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3144,Z7006,Z3144,Z3144⟩⟩,⟨⟨Z724,Z4952,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5580,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z6446,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,Z7170,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z177,Z3684,Z7542,Z177⟩,⟨(R Z1093 u81 81),Z5086,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1893 u33 33),Z5801,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 Z2774 118),(R Z6742 u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z328,Z4739,Z7687,Z328⟩,⟨(R u96 Z1229 96),Z5311,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),(R Z6008 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2994 u114 114),Z6882,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u11 Z518 11),Z4900,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1444 96),Z5413,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2243 48),Z6198,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3192 118),(R Z7026 u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z883,Z4977,Z883,Z883⟩,⟨(R u96 Z1608 96),Z5649,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2429 112),Z6492,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3425,Z7223,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z3503,(R Z7266 u116 116),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨Z969,Z5013,Z969,Z969⟩,⟨(R u96 Z1656 96),Z5704,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),Z6620,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z3822,Z7570,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u118 Z1139 118),Z5166,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5855,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2823,Z6802,Z2823,Z2823⟩⟩,⟨⟨Z353,Z4774,(R Z7797 u116 116),Z353⟩,⟨Z1325,Z5349,Z1325,Z1325⟩,⟨(R (R Z2131 u73 73) u97 97),Z6068,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3046,Z6916,Z3046,Z3046⟩⟩,⟨⟨Z617,Z4924,Z617,Z617⟩,⟨(R u77 Z1508 77),Z5520,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R Z2318 u13 13),Z6368,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7093,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3614,Z7291,(R u11 (R u1 Z103 1) 11)⟩,⟨Z999,Z5035,Z999,Z999⟩,⟨Z1796,Z5740,Z1796,Z1796⟩,⟨(R u113 Z2612 113),(R Z6668 u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3857,(R Z7622 u116 116),Z272⟩,⟨Z1177,Z5204,Z1177,Z1177⟩,⟨Z2006,Z5872,Z2006,Z2006⟩,⟨(R u118 Z2869 118),Z6826,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z405,Z4812,Z7827,Z405⟩,⟨Z1348,Z5370,Z1348,Z1348⟩,⟨Z2172,Z6104,Z2172,Z2172⟩,⟨(R Z3104 u116 116),Z6968,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z671,Z4940,Z671,Z671⟩,⟨(R u96 Z1546 96),Z5560,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6416,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3658,Z7509,Z159⟩,⟨Z1044,Z5065,Z1044,Z1044⟩,⟨Z1843,Z5777,Z1843,Z1843⟩,⟨Z2648,Z6724,Z2648,Z2648⟩⟩,⟨⟨Z308,Z3877,Z7666,Z308⟩,⟨Z1198,Z5257,Z1198,Z1198⟩,⟨Z2028,Z5980,Z2028,Z2028⟩,⟨Z2959,(R Z6863 u116 116),Z2959,Z2959⟩⟩,⟨⟨Z497,Z4867,Z497,Z497⟩,⟨(R u89 Z1401 89),Z5394,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2217,Z6158,Z2217,Z2217⟩,⟨Z3152,(R Z7010 u116 116),Z3152,Z3152⟩⟩,⟨⟨(R u77 Z765 77),Z4960,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u32 Z1580 32),Z5585,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6462,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,Z7206,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3703,(R Z7546 u116 116),(R Z188 u66 66)⟩,⟨Z1100,Z5096,Z1100,Z1100⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6751,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z332,Z4745,Z7773,Z332⟩,⟨(R u96 Z1238 96),Z5327,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z6020,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩,⟨⟨(R u11 Z525 11),Z4905,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u96 Z1451 96),Z5417,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z6206,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3222,Z7039,Z3222,Z3222⟩⟩,⟨⟨(R u50 Z903 50),Z4983,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1634 32),Z5666,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),Z6576,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,Z7229,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3521,(R Z7272 u116 116),(R u1 Z40 1)⟩,⟨Z979,Z5017,Z979,Z979⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5711,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2482 112),(R Z6630 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3826,Z7597,(R u77 (R u65 Z238 65) 77)⟩,⟨Z1148,Z5191,Z1148,Z1148⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5860,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2833,Z6806,Z2833,Z2833⟩⟩,⟨⟨Z366,Z4779,Z7802,Z366⟩,⟨(R Z1332 u25 25),Z5356,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨Z3050,Z6951,Z3050,Z3050⟩⟩,⟨⟨(R u77 Z652 77),Z4928,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u77 Z1512 77),Z5531,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2330 77),Z6376,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7101 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7493,(R u65 Z118 65)⟩,⟨Z1018,Z5046,Z1018,Z1018⟩,⟨Z1800,Z5744,Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6696,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z282,Z3861,Z7652,Z282⟩,⟨Z1185,Z5214,Z1185,Z1185⟩,⟨Z2015,Z5919,Z2015,Z2015⟩,⟨(R u113 Z2924 113),Z6849,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z459,Z4818,(R Z7837 u116 116),Z459⟩,⟨Z1359,Z5374,Z1359,Z1359⟩,⟨(R u98 Z2180 98),Z6120,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3115,Z6974,Z3115,Z3115⟩⟩,⟨⟨(R Z694 u13 13),Z4944,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1556 96),Z5564,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),Z6424,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,Z7155,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z163,Z3665,Z7532,Z163⟩,⟨(R (R Z1068 u17 17) u53 53),Z5073,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1848 98),Z5781,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6729,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z315,Z3881,Z7671,Z315⟩,⟨(R u32 Z1209 32),Z5286,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5996,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2976,Z6868,Z2976,Z2976⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4875,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1414 32),Z5403,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,Z6166,Z2232,Z2232⟩,⟨Z3157,Z7015,Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4968,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1600 96),Z5611,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z6470 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,Z7211,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3710,Z7551,(R Z193 u66 66)⟩,⟨(R Z1121 u54 54),Z5107,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1919 u97 97),Z5827,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2787,Z6757,Z2787,Z2787⟩⟩,⟨⟨Z336,Z4754,Z7778,Z336⟩,⟨(R u96 Z1245 96),Z5334,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z6028,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3018,(R Z6895 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u11 Z536 11),Z4910,(R u11 Z536 11),(R u11 Z536 11)⟩,⟨(R u96 Z1458 96),Z5454,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),Z6218,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3248,(R Z7047 u116 116),Z3248,Z3248⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4993,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2437 112),Z6588,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3451,Z7234,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z7258,(R u1 Z4 1)⟩,⟨Z941,Z4999,Z941,Z941⟩,⟨(R u96 Z1649 96),Z5692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),Z6600,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,Z7561,(R u1 Z206 1)⟩,⟨Z1127,Z5137,Z1127,Z1127⟩,⟨(R Z1948 u54 54),Z5833,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6763,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z346,Z4763,(R Z7785 u116 116),Z346⟩,⟨(R u89 Z1293 89),Z5339,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2105 u33 33),Z6036,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3030,Z6908,Z3030,Z3030⟩⟩,⟨⟨(R u11 Z569 11),Z4916,(R u11 Z569 11),(R u11 Z569 11)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z5484,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,⟨(R u112 Z2281 112),Z6228,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3257,Z7083,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3531,(R Z7279 u116 116),(R u11 (R u1 Z90 1) 11)⟩,⟨(R Z986 u81 81),Z5023,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6644,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z260,Z3831,Z7610,Z260⟩,⟨Z1161,Z5196,Z1161,Z1161⟩,⟨Z1989,Z5865,Z1989,Z1989⟩,⟨Z2838,Z6815,Z2838,Z2838⟩⟩,⟨⟨Z382,Z4799,Z7813,Z382⟩,⟨(R u89 Z1338 89),Z5362,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2162 u34 34),Z6090,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3074,Z6957,Z3074,Z3074⟩⟩,⟨⟨(R u77 Z660 77),Z4933,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1523 32),Z5544,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2337 77),Z6392,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3318,(R Z7112 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z7499,Z141⟩,⟨Z1036,Z5055,Z1036,Z1036⟩,⟨(R Z1813 u97 97),Z5751,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 Z2641 50),Z6713,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z293,Z3869,Z7658,Z293⟩,⟨Z1190,Z5229,Z1190,Z1190⟩,⟨Z2020,Z5956,Z2020,Z2020⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6855,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z474,Z4837,(R Z7842 u116 116),Z474⟩,⟨(R u11 Z1379 11),Z5379,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2201,Z6138,Z2201,Z2201⟩,⟨Z3138,Z7002,Z3138,Z3138⟩⟩,⟨⟨(R u77 Z705 77),Z4949,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u96 Z1561 96),Z5574,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6438,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3351,(R Z7161 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z174,Z3675,Z7538,Z174⟩,⟨(R Z1089 u81 81),Z5080,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1871,Z5787,Z1871,Z1871⟩,⟨(R u113 Z2725 113),Z6736,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z322,Z4735,Z7684,Z322⟩,⟨(R u32 Z1218 32),Z5291,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z6002,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2988,Z6879,Z2988,Z2988⟩⟩,⟨⟨(R u11 Z513 11),Z4882,(R u11 Z513 11),(R u11 Z513 11)⟩,⟨(R u32 Z1431 32),Z5410,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2240 u75 75),Z6184,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3182 u54 54),Z7021,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4973,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1605 96),Z5631,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2410 48),Z6486,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3412,Z7219,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7263,(R u1 Z12 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5004,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5697,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),(R Z6608 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z3764,Z7565,(R u77 (R u65 Z225 65) 77)⟩,⟨(R u118 Z1134 118),Z5156,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5840,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2818,Z6798,Z2818,Z2818⟩⟩,⟨⟨Z350,Z4770,Z7794,Z350⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5345,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨Z2110,Z6054,Z2110,Z2110⟩,⟨Z3043,Z6913,Z3043,Z3043⟩⟩,⟨⟨(R Z613 u75 75),Z4921,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u89 Z1503 89),Z5508,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2295,Z6365,Z2295,Z2295⟩,⟨Z3261,(R Z7089 u116 116),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7287,(R u1 Z100 1)⟩,⟨Z993,Z5031,Z993,Z993⟩,⟨(R (R Z1788 u33 33) u51 51),Z5730,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6658 u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z265,Z3854,(R Z7619 u116 116),Z265⟩,⟨Z1165,Z5201,Z1165,Z1165⟩,⟨Z1996,Z5869,Z1996,Z1996⟩,⟨(R Z2864 u54 54),Z6822,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z401,Z4807,(R Z7820 u116 116),Z401⟩,⟨(R u89 Z1342 89),Z5367,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2169,Z6098,Z2169,Z2169⟩,⟨Z3081,Z6964,Z3081,Z3081⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4937,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u32 Z1533 32),Z5550,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,Z6402,Z2342,Z2342⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z155,Z3653,Z7505,Z155⟩,⟨(R Z1040 u116 116),Z5059,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1818,Z5767,Z1818,Z1818⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩,⟨⟨(R Z298 u66 66),Z3874,Z7663,(R Z298 u66 66)⟩,⟨Z1195,Z5241,Z1195,Z1195⟩,⟨Z2025,Z5964,Z2025,Z2025⟩,⟨Z2946,Z6860,Z2946,Z2946⟩⟩,⟨⟨Z480,Z4844,Z480,Z480⟩,⟨Z1395,Z5390,Z1395,Z1395⟩,⟨(R u11 Z2205 11),(R Z6148 u116 116),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3145,Z7007,Z3145,Z3145⟩⟩,⟨⟨(R u11 Z741 11),Z4956,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u32 Z1576 32),Z5581,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),Z6448,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z185,Z3697,Z7543,Z185⟩,⟨(R Z1094 u81 81),Z5087,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5813,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 Z2776 118),Z6744,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z329,Z4740,Z7769,Z329⟩,⟨(R u96 Z1232 96),Z5312,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z6014,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2996 u114 114),Z6883,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u11 Z519 11),Z4902,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1445 96),Z5414,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z6200,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u118 Z3193 118),Z7032,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u50 Z896 50),Z4978,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1624,Z5652,Z1624,Z1624⟩,⟨(R u112 Z2430 112),Z6570,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3427,Z7224,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,Z7269,(R u1 Z36 1)⟩,⟨Z970,Z5014,Z970,Z970⟩,⟨(R u96 Z1657 96),Z5706,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),Z6622,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7571,(R u65 Z232 65)⟩,⟨(R u118 Z1140 118),Z5171,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u98 Z1963 98),Z5856,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2829,Z6803,Z2829,Z2829⟩⟩,⟨⟨Z354,Z4775,Z7799,Z354⟩,⟨Z1327,Z5351,Z1327,Z1327⟩,⟨(R (R Z2133 u73 73) u97 97),Z6070,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3047,Z6946,Z3047,Z3047⟩⟩,⟨⟨(R u77 Z646 77),Z4925,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u89 (R u77 Z1509 77) 89),Z5524,(R u89 (R u77 Z1509 77) 89),(R u89 (R u77 Z1509 77) 89)⟩,⟨Z2326,Z6370,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7094,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7292,(R u1 Z104 1)⟩,⟨Z1005,Z5036,Z1005,Z1005⟩,⟨Z1797,Z5741,Z1797,Z1797⟩,⟨(R u113 Z2613 113),(R Z6672 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,Z3858,Z7627,Z276⟩,⟨Z1178,Z5205,Z1178,Z1178⟩,⟨Z2007,Z5875,Z2007,Z2007⟩,⟨(R u118 Z2870 118),Z6827,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4814,Z7828,(R u11 (R u1 Z408 1) 11)⟩,⟨Z1350,Z5371,Z1350,Z1350⟩,⟨(R u98 Z2176 98),Z6114,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3105,Z6969,Z3105,Z3105⟩⟩,⟨⟨Z690,Z4941,Z690,Z690⟩,⟨(R u96 Z1547 96),Z5561,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),Z6418,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z160,Z3660,Z7510,Z160⟩,⟨(R (R Z1064 u17 17) u53 53),Z5067,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1844 u34 34),Z5778,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6725 u116 116),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z309,Z3878,(R Z7667 u116 116),Z309⟩,⟨Z1199,Z5269,Z1199,Z1199⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨Z2962,Z6865,Z2962,Z2962⟩⟩,⟨⟨Z498,Z4868,Z498,Z498⟩,⟨Z1404,Z5395,Z1404,Z1404⟩,⟨Z2226,Z6160,Z2226,Z2226⟩,⟨Z3153,Z7012,Z3153,Z3153⟩⟩,⟨⟨(R u77 Z766 77),Z4961,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u32 Z1581 32),Z5586,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6464,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3385,Z7207,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3704,Z7548,(R Z189 u66 66)⟩,⟨Z1101,Z5101,Z1101,Z1101⟩,⟨Z1905,Z5824,Z1905,Z1905⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6752,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z333,Z4746,Z7774,Z333⟩,⟨(R u96 Z1241 96),Z5328,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z6022,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3005,Z6892,Z3005,Z3005⟩⟩,⟨⟨(R u11 Z531 11),Z4906,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1452 96),Z5422,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z6208,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3234,Z7040,Z3234,Z3234⟩⟩,⟨⟨(R Z904 u17 17),Z4985,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1636 32),Z5667,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2434 112),(R Z6578 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,Z7230,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3524,Z7274,(R u1 Z41 1)⟩,⟨Z980,Z5018,Z980,Z980⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5712,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2483 112),(R Z6632 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R Z7599 u116 116),(R u65 Z239 65)⟩,⟨Z1152,Z5192,Z1152,Z1152⟩,⟨Z1977,Z5861,Z1977,Z1977⟩,⟨Z2834,Z6810,Z2834,Z2834⟩⟩,⟨⟨Z377,Z4783,(R Z7804 u116 116),Z377⟩,⟨Z1333,Z5357,Z1333,Z1333⟩,⟨Z2140,(R Z6078 u116 116),Z2140,Z2140⟩,⟨Z3051,Z6952,Z3051,Z3051⟩⟩,⟨⟨(R u77 Z653 77),Z4929,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1519,Z5534,Z1519,Z1519⟩,⟨Z2332,(R Z6378 u116 116),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7104,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7494,(R u65 Z126 65)⟩,⟨Z1021,Z5049,Z1021,Z1021⟩,⟨Z1801,Z5747,Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z6700,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,Z3862,Z7653,Z283⟩,⟨Z1186,Z5221,Z1186,Z1186⟩,⟨Z2016,(R Z5930 u116 116),Z2016,Z2016⟩,⟨(R u113 Z2927 113),(R Z6850 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z460,Z4820,(R Z7838 u116 116),Z460⟩,⟨Z1360,Z5375,Z1360,Z1360⟩,⟨(R u98 Z2182 98),Z6122,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3121,(R Z6976 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z695 u13 13),Z4945,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1557 96),Z5565,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6426 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,Z7156,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z164,Z3668,(R Z7533 u116 116),Z164⟩,⟨Z1070,Z5074,Z1070,Z1070⟩,⟨Z1851,Z5782,Z1851,Z1851⟩,⟨(R u113 Z2718 113),Z6730,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z316,Z3884,(R Z7674 u116 116),Z316⟩,⟨(R u32 Z1210 32),Z5287,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5997,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2978,(R Z6870 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4877,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1419 32),Z5404,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,Z6168,Z2236,Z2236⟩,⟨Z3158,(R Z7016 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1601 96),Z5612,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z6472 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7212,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z194,Z3733,(R Z7553 u116 116),Z194⟩,⟨Z1122,Z5110,Z1122,Z1122⟩,⟨(R Z1920 u97 97),Z5828,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2795,(R Z6758 u116 116),Z2795,Z2795⟩⟩,⟨⟨Z341,Z4756,Z7779,Z341⟩,⟨(R u96 Z1247 96),Z5335,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z6030,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6898,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z538 11),Z4911,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨Z1466,Z5466,Z1466,Z1466⟩,⟨(R u112 Z2274 112),Z6220,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3249,Z7049,Z3249,Z3249⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4994,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5679,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2457 48),Z6592,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,Z7235,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7259 u116 116),(R u1 Z5 1)⟩,⟨(R Z957 u17 17),Z5000,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1650 96),Z5693,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),Z6602,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3761,Z7562,(R u1 Z207 1)⟩,⟨(R u118 Z1128 118),Z5138,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5834,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6793,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z347,Z4767,(R Z7786 u116 116),Z347⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5340,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6046,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3032,Z6909,Z3032,Z3032⟩⟩,⟨⟨Z591,Z4917,Z591,Z591⟩,⟨(R u89 Z1499 89),Z5487,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),Z6232,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3258,Z7086,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R Z7280 u116 116),(R u1 Z91 1)⟩,⟨(R Z988 u81 81),Z5028,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1770,Z5726,Z1770,Z1770⟩,⟨(R u113 Z2512 113),Z6646,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3832,(R Z7612 u116 116),Z261⟩,⟨Z1162,Z5197,Z1162,Z1162⟩,⟨Z1990,Z5866,Z1990,Z1990⟩,⟨Z2839,Z6816,Z2839,Z2839⟩⟩,⟨⟨Z383,Z4801,Z7815,Z383⟩,⟨(R u89 Z1339 89),Z5363,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u98 Z2164 98),Z6092,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3075,Z6958,Z3075,Z3075⟩⟩,⟨⟨(R u77 Z664 77),Z4934,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1530 32),Z5545,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2339 77),Z6396,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3319,Z7115,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z152,Z3649,Z7500,Z152⟩,⟨(R Z1037 u116 116),Z5056,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1814 u97 97),Z5764,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 Z2642 50),Z6714,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨(R Z294 u66 66),Z3871,Z7659,(R Z294 u66 66)⟩,⟨Z1191,Z5230,Z1191,Z1191⟩,⟨Z2022,Z5958,Z2022,Z2022⟩,⟨(R u113 Z2936 113),Z6856,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z475,Z4840,Z7850,Z475⟩,⟨(R u11 Z1380 11),Z5380,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u11 Z2202 11),Z6140,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3141,(R Z7003 u116 116),Z3141,Z3141⟩⟩,⟨⟨(R u77 Z706 77),Z4950,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1572,Z5575,Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z6440,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3352,(R Z7162 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z175,Z3677,Z7539,Z175⟩,⟨(R Z1090 u81 81),Z5082,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1886,Z5788,Z1886,Z1886⟩,⟨(R u113 Z2726 113),Z6740,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z323,Z4736,Z7685,Z323⟩,⟨(R u32 Z1219 32),Z5298,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z6004,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2991,Z6880,Z2991,Z2991⟩⟩,⟨⟨(R u11 Z515 11),Z4889,(R u11 Z515 11),(R u11 Z515 11)⟩,⟨(R u32 Z1432 32),Z5411,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2241 u75 75),Z6186,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3184 u54 54),(R Z7023 u116 116),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4974,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1606 96),Z5638,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2411 48),Z6488,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3417,Z7220,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3500,Z7264,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z967,Z5006,Z967,Z967⟩,⟨(R u96 Z1654 96),Z5701,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),Z6614,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3820,Z7566,(R u65 Z226 65)⟩,⟨(R u118 Z1137 118),Z5157,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z1957 98),Z5849,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2819,Z6799,Z2819,Z2819⟩⟩,⟨⟨Z351,Z4772,Z7795,Z351⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5346,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2115,Z6056,Z2115,Z2115⟩,⟨Z3044,Z6914,Z3044,Z3044⟩⟩,⟨⟨(R Z614 u75 75),Z4922,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u89 (R u77 Z1504 77) 89),Z5513,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,⟨Z2312,Z6366,Z2312,Z2312⟩,⟨Z3262,Z7091,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7288,(R u1 Z101 1)⟩,⟨Z995,Z5033,Z995,Z995⟩,⟨(R (R Z1789 u33 33) u51 51),Z5731,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6660 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z267,Z3855,(R Z7620 u116 116),Z267⟩,⟨Z1167,Z5202,Z1167,Z1167⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨Z2865,(R Z6823 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z403,Z4808,(R Z7821 u116 116),Z403⟩,⟨(R u89 Z1343 89),Z5368,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u98 Z2170 98),Z6100,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3099 u116 116),(R Z6965 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4938,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u32 Z1534 32),Z5551,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3323,(R Z7146 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R Z7506 u116 116),Z156⟩,⟨(R Z1041 u116 116),Z5063,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1828,Z5771,Z1828,Z1828⟩,⟨Z2646,Z6722,Z2646,Z2646⟩⟩,⟨⟨(R Z299 u66 66),Z3875,Z7664,(R Z299 u66 66)⟩,⟨Z1196,Z5250,Z1196,Z1196⟩,⟨Z2026,Z5974,Z2026,Z2026⟩,⟨(R u50 Z2957 50),Z6861,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z481,Z4848,Z481,Z481⟩,⟨(R u89 Z1397 89),Z5391,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u11 Z2208 11),Z6154,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3147,Z7008,Z3147,Z3147⟩⟩,⟨⟨(R u11 Z742 11),Z4957,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨(R u32 Z1577 32),Z5582,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2386 112),Z6458,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,Z7202,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z186,Z3699,Z7544,Z186⟩,⟨Z1095,Z5092,Z1095,Z1095⟩,⟨(R (R Z1896 u33 33) u53 53),Z5815,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 Z2780 118),Z6745,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z330,Z4742,(R Z7770 u116 116),Z330⟩,⟨(R u96 Z1235 96),Z5317,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z6016,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2997 u114 114),Z6884,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u11 Z522 11),Z4903,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1446 96),Z5415,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),Z6202,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3207,Z7033,Z3207,Z3207⟩⟩,⟨⟨(R u50 Z899 50),Z4979,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u32 Z1627 32),Z5662,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2431 112),Z6572,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3428,Z7225,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,Z7270,(R u1 Z37 1)⟩,⟨Z971,Z5015,Z971,Z971⟩,⟨(R u96 Z1658 96),Z5707,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),Z6624,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z233 65),Z3824,(R Z7572 u116 116),(R u65 Z233 65)⟩,⟨(R u118 Z1141 118),Z5178,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5857,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2831,Z6804,Z2831,Z2831⟩⟩,⟨⟨Z359,Z4776,Z7800,Z359⟩,⟨(R Z1328 u25 25),Z5353,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6072,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3048,Z6947,Z3048,Z3048⟩⟩,⟨⟨(R u77 Z647 77),Z4926,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u89 Z1510 89),Z5526,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u77 Z2328 77),Z6372,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7095,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,Z7489,(R u65 Z115 65)⟩,⟨Z1016,Z5042,Z1016,Z1016⟩,⟨Z1798,Z5742,Z1798,Z1798⟩,⟨(R u113 Z2614 113),Z6692,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,Z3859,Z7630,Z277⟩,⟨Z1180,Z5207,Z1180,Z1180⟩,⟨Z2009,Z5879,Z2009,Z2009⟩,⟨(R Z2891 u116 116),Z6828,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4816,Z7830,(R u1 Z415 1)⟩,⟨Z1351,Z5372,Z1351,Z1351⟩,⟨(R u98 Z2177 98),Z6116,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3108,Z6970,Z3108,Z3108⟩⟩,⟨⟨(R Z692 u13 13),Z4942,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1548 96),Z5562,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),Z6420,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3328,(R Z7152 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3661,Z7511,Z161⟩,⟨(R (R Z1065 u17 17) u53 53),Z5068,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u98 Z1845 98),Z5779,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6727,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z310,Z3879,Z7669,Z310⟩,⟨Z1200,Z5277,Z1200,Z1200⟩,⟨(R u48 Z2032 48),Z5984,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u50 Z2964 50),Z6866,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z501,Z4870,Z501,Z501⟩,⟨(R Z1411 u75 75),Z5396,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2227,Z6162,Z2227,Z2227⟩,⟨Z3155,Z7013,Z3155,Z3155⟩⟩,⟨⟨(R Z775 u75 75),Z4966,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1582 32),Z5597,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,Z6466,Z2401,Z2401⟩,⟨Z3388,Z7208,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3706,Z7549,(R Z190 u66 66)⟩,⟨Z1103,Z5105,Z1103,Z1103⟩,⟨Z1911,Z5825,Z1911,Z1911⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6755,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z334,Z4751,Z7775,Z334⟩,⟨(R u96 Z1242 96),Z5330,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z6024,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3006,Z6893,Z3006,Z3006⟩⟩,⟨⟨(R u11 Z533 11),Z4907,(R u11 Z533 11),(R u11 Z533 11)⟩,⟨(R u96 Z1456 96),Z5430,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z6210 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3235,Z7045,Z3235,Z3235⟩⟩,⟨⟨Z920,Z4991,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5668,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2435 112),(R Z6580 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,Z7231,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3525,Z7275,(R u1 Z43 1)⟩,⟨(R Z983 u81 81),Z5019,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5713,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2484 112),Z6638,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z247,Z3828,Z7602,Z247⟩,⟨Z1154,Z5193,Z1154,Z1154⟩,⟨Z1978,Z5862,Z1978,Z1978⟩,⟨Z2835,Z6811,Z2835,Z2835⟩⟩,⟨⟨Z378,Z4790,(R Z7805 u116 116),Z378⟩,⟨(R u89 Z1335 89),Z5358,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2143,(R Z6080 u116 116),Z2143,Z2143⟩,⟨Z3054,(R Z6953 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R u77 Z654 77),Z4930,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1520 32),Z5538,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2334 77),(R Z6380 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7109,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7495 u116 116),(R u65 Z127 65)⟩,⟨Z1023,Z5050,Z1023,Z1023⟩,⟨Z1809,Z5748,Z1809,Z1809⟩,⟨(R Z2626 u116 116),Z6704,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z287,Z3863,(R Z7654 u116 116),Z287⟩,⟨Z1187,Z5223,Z1187,Z1187⟩,⟨Z2017,Z5938,Z2017,Z2017⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6852,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z470,Z4821,(R Z7839 u116 116),Z470⟩,⟨Z1369,Z5376,Z1369,Z1369⟩,⟨Z2185,Z6124,Z2185,Z2185⟩,⟨(R (R Z3126 u53 53) u57 57),Z6979,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z4946,Z697,Z697⟩,⟨(R u96 Z1558 96),Z5569,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z6428 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,Z7157,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z165,Z3670,Z7535,Z165⟩,⟨Z1071,Z5075,Z1071,Z1071⟩,⟨(R u98 Z1857 98),Z5784,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2719 113),Z6731,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z317,Z3885,(R Z7675 u116 116),Z317⟩,⟨(R u32 Z1212 32),Z5288,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z5998,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2982,(R Z6871 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4878,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1420 32),Z5405,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u75 75),Z6178,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3165,Z7018,Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4970,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1602 96),Z5616,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z6478,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7213,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3756,(R Z7554 u116 116),(R u1 Z195 1)⟩,⟨Z1124,Z5128,Z1124,Z1124⟩,⟨(R Z1922 u97 97),Z5830,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2796,Z6760,Z2796,Z2796⟩⟩,⟨⟨Z342,Z4759,Z7780,Z342⟩,⟨(R u89 Z1281 89),Z5336,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),Z6903,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4912,Z565,Z565⟩,⟨(R (R Z1487 u13 13) u25 25),Z5467,(R (R Z1487 u13 13) u25 25),(R (R Z1487 u13 13) u25 25)⟩,⟨(R u112 Z2275 112),Z6222,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3250,Z7050,Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4995,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z6594,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3454,Z7236,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7261,(R u1 Z8 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5001,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5694,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),Z6604,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,Z7563,(R u1 Z213 1)⟩,⟨(R u118 Z1131 118),Z5149,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u98 Z1951 98),Z5836,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6794,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z348,Z4768,Z7791,Z348⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5342,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6048,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3035,Z6910,Z3035,Z3035⟩⟩,⟨⟨Z606,Z4918,Z606,Z606⟩,⟨(R u77 Z1500 77),Z5494,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2286 112),Z6350,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3259,Z7087,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7281 u116 116),(R u1 Z92 1)⟩,⟨Z989,Z5029,Z989,Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z5727,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z6648,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z262,Z3852,Z7614,Z262⟩,⟨Z1163,Z5198,Z1163,Z1163⟩,⟨Z1993,Z5867,Z1993,Z1993⟩,⟨Z2840,Z6820,Z2840,Z2840⟩⟩,⟨⟨Z385,Z4804,Z7816,Z385⟩,⟨(R u89 Z1340 89),Z5365,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2166,Z6094,Z2166,Z2166⟩,⟨Z3077,Z6959,Z3077,Z3077⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4935,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u32 Z1531 32),Z5547,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2340 77),Z6398,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3320,(R Z7139 u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z153,Z3651,Z7503,Z153⟩,⟨(R Z1038 u116 116),Z5057,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1815 u97 97),Z5765,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2643 50),Z6717,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨(R Z295 u66 66),Z3872,Z7660,(R Z295 u66 66)⟩,⟨Z1192,Z5231,Z1192,Z1192⟩,⟨Z2023,Z5960,Z2023,Z2023⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6857 u116 116),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z476,Z4841,Z476,Z476⟩,⟨(R u89 Z1388 89),Z5381,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2203,Z6142,Z2203,Z2203⟩,⟨Z3143,Z7005,Z3143,Z3143⟩⟩,⟨⟨Z723,Z4951,Z723,Z723⟩,⟨(R u32 Z1573 32),Z5576,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z6444,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3353,Z7167,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z176,Z3680,(R Z7540 u116 116),Z176⟩,⟨(R Z1091 u81 81),Z5085,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5795,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u118 Z2770 118),Z6741,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z326,Z4737,Z7686,Z326⟩,⟨(R u32 Z1221 32),Z5309,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),(R Z6006 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2993 u114 114),Z6881,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u11 Z516 11),Z4893,(R u11 Z516 11),(R u11 Z516 11)⟩,⟨(R u96 Z1440 96),Z5412,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨(R u118 Z3189 118),(R Z7024 u116 116),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4976,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1607 96),Z5644,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2428 112),Z6490,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3424,(R Z7221 u116 116),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7265,(R u65 Z24 65)⟩,⟨Z968,Z5012,Z968,Z968⟩,⟨(R u96 Z1655 96),Z5702,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z6616,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3821,Z7569,(R u65 Z227 65)⟩,⟨Z1138,Z5164,Z1138,Z1138⟩,⟨(R u118 Z1960 118),Z5852,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2820,(R Z6800 u116 116),Z2820,Z2820⟩⟩,⟨⟨Z352,Z4773,Z7796,Z352⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,⟨Z2121,Z6066,Z2121,Z2121⟩,⟨Z3045,Z6915,Z3045,Z3045⟩⟩,⟨⟨(R Z616 u75 75),Z4923,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u89 Z1505 89),Z5514,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2317 u13 13),Z6367,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3264,Z7092,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3613,Z7290,(R u11 (R u1 Z102 1) 11)⟩,⟨Z997,Z5034,Z997,Z997⟩,⟨(R (R Z1791 u33 33) u51 51),Z5738,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6664 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z270,Z3856,(R Z7621 u116 116),Z270⟩,⟨Z1175,Z5203,Z1175,Z1175⟩,⟨Z2004,Z5871,Z2004,Z2004⟩,⟨(R Z2866 u54 54),Z6825,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z404,Z4810,(R Z7822 u116 116),Z404⟩,⟨Z1347,Z5369,Z1347,Z1347⟩,⟨(R u98 Z2171 98),Z6102,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3103 u116 116),Z6967,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4939,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u32 Z1535 32),Z5558,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6414,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3325,Z7148,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z158,Z3656,Z7508,Z158⟩,⟨Z1042,Z5064,Z1042,Z1042⟩,⟨(R Z1839 u34 34),Z5775,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2647,Z6723,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3876,Z7665,Z300⟩,⟨Z1197,Z5252,Z1197,Z1197⟩,⟨Z2027,Z5978,Z2027,Z2027⟩,⟨Z2958,Z6862,Z2958,Z2958⟩⟩,⟨⟨Z483,Z4860,Z483,Z483⟩,⟨(R u89 Z1399 89),Z5393,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u11 Z2209 11),Z6156,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3150,Z7009,Z3150,Z3150⟩⟩,⟨⟨(R Z748 u13 13),Z4958,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u32 Z1579 32),Z5583,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z6460,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,Z7203,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z187,Z3701,Z7545,Z187⟩,⟨Z1098,Z5094,Z1098,Z1098⟩,⟨(R (R Z1897 u33 33) u53 53),Z5816,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6750,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z331,Z4743,Z7772,Z331⟩,⟨(R u96 Z1236 96),Z5319,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z6018,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2998 u114 114),Z6887,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u11 Z524 11),Z4904,(R u11 Z524 11),(R u11 Z524 11)⟩,⟨(R u96 Z1450 96),Z5416,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z6204,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,Z7035,Z3211,Z3211⟩⟩,⟨⟨(R u50 Z902 50),Z4981,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1632 32),Z5665,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),Z6574,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,Z7226,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,Z7271,(R u1 Z38 1)⟩,⟨Z972,Z5016,Z972,Z972⟩,⟨(R u98 Z1749 98),Z5710,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2481 112),Z6628,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z3825,Z7575,(R u77 (R u65 Z237 65) 77)⟩,⟨Z1142,Z5189,Z1142,Z1142⟩,⟨(R u98 Z1968 98),Z5859,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2832,Z6805,Z2832,Z2832⟩⟩,⟨⟨Z360,Z4778,Z7801,Z360⟩,⟨(R Z1330 u25 25),Z5355,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6074,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3049,Z6950,Z3049,Z3049⟩⟩,⟨⟨(R u77 Z648 77),Z4927,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u89 (R u77 Z1511 77) 89),Z5529,(R u89 (R u77 Z1511 77) 89),(R u89 (R u77 Z1511 77) 89)⟩,⟨Z2329,Z6374,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7099,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7492,(R u65 Z117 65)⟩,⟨Z1017,Z5044,Z1017,Z1017⟩,⟨Z1799,Z5743,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6694,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z3860,Z7631,Z281⟩,⟨Z1181,Z5213,Z1181,Z1181⟩,⟨Z2014,Z5907,Z2014,Z2014⟩,⟨(R u113 Z2921 113),Z6848,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4817,Z7831,(R u11 (R u1 Z421 1) 11)⟩,⟨Z1353,Z5373,Z1353,Z1353⟩,⟨(R u98 Z2179 98),Z6118,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3109,Z6973,Z3109,Z3109⟩⟩,⟨⟨(R Z693 u13 13),Z4943,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1549 96),Z5563,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),Z6422,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3331,Z7154,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z162,Z3663,Z7531,Z162⟩,⟨(R (R Z1067 u17 17) u53 53),Z5072,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u98 Z1846 98),Z5780,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6728,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z314,Z3880,Z7670,Z314⟩,⟨(R u32 Z1206 32),Z5279,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5994,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2966 50),Z6867,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z504,Z4873,Z504,Z504⟩,⟨Z1413,Z5397,Z1413,Z1413⟩,⟨Z2229,Z6164,Z2229,Z2229⟩,⟨Z3156,Z7014,Z3156,Z3156⟩⟩,⟨⟨Z777,Z4967,Z777,Z777⟩,⟨(R u96 Z1599 96),Z5610,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6468,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,(R Z7209 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3708,Z7550,(R Z191 u66 66)⟩,⟨Z1116,Z5106,Z1116,Z1116⟩,⟨(R Z1918 u97 97),Z5826,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6756,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z335,Z4753,(R Z7776 u116 116),Z335⟩,⟨(R u96 Z1244 96),Z5332,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z6026,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3009,Z6894,Z3009,Z3009⟩⟩,⟨⟨(R u11 Z534 11),Z4909,(R u11 Z534 11),(R u11 Z534 11)⟩,⟨(R u96 Z1457 96),Z5453,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R Z6212 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3236,Z7046,Z3236,Z3236⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4992,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5669,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2436 112),Z6586,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R Z7232 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3528,Z7276,Z88⟩,⟨(R Z984 u81 81),Z5020,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5714,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2485 112),Z6640,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z258,Z3829,(R Z7606 u116 116),Z258⟩,⟨Z1159,Z5194,Z1159,Z1159⟩,⟨Z1981,Z5863,Z1981,Z1981⟩,⟨Z2836,(R Z6812 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z379,Z4793,(R Z7806 u116 116),Z379⟩,⟨(R u89 Z1336 89),Z5359,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2146,Z6086,Z2146,Z2146⟩,⟨Z3061,Z6955,Z3061,Z3061⟩⟩,⟨⟨(R u77 Z658 77),Z4931,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1521 32),Z5541,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,Z6388,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7110,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7497,(R u65 Z130 65)⟩,⟨Z1027,Z5052,Z1027,Z1027⟩,⟨Z1810,Z5749,Z1810,Z1810⟩,⟨(R u50 Z2639 50),Z6708,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z288,Z3866,Z7656,Z288⟩,⟨Z1188,Z5225,Z1188,Z1188⟩,⟨Z2018,Z5942,Z2018,Z2018⟩,⟨(R u113 Z2930 113),Z6853,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z471,Z4822,(R Z7840 u116 116),Z471⟩,⟨(R u11 Z1370 11),Z5377,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨(R (R Z3130 u53 53) u57 57),Z6980,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z702 77),Z4947,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1559 96),Z5570,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),Z6434,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3339,(R Z7159 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z172,Z3671,Z7536,Z172⟩,⟨Z1082,Z5076,Z1082,Z1082⟩,⟨(R u98 Z1859 98),Z5785,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2720 113),Z6734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z319,Z4733,(R Z7676 u116 116),Z319⟩,⟨(R u32 Z1215 32),Z5289,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5999,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2984,(R Z6872 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4880,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1426 32),Z5406,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2238 u75 75),Z6180,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3177,Z7019,Z3177,Z3177⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4971,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1603 96),Z5624,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2407 48),Z6480,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,Z7214,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R Z7555 u116 116),(R u1 Z200 1)⟩,⟨(R u118 Z1125 118),Z5132,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1923 u97 97),Z5831,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2797,Z6761,Z2797,Z2797⟩⟩,⟨⟨Z344,Z4760,(R Z7783 u116 116),Z344⟩,⟨(R u89 Z1284 89),Z5337,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2084,Z6034,Z2084,Z2084⟩,⟨(R (R Z3025 u51 51) u57 57),Z6904,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u11 Z567 11),Z4913,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R (R Z1489 u13 13) u25 25),Z5470,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2279 112),Z6224,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3252,Z7051,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4996,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2463 48),Z6596,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3455,Z7237,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40821 ok40821)
