import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s29625 : Store4 := (node (node (node (node (node (node (lf 319503) (lf 7822230214356251344912) (lf 319503) (lf 319503)) (node (lf 12819292327) (lf 8043744299713359953998) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 108856617779212) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 9002956955159259398182) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416393365) (lf 9150422815860589019164) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 141300398063630) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 891820483057057806) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 1126015363751493706) (lf 1056893) (lf 1056893))) (node (node (lf 1384489) (lf 9298275992726942973982) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 1157522971909570598) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449384) (lf 1044916484390338580) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3309875)) (node (node (lf 16174686353) (lf 9372062981116543303732) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 1098993768604794962) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 1099005860212703258) (lf 16577896691) (lf 16577896691)) (lf 3211631))) (node (node (node (lf 1207006483456327693) (lf 7600770210677578252312) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416622745) (lf 9150566962934502342742) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 891794094777597966) (lf 16711885001) (lf 16711885001)) (node (lf 13946306041455445885018) (lf 9076689894855773044786) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 85837127663781805736230924) (lf 6862945487022662680606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 141304022384654) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056857) (lf 127550328750094) (lf 1056857) (lf 1056857)) (lf 3514795)) (node (node (lf 15637749925) (lf 9372026945722454507560) (lf 15637749925) (lf 15637749925)) (node (lf 1486246157188956235) (lf 891810593559330866) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8389484621) (lf 1107975676205760538) (lf 8389484621) (lf 8389484621)) (lf 3227973)) (node (node (lf 64324987412501) (lf 9372062982216054931510) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055538446547) (lf 1157562559697469558) (lf 133055538446547) (lf 133055538446547)) (node (lf 1675407239156768820) (lf 801730898591891492) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3309943))) (node (node (node (lf 14027202705) (lf 7379409283991684235292) (lf 14027202705) (lf 14027202705)) (node (lf 16845873339) (lf 10805583886) (lf 16845873339) (lf 16845873339)) (node (lf 138003542139091) (lf 135247849275406) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 9076689904751377694788) (lf 2072701) (lf 2072701))) (node (node (lf 270367) (lf 8855247890182446678046) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 91262015512602) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 1126035154961088526) (lf 1712289) (lf 1712289)) (lf 3408153)) (node (node (lf 4094009381) (lf 8855364991469339918380) (lf 4094009381) (lf 4094009381)) (node (lf 14765629636) (lf 945863684692525124) (lf 14765629636) (lf 14765629636)) (node (lf 69826438094895) (lf 1044932977064558618) (lf 69826438094895) (lf 69826438094895)) (lf 3162451)) (node (node (lf 134702591025301) (lf 9298140900131284402234) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206611) (lf 891794094777597964) (lf 134705007206611) (lf 134705007206611)) (node (lf 134705544077493) (lf 1107975676206071844) (lf 134705544077493) (lf 134705544077493)) (lf 3473789))) (node (node (node (lf 12282224793) (lf 7527055294175667142684) (lf 12282224793) (lf 12282224793)) (node (lf 12685107357) (lf 115459526115340) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 91264431472654) (lf 14832853205) (lf 14832853205)) (node (lf 69827243728959) (lf 1071965570347909190) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 125906229469349) (lf 8043681222930297585694) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 130852689133594) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 7305658332095684329492) (lf 66528037642281) (lf 66528037642281)) (lf 3178789)) (node (node (lf 131404458746023) (lf 8855364992568851546158) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783577295) (lf 1157560357452955718) (lf 130856783577295) (lf 130856783577295)) (node (lf 1080995317913600174) (lf 1071965570347876378) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3539297)) (node (node (lf 65425170161715) (lf 9298086866831360507980) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426781003847) (lf 882796790993436684) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672215) (lf 9002893904764476096550) (lf 140204444672215) (lf 140204444672215)) (lf 8043483056850111528976)))) (node (node (node (node (lf 13490135185) (lf 8043699229632225706000) (lf 13490135185) (lf 13490135185)) (node (lf 3825655833) (lf 9371909873022863589454) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1107994367903711244) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456441) (lf 9224416963235979001894) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50031738740763) (lf 8043699236229295472668) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 17247584270) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 1071964470836232206) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 1108019656671526986) (lf 2105597) (lf 2105597))) (node (node (lf 97318121824421) (lf 7600959370658021179432) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 1157533967026012198) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 1125981278890967060) (lf 1925227) (lf 1925227)) (lf 3359035)) (node (node (lf 168229171789875) (lf 8043618185729653817398) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948497) (lf 1157555961688080488) (lf 16174948497) (lf 16174948497)) (node (lf 16846348531) (lf 1108016358136594458) (lf 16846348531) (lf 16846348531)) (lf 3457393))) (node (node (node (lf 5301739535) (lf 9297870665461944008728) (lf 5301739535) (lf 5301739535)) (node (lf 16711622809) (lf 9298276023513268551766) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978123) (lf 1107966880112607246) (lf 67626206978123) (lf 67626206978123)) (node (lf 140204713140459) (lf 1071954575231631410) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 990895282853224596) (lf 6641611579735509680158) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1564833) (lf 738678859507204116) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 137447141359630) (lf 1827033) (lf 1827033)) (lf 3293453)) (node (node (lf 12550791341) (lf 8855220876281263800364) (lf 12550791341) (lf 12550791341)) (node (lf 44535388921869) (lf 945853789087875122) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533741) (lf 891803990382395418) (lf 8389533741) (lf 8389533741)) (lf 3211591)) (node (node (lf 93091568025198314593337380) (lf 9150503897146556252218) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995625029) (lf 91262015356940) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 7748515306650433257508) (lf 139104664576213) (lf 139104664576213)) (lf 3424633))) (node (node (node (lf 46731190542357) (lf 7895918118056491204636) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856947) (lf 141302814277665) (lf 16845856947) (lf 16845856947)) (node (lf 1126021967399051474) (lf 882795691481792526) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 8389615677) (lf 1071964470836281412) (lf 8389615677) (lf 8389615677))) (node (node (lf 1319071) (lf 8043600158137004769310) (lf 1319071) (lf 1319071)) (node (lf 178125984563269) (lf 141299189956634) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990885) (lf 882786895388688404) (lf 1990885) (lf 1990885)) (lf 3522841)) (node (node (lf 12684992677) (lf 9298140892434703007788) (lf 12684992677) (lf 12684992677)) (node (lf 52232104534087) (lf 1157559257807093828) (lf 52232104534087) (lf 52232104534087)) (node (lf 13503584176538449985582) (lf 1125997771565187098) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293523)) (node (node (lf 134702322458773) (lf 8855355999663247949896) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 97859890528268) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150688575524852891828) (lf 9224317882944665042980) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3383707))) (node (node (node (lf 12215107736) (lf 7527082315773431414812) (lf 12215107736) (lf 12215107736)) (node (lf 16980091061) (lf 134151224066060) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1098969576328445966) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747966) (lf 8560235114981610897478) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 125355869667493) (lf 8855364983772758523934) (lf 125355869667493) (lf 125355869667493)) (node (lf 1468220762757857351) (lf 135250735710234) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098088) (lf 9224119715764967358484) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309861)) (node (node (lf 3288702993) (lf 9372080992216517935150) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 141301337702474) (lf 5436465225) (lf 5436465225)) (node (lf 7584211025) (lf 115454224449562) (lf 7584211025) (lf 7584211025)) (lf 3260771)) (node (node (lf 101717107957927) (lf 9371900864724097204300) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 1044926379994693644) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 7748524314949199642662) (lf 140204310192311) (lf 140204310192311)) (lf 6862900443329807499280)))) (node (node (node (node (lf 13423018128) (lf 8043708236831480463376) (lf 13423018128) (lf 13423018128)) (node (lf 3825541145) (lf 9150666037728258162766) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 130849266286604) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812229816) (lf 7305793456577180106802) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 141301337702414) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 108856617779214) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 9076870056433054236754) (lf 3219847) (lf 3219847))) (node (node (lf 11879653543) (lf 9298077839840896450600) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1157540564095877158) (lf 14564270277) (lf 14564270277)) (node (lf 8255299691) (lf 801730896981164058) (lf 8255299691) (lf 8255299691)) (lf 3375425)) (node (node (lf 102266796671155) (lf 9371873831031705026614) (lf 102266796671155) (lf 102266796671155)) (node (lf 185823237144659) (lf 1157562558757945448) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846315699) (lf 1126035154961088538) (lf 16846315699) (lf 16846315699)) (lf 3178869))) (node (node (node (lf 5301854223) (lf 9150539907251877609496) (lf 5301854223) (lf 5301854223)) (node (lf 67624193450011) (lf 9372026973210245202010) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905947) (lf 97859890528270) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578791611) (lf 9002956961756329164850) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 34636696870927) (lf 8855220868584682405918) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 945844442366623764) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 1108000964973576206) (lf 1810649) (lf 1810649)) (lf 3490065)) (node (node (lf 15772115117) (lf 7527109346167288709164) (lf 15772115117) (lf 15772115117)) (node (lf 5167996941) (lf 1157555958064201778) (lf 5167996941) (lf 5167996941)) (node (lf 1639378441600843820) (lf 1071947978161569818) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3162443)) (node (node (lf 103915996995749) (lf 9298086856935755857978) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135158293) (lf 4966170636) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 8781541981979301953572) (lf 139104933028053) (lf 139104933028053)) (lf 3539321))) (node (node (node (lf 1243039678521868309) (lf 9297870667660967264284) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124061) (lf 10804740108) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 1044925280483049486) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 8560235113882099269700) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1351717) (lf 7600896314765679738910) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 4966326298) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1044916484389945364) (lf 15638241477) (lf 15638241477)) (lf 3326235)) (node (node (lf 11142328850567662002190) (lf 8043618181331607306286) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61028197556239) (lf 141300532330566) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 1044942872669356058) (lf 140203907735759) (lf 140203907735759)) (lf 3391835)) (node (node (lf 9002839869819446395028) (lf 9150512912042392404040) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 115454224056332) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511255) (lf 801731998103519270) (lf 69827109511255) (lf 69827109511255)) (lf 3506559))) (node (node (node (lf 14362787998) (lf 6863008536317934354460) (lf 14362787998) (lf 14362787998)) (node (lf 1564735) (lf 88520618311694) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 891810587452260366) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889967) (lf 9224317901636362715206) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 30239724216359) (lf 8043744273325080887326) (lf 30239724216359) (lf 30239724216359)) (node (lf 14362935495) (lf 882795697723179044) (lf 14362935495) (lf 14362935495)) (node (lf 136904835899593) (lf 7305793440084505690132) (lf 136904835899593) (lf 136904835899593)) (lf 3457321)) (node (node (lf 11879702697) (lf 7822338320538517733428) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 141303216980042) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 135247849668634) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211625)) (node (node (lf 135802102669479) (lf 9298140910026889052236) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 882803388063301644) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371592886) (lf 9224263840848648126502) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8855148803294062952464)))) (node (node (node (node (lf 24740957921293) (lf 6862891440528599253016) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639145) (lf 9372062995410194464846) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 738671705165299726) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 7748524321546269409330) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 9298140883638609985564) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 141303619682318) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 1098987168514752526) (lf 17114587295) (lf 17114587295)) (lf 3350935)) (node (node (lf 15637749927) (lf 9150512894450206359592) (lf 15637749927) (lf 15637749927)) (node (lf 50033081294923) (lf 1157560355305472038) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 945846087204503578) (lf 1958123) (lf 1958123)) (lf 3506497)) (node (node (lf 133053390700723) (lf 9150666024534118629430) (lf 133053390700723) (lf 133053390700723)) (node (lf 133605361361107) (lf 1157562559160598638) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867061) (lf 7748380198661611896868) (lf 68727597867061) (lf 68727597867061)) (lf 3162487))) (node (node (node (lf 10035389081661512728588) (lf 6420178592157042720796) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11585104751533025091610) (lf 9298276037806919712880) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 50033349713947) (lf 115454224056334) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 7748524331441874059332) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 86441664369572614550798350) (lf 7527082316872943042590) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 1157560354097512468) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 1099009158747635726) (lf 1777873) (lf 1777873)) (lf 3277077)) (node (node (lf 1925307) (lf 9150503889449974857772) (lf 1925307) (lf 1925307)) (node (lf 120960239378628) (lf 1157562555134066738) (lf 120960239378628) (lf 120960239378628)) (node (lf 69826572574827) (lf 882803388063301658) (lf 69826572574827) (lf 69826572574827)) (lf 3293515)) (node (node (lf 134702322573477) (lf 9298122885732774887482) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 135247849177100) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 945846087204814884) (lf 136905641074869) (lf 136905641074869)) (lf 3277179))) (node (node (node (lf 116558702772373) (lf 7527046286976412385308) (lf 116558702772373) (lf 116558702772373)) (node (lf 8389107757) (lf 107762944606220) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 1125990074983677966) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204125884) (lf 9224416979728653418564) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 160532187643941) (lf 8855274911780210950174) (lf 160532187643941) (lf 160532187643941)) (node (lf 125358017413317) (lf 115459526115354) (lf 125358017413317) (lf 125358017413317)) (node (lf 15369543845) (lf 6125057704176870785044) (lf 15369543845) (lf 15369543845)) (lf 3490077)) (node (node (lf 131403519221927) (lf 8855355985369596788782) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 1071965573770756166) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485231) (lf 1126007667169984538) (lf 140203773485231) (lf 140203773485231)) (lf 3440993)) (node (node (lf 31339772796967) (lf 9298239987019668127816) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 747687700647411724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684415537923154006) (lf 882796791396335654) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 6420169578360718196752))) (node (node (node (lf 10330573028833030774804) (lf 7822257242551085383708) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8523341883) (lf 141298384551950) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 1071954575231434766) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099197104318) (lf 9224471024023693590598) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100067236446375) (lf 9371927861033094037534) (lf 100067236446375) (lf 100067236446375)) (node (lf 12101532535098593321030) (lf 1098968479837356068) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136905372803241) (lf 8781541973183208931348) (lf 136905372803241) (lf 136905372803241)) (lf 3162419)) (node (node (lf 11879686289) (lf 9150548929844295155764) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 137449758998602) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731804368) (lf 1098993765584617498) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3244397)) (node (node (lf 135802505322675) (lf 9372026965513663807564) (lf 135802505322675) (lf 135802505322675)) (node (lf 14967038151) (lf 891820483057057804) (lf 14967038151) (lf 14967038151)) (node (lf 66528440393817) (lf 1098969576328740902) (lf 66528440393817) (lf 66528440393817)) (lf 7600833256674315042832))))) (node (node (node (node (node (lf 581647) (lf 7527109330774125920272) (lf 581647) (lf 581647)) (node (lf 16577454263) (lf 8855401038958056620110) (lf 16577454263) (lf 16577454263)) (node (lf 5973401673) (lf 945864778902454284) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955257345633878072) (lf 9224317884044176670758) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 32437673631771) (lf 9297996768450533867548) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 108862456250382) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 107757106135054) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 1126027458379579466) (lf 1056889) (lf 1056889))) (node (node (lf 57727112241189) (lf 9372080983420424912926) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512069) (lf 891803990382395425) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 1071938082557214740) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3326259)) (node (node (lf 1466419) (lf 7379535399074901999670) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1157559258746617938) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 1108013059601661978) (lf 16846332147) (lf 16846332147)) (lf 3244399))) (node (node (node (lf 1207006484530069517) (lf 8043492068447412797464) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16711622837) (lf 9298140915524447191126) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 81368826675214) (lf 16711884953) (lf 16711884953)) (node (lf 13946297033705294348346) (lf 9224263847445717893170) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 121508719730837) (lf 8043537107742221467678) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564861) (lf 81366075260948) (lf 1564861) (lf 1564861)) (node (lf 729121) (lf 130849266286606) (lf 729121) (lf 729121)) (lf 3547567)) (node (node (lf 15637815465) (lf 9298275998224501112872) (lf 15637815465) (lf 15637815465)) (node (lf 1486246157188972619) (lf 1157533967831318578) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 8389484589) (lf 1125990074983677978) (lf 8389484589) (lf 8389484589)) (lf 3260741)) (node (node (lf 33538661720085) (lf 9372080996614564446262) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 81365202747404) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 7748434241857140441124) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3342711))) (node (node (node (lf 114361021759633) (lf 7526983236581629083676) (lf 114361021759633) (lf 114361021759633)) (node (lf 12819325107) (lf 88520619204628) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356819) (lf 137447140966414) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389615733) (lf 9224263857341322543172) (lf 8389615733) (lf 8389615733))) (node (node (lf 270365) (lf 9150395795362336374814) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 91270269943834) (lf 1613893) (lf 1613893)) (node (lf 9445732885817342951584) (lf 738671705165348884) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424537)) (node (node (lf 3020201997) (lf 9371873825534146887724) (lf 3020201997) (lf 3020201997)) (node (lf 120960239378628) (lf 1157552660737228868) (lf 120960239378628) (lf 120960239378628)) (node (lf 13503584177088541573198) (lf 1071954575231434778) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3195219)) (node (node (lf 103915996881045) (lf 9371927876426256826426) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 81368826675212) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 1125990074983989284) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3506557))) (node (node (node (lf 14429708441) (lf 7600842270470639566876) (lf 14429708441) (lf 14429708441)) (node (lf 16980091067) (lf 141301337702412) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 945847186716147726) (lf 14832853197) (lf 14832853197)) (node (lf 69827243663455) (lf 1098987168514785350) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 125906229502117) (lf 7600977379558972555294) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302198343) (lf 141303216979994) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 747678906970325012) (lf 62129453998121) (lf 62129453998121)) (lf 3195173)) (node (node (lf 1071961176731410598) (lf 9150512897748741242926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071978771065200838) (lf 1126008769299300422) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1144045712696787118) (lf 1098987168514752538) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3162467)) (node (node (lf 65424633258023) (lf 9371873843126332932172) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822150) (lf 891803990382395404) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204444672183) (lf 9076680881059448520742) (lf 140204444672183) (lf 140204444672183)) (lf 6346391609265000529936)))) (node (node (node (node (lf 13490266257) (lf 9150503874056812068880) (lf 13490266257) (lf 13490266257)) (node (lf 8120639543) (lf 8855419053356566134862) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 1126008766681628684) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238713) (lf 9224443984833743274022) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1270064574955225115) (lf 9298077833243826683932) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325179) (lf 115454224113678) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 1098986069003108366) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 1126034055449444426) (lf 2105593) (lf 2105593))) (node (node (lf 101716168335525) (lf 9371846801737359360040) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 91270270238758) (lf 15638012103) (lf 15638012103)) (node (lf 909419) (lf 9224317874148572020756) (lf 909419) (lf 909419)) (lf 3506491)) (node (node (lf 168229171806259) (lf 9371864823832450269238) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 1157559260223012968) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1126030756914511898) (lf 16577880275) (lf 16577880275)) (lf 3482023))) (node (node (node (lf 25840603766799) (lf 8043618169236979400728) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 9372062999808240975958) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 1125981278890524686) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204713140443) (lf 1098976173398507570) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 120958896832669) (lf 6862972508620426952734) (lf 120958896832669) (lf 120958896832669)) (node (lf 2105535) (lf 882794047583322132) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 1044950569250865166) (lf 1827025) (lf 1827025)) (lf 3326221)) (node (node (lf 1433773) (lf 9297942734051098345516) (lf 1433773) (lf 1433773)) (node (lf 5167996997) (lf 1157540564901183538) (lf 5167996997) (lf 5167996997)) (node (lf 7583932461) (lf 91264431472666) (lf 7583932461) (lf 7583932461)) (lf 3293511)) (node (node (lf 93091568025198314593222676) (lf 9298077849736501100602) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327672045651) (lf 97859890429964) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576181) (lf 891802891139465252) (lf 139104664576181) (lf 139104664576181)) (lf 3449251))) (node (node (node (lf 46732801155093) (lf 8043492070646436053020) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004373065261234) (lf 141303619682337) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453853442267) (lf 891802890870751246) (lf 137453853442267) (lf 137453853442267)) (node (lf 8389566557) (lf 1098986069003157572) (lf 8389566557) (lf 8389566557))) (node (node (lf 1319069) (lf 9297978755151535980574) (lf 1319069) (lf 1319069)) (node (lf 178126521434181) (lf 107762944606234) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990891) (lf 891794094777647124) (lf 1990891) (lf 1990891)) (lf 3244315)) (node (node (lf 103365905588388) (lf 9372026947921477763116) (lf 103365905588388) (lf 103365905588388)) (node (lf 61028197556295) (lf 1157560357318737988) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735787) (lf 891820483057057818) (lf 140203907735787) (lf 140203907735787)) (lf 3342675)) (node (node (lf 6936804533563976614036) (lf 9150503904843137646664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 107756703137804) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 9224443983734231646244) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3408255))) (node (node (node (lf 14362591384) (lf 7600869292068403839004) (lf 14362591384) (lf 14362591384)) (node (lf 12684992669) (lf 141303619682316) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 1107976775717404686) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 8781596043866528170054) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125356406538405) (lf 9150512888952648220702) (lf 125356406538405) (lf 125356406538405)) (node (lf 118211393167559) (lf 141303753916442) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621357445551554600) (lf 7305712375291212873748) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3326245)) (node (node (lf 3288670225) (lf 7527109350565335220276) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 127554154201162) (lf 7583965263) (lf 7583965263)) (node (lf 7584210993) (lf 127550328750106) (lf 7584210993) (lf 7584210993)) (lf 3309923)) (node (node (lf 12416639155) (lf 8855401037858544992332) (lf 12416639155) (lf 12416639155)) (node (lf 14564384967) (lf 1071947978161569804) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371822294) (lf 8781541983078813581350) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7526983229984559317008)))) (node (node (node (node (lf 13423149200) (lf 9372026932528314974224) (lf 13423149200) (lf 13423149200)) (node (lf 8120639529) (lf 9298239990318203011150) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1071972167417741324) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302006923448) (lf 882803388466102322) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 15944730714125) (lf 8043744272225569259548) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 141302814277646) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 945864778902454286) (lf 14967038111) (lf 14967038111)) (node (lf 3252619) (lf 9224444009022999085138) (lf 3252619) (lf 3252619))) (node (node (lf 128104984289447) (lf 9371864816135868874792) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012101) (lf 1157552658723962918) (lf 15638012101) (lf 15638012101)) (node (lf 7449960523) (lf 882795691481792538) (lf 7449960523) (lf 7449960523)) (lf 3408193)) (node (node (lf 1089973376620331187) (lf 9150539923744552026166) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 185823505580115) (lf 1157559260625666158) (lf 185823505580115) (lf 185823505580115)) (node (lf 16309182643) (lf 7231871364596804927524) (lf 16309182643) (lf 16309182643)) (lf 3277173))) (node (node (node (lf 43433863667727) (lf 9372026936926361485336) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949019) (lf 9298276025712291807322) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 107756703137806) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578660539) (lf 9224317890641246437426) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52228882915343) (lf 9150368773764572102686) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105533) (lf 1157552657516003348) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 1126015363751493646) (lf 1810641) (lf 1810641)) (lf 3522833)) (node (node (lf 1925293) (lf 8043618180232095678508) (lf 1925293) (lf 1925293)) (node (lf 5436448837) (lf 1157559256599134258) (lf 5436448837) (lf 5436448837)) (node (lf 1639371844128178220) (lf 1098969576328445978) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3195211)) (node (node (lf 103915996995733) (lf 9371873833230728282170) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 115454223958028) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028021) (lf 9002902910864219226148) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))) (node (node (node (lf 1243039680132481045) (lf 9371657643955939688476) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 17247191052) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 1071946878649925646) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 8781596042767016542276) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 29140078370853) (lf 7822257243650597011486) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 10805133338) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 1098959680723697684) (lf 15638241445) (lf 15638241445)) (lf 3375389)) (node (node (lf 91277957943850287122137102) (lf 9297996778346138517550) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 945864784204152902) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 1071964470836232218) (lf 140203907735727) (lf 140203907735727)) (lf 3318163)) (node (node (lf 9002857884217955877012) (lf 9298086864632337252424) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 127550328356876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511223) (lf 7748434242956652068902) (lf 69827109511223) (lf 69827109511223)) (lf 3539327))) (node (node (node (lf 1253401) (lf 8043600157037493141532) (lf 1253401) (lf 1253401)) (node (lf 4228341815) (lf 10804740110) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 97861501337614) (lf 6376087639) (lf 6376087639)) (node (lf 140204578824383) (lf 9003083073541012045894) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3691323431) (lf 8855419026968287068190) (lf 3691323431) (lf 3691323431)) (node (lf 14362984647) (lf 141298250629156) (lf 14362984647) (lf 14362984647)) (node (lf 136904835899561) (lf 882786895791685652) (lf 136904835899561) (lf 136904835899561)) (lf 3506473)) (node (node (lf 11879702673) (lf 8855355988668131672116) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 134151224066122) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074449) (lf 137447141359642) (lf 132507192074449) (lf 132507192074449)) (lf 3260777)) (node (node (lf 16577405111) (lf 9371927886321861476428) (lf 16577405111) (lf 16577405111)) (node (lf 14430134471) (lf 891810587452260364) (lf 14430134471) (lf 14430134471)) (node (lf 1144050111280234678) (lf 945847186716442662) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9150296708473952649232)))) (node (node (node (node (lf 42333143965709) (lf 8043483061248158040088) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639129) (lf 9298239993616737894484) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 747678904554258446) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 8560181060790966075442) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 9371927859933582409756) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 135250735710222) (lf 516145) (lf 516145)) (node (lf 778329) (lf 1107994367903711246) (lf 778329) (lf 778329)) (lf 3416479)) (node (node (lf 11879653541) (lf 9371909852132142661672) (lf 11879653541) (lf 11879653541)) (node (lf 12175328519692063703115) (lf 1125991177113255974) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2056427) (lf 1044925280483049498) (lf 2056427) (lf 2056427)) (lf 3522881)) (node (node (lf 1482805) (lf 9298239977124063477814) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 1157560360539963508) (lf 119861130461395) (lf 119861130461395)) (node (lf 66528305913909) (lf 9002758795676143108132) (lf 66528305913909) (lf 66528305913909)) (lf 3211639))) (node (node (node (lf 82209907429036952849072140) (lf 6641539521041959993372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11585104750433446281242) (lf 9372063014101892137072) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 67626072694811) (lf 127550328356878) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 8560181070686570725444) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10551960982613844549646) (lf 7600869293167915466782) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 90162369667098) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 1126030756914511886) (lf 2105561) (lf 2105561)) (lf 3293461)) (node (node (lf 128655344124076) (lf 9298077842039919706156) (lf 128655344124076) (lf 128655344124076)) (node (lf 120960239378628) (lf 1157533969039278148) (lf 120960239378628) (lf 120960239378628)) (node (lf 69826572574799) (lf 891810587452260378) (lf 69826572574799) (lf 69826572574799)) (lf 3342667)) (node (node (lf 134702322573461) (lf 9371909862027747311674) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771155) (lf 137447140868108) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 1044925280483360804) (lf 139104664461525) (lf 139104664461525)) (lf 3309947))) (node (node (node (lf 116560313385109) (lf 8043555121041219354652) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107741) (lf 141300398063628) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 801731996492808206) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9224444001326417690692) (lf 2089087) (lf 2089087))) (node (node (lf 160532187676709) (lf 9150422816960100646942) (lf 160532187676709) (lf 160532187676709)) (node (lf 125358554284229) (lf 141301337702426) (lf 125358554284229) (lf 125358554284229)) (node (lf 1099005867796758692) (lf 7305649324896429572116) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359007)) (node (node (lf 12819226791) (lf 9371864819434403758126) (lf 12819226791) (lf 12819226791)) (node (lf 1071978771065200838) (lf 1157555959406379078) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203773255855) (lf 108856617779226) (lf 140203773255855) (lf 140203773255855)) (lf 3473761)) (node (node (lf 65424767508531) (lf 9372026963314640552008) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 891802890870751244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684415537923153974) (lf 7748515307749944885286) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6862891436130552741904))) (node (node (node (lf 1253525) (lf 7896044218846057807900) (lf 1253525) (lf 1253525)) (node (lf 4228309023) (lf 97867339808782) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1098976173398310926) (lf 6376054863) (lf 6376054863)) (node (lf 9445881518900173848766) (lf 1071972167417741386) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11678318759) (lf 9150666011339979096094) (lf 11678318759) (lf 11678318759)) (node (lf 12101532535098593321028) (lf 1125990077601628196) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789159081) (lf 9002902902068126203924) (lf 132506789159081) (lf 132506789159081)) (lf 3195187)) (node (node (lf 16174686381) (lf 8855419039062914973748) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 141304022384714) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731607728) (lf 1108000964973576218) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3309933)) (node (node (lf 12282388647) (lf 9298276018015710412876) (lf 12282388647) (lf 12282388647)) (node (lf 16577650887) (lf 107757106135052) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393785) (lf 1107976775717699622) (lf 66528440393785) (lf 66528440393785)) (lf 7527055287578597376016))))) (node (node (node (node (node (lf 581671) (lf 8043618164838932889616) (lf 581671) (lf 581671)) (node (lf 16577388711) (lf 9150548944137946316878) (lf 16577388711) (lf 16577388711)) (node (lf 8120901719) (lf 1071965570347876364) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554793) (lf 8781695105466144456742) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 50029859676187) (lf 9371783744745506291740) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 141300532297742) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 945863679390810126) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 1099009158747635786) (lf 1056881) (lf 1056881))) (node (node (lf 57727649128485) (lf 7527109343968265453608) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399367) (lf 891803996489564198) (lf 14027399367) (lf 14027399367)) (node (lf 1117020815994978472) (lf 1098959680724090900) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3391797)) (node (node (lf 32439284441139) (lf 7527109351664846848054) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 1157560358258262098) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 1126027458379579418) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 1207006484530167821) (lf 8855148807692109463576) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416524441) (lf 9371927891819419615318) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 945837291111350286) (lf 1794139) (lf 1794139)) (node (lf 13946306040904549089338) (lf 945853783786209330) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 103364831715476) (lf 6862963501421172195358) (lf 103364831715476) (lf 103364831715476)) (node (lf 1564857) (lf 88520618360852) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 134148203823118) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178765)) (node (node (lf 15637881001) (lf 7527055302971760164908) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 97867340005426) (lf 1679437) (lf 1679437)) (node (lf 7181279277) (lf 801731996492808218) (lf 7181279277) (lf 7181279277)) (lf 3293509)) (node (node (lf 64325524299797) (lf 8043681238323460374586) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972369477) (lf 1744945164) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407238955171892) (lf 7305793448880598712356) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3375481))) (node (node (node (lf 1220629) (lf 7600770212876601507868) (lf 1220629) (lf 1220629)) (node (lf 138001528610995) (lf 10805583898) (lf 138001528610995) (lf 138001528610995)) (node (lf 1126021967399051474) (lf 747687700647411726) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732084797) (lf 945863679390859332) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270361) (lf 9297969747952281223198) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 141298384551962) (lf 46734412161093) (lf 46734412161093)) (node (lf 2900074) (lf 747678904554307604) (lf 2900074) (lf 2900074)) (lf 3473689)) (node (node (lf 11068316686594672459788) (lf 8855419034664868462636) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 1157555959272161348) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573166) (lf 1098976173398310938) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3227987)) (node (node (lf 134702859460773) (lf 9372026955618059157562) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 90162369609740) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513076) (lf 8781596025174830497828) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3539325))) (node (node (node (lf 14429905049) (lf 8043564128240474112028) (lf 14429905049) (lf 14429905049)) (node (lf 12685058221) (lf 141302814277644) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 1044926379994693646) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227999) (lf 1107994367903744070) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 98967590600869) (lf 8043699237328807100446) (lf 98967590600869) (lf 98967590600869)) (node (lf 5839069255) (lf 134151224066074) (lf 5839069255) (lf 5839069255)) (node (lf 66527500509225) (lf 7748380189865518874644) (lf 66527500509225) (lf 66527500509225)) (lf 3227941)) (node (node (lf 3288719377) (lf 9298239972726016966702) (lf 3288719377) (lf 3288719377)) (node (lf 130856783569094) (lf 1157562556476244038) (lf 130856783569094) (lf 130856783569094)) (node (lf 1974385) (lf 1107994367903711258) (lf 1974385) (lf 1974385)) (lf 3195235)) (node (node (lf 65425170161703) (lf 8855392030659290234956) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 91264431472652) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775308983) (lf 9224254833649393369126) (lf 136905775308983) (lf 136905775308983)) (lf 6420178585559972954128)))) (node (node (node (node (lf 13490266265) (lf 9298077826646756917264) (lf 13490266265) (lf 13490266265)) (node (lf 3825639449) (lf 9298140911126400680014) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 115454224449548) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360920) (lf 9224471006431507546150) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1270064576834273307) (lf 9371864809538799108124) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819292335) (lf 115459526115342) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 1107993268392067086) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 1126035154961088586) (lf 2105585) (lf 2105585))) (node (node (lf 11342766245) (lf 8855355982071061905448) (lf 11342766245) (lf 11342766245)) (node (lf 128107132035269) (lf 141298384846886) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007723) (lf 9003056024455457079316) (lf 1007723) (lf 1007723)) (lf 3522875)) (node (node (lf 102816619602099) (lf 7896134305132256542774) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 1157560359734657128) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 1108019656671526938) (lf 16577880243) (lf 16577880243)) (lf 3506545))) (node (node (node (lf 43432789811215) (lf 9150503878454858579992) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624059232283) (lf 9150666044325327929434) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 90162369609742) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578857147) (lf 1107983372787466290) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 990895282853224596) (lf 7600842271570151194654) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1548473) (lf 891801246838079508) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 1071972167417741326) (lf 2105567) (lf 2105567)) (lf 3440913)) (node (node (lf 15772016813) (lf 9371729710346070769708) (lf 15772016813) (lf 15772016813)) (node (lf 42336231399437) (lf 1157552659529269298) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389238829) (lf 945847186716147738) (lf 8389238829) (lf 8389238829)) (lf 3424585)) (node (node (lf 101716973740197) (lf 9371864826031473524794) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 107756703039500) (lf 64327135158341) (lf 64327135158341)) (node (lf 134706483601589) (lf 7748524313849688014884) (lf 134706483601589) (lf 134706483601589)) (lf 3473785))) (node (node (node (lf 46732801187861) (lf 8855148809891132719132) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 137449759055994) (lf 4094124085) (lf 4094124085)) (node (lf 137453719216338) (lf 90164919828494) (lf 137453719216338) (lf 137453719216338)) (node (lf 8389566525) (lf 1107993268392116292) (lf 8389566525) (lf 8389566525))) (node (node (lf 1319065) (lf 7379535385880762466334) (lf 1319065) (lf 1319065)) (node (lf 178126521466949) (lf 108862456250394) (lf 178126521466949) (lf 178126521466949)) (node (lf 16242262244) (lf 81368826724372) (lf 16242262244) (lf 16242262244)) (lf 3277083)) (node (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1157562556342026308) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090831) (lf 107757106135066) (lf 132507192090831) (lf 132507192090831)) (lf 3391829)) (node (node (lf 9002857885867424759972) (lf 9371864833728054919240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330671253) (lf 108856348983308) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040562678857908) (lf 7231925408891845099558) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3441023))) (node (node (node (lf 14362787992) (lf 7822230220953321111580) (lf 14362787992) (lf 14362787992)) (node (lf 16980091053) (lf 137449758998540) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 1125991174495322126) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 9002956972751445442630) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125356406571173) (lf 9298086841542593069086) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661570236615) (lf 137449758998554) (lf 117661570236615) (lf 117661570236615)) (node (lf 1621361843598065704) (lf 801722102498869268) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3326247)) (node (node (lf 7583703057) (lf 8043618184630142189620) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 141302814277706) (lf 5436465169) (lf 5436465169)) (node (lf 7584161873) (lf 130849266286618) (lf 7584161873) (lf 7584161873)) (lf 3342691)) (node (node (lf 135802102669491) (lf 8855419052257054507084) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976631495) (lf 1098969576328445964) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371822262) (lf 9002902911963730853926) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7600770206279531741200)))) (node (node (node (node (lf 13423149208) (lf 9372080975723843518480) (lf 13423149208) (lf 13423149208)) (node (lf 8120639513) (lf 9372026966613175435342) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 1126015363751493644) (lf 14564384969) (lf 14564384969)) (node (lf 9445854496202495295672) (lf 7748515314347014651954) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 33537051025429) (lf 8855419025868775440412) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 141303216979982) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 1044943972181000206) (lf 17114587343) (lf 17114587343)) (node (lf 3285391) (lf 9224471030620763357266) (lf 3285391) (lf 3285391))) (node (node (lf 12416524455) (lf 7896134297435675148328) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1157555957258895398) (lf 15638077641) (lf 15638077641)) (node (lf 8255266891) (lf 891802890870751258) (lf 8255266891) (lf 8255266891)) (lf 3440961)) (node (node (lf 133053122248883) (lf 9371900852629469298742) (lf 133053122248883) (lf 133053122248883)) (node (lf 185823505596499) (lf 1157560360137310318) (lf 185823505596499) (lf 185823505596499)) (node (lf 2007157) (lf 7305658340891777351716) (lf 2007157) (lf 2007157)) (lf 3309941))) (node (node (node (lf 1187857) (lf 6198817663272125448220) (lf 1187857) (lf 1187857)) (node (lf 11584834534455804051482) (lf 9372063002007264231514) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 67626341195803) (lf 108856348983310) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134042) (lf 9003056040948131495986) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52231030431771) (lf 9297942726354516951070) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 1071945231933227028) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 1071984262045827086) (lf 2105565) (lf 2105565)) (lf 3178773)) (node (node (lf 1532079) (lf 7600977387255553949740) (lf 1532079) (lf 1532079)) (node (lf 6241755205) (lf 1107983375673507890) (lf 6241755205) (lf 6241755205)) (node (lf 1639378441197944876) (lf 1107976775717404698) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3244363)) (node (node (lf 134702859460787) (lf 8043735281518988918842) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135043605) (lf 127550328258572) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 9076689887159191650340) (lf 136905641205973) (lf 136905641205973)) (lf 3219847))) (node (node (node (lf 1243039680132513813) (lf 8043537106642709839900) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074909) (lf 97867339808780) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1098968476816801806) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606975676) (lf 9076743947946906239044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1315079681447624741) (lf 7896044219945569435678) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1026937276964864197) (lf 8657649690) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547845) (lf 1107966880112656404) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 11879702695) (lf 9371783754641110941742) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929432590) (lf 1157540566243360838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 1098986069003108378) (lf 132507191861423) (lf 132507191861423)) (lf 3375457)) (node (node (lf 9002857885867424645268) (lf 9371873840927309676616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 134148203429900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 66528440148023) (lf 9224173768856100552742) (lf 66528440148023) (lf 66528440148023)) (lf 8043465042451602014224))) (node (node (node (lf 10330573028833030774804) (lf 7527109337371195686940) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341807) (lf 90170758299662) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 945853783786012686) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106334) (lf 9224444002425929318470) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1324087980348211239) (lf 9150566932148176764958) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 945846092506480676) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 891794095046443028) (lf 128108474212521) (lf 128108474212521)) (lf 3391789)) (node (node (lf 16174686383) (lf 9150503893848021368884) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 141303619682378) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074417) (lf 1044950569250865178) (lf 132507192074417) (lf 132507192074417)) (lf 3309929)) (node (node (lf 105015642841255) (lf 9150666036628746534988) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577650899) (lf 97861501337612) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 1044926379994988582) (lf 2039929) (lf 2039929)) (lf 9297870661063897497616)))) (node (node (node (node (lf 42334217707533) (lf 6420178589958019465240) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622839) (lf 9372026969911710318676) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 801722100888010766) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 8781541989675883348018) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736280084) (lf 9372026939125384740892) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1056831) (lf 141303753916430) (lf 1056831) (lf 1056831)) (node (lf 778321) (lf 1126008766681628686) (lf 778321) (lf 778321)) (lf 3449251)) (node (node (lf 128104984289445) (lf 8855419032465845207080) (lf 128104984289445) (lf 128104984289445)) (node (lf 1486237360290627659) (lf 1157562554328760358) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8389533803) (lf 1071946878649925658) (lf 8389533803) (lf 8389533803)) (lf 3547567)) (node (node (lf 29140480991253) (lf 9372026953419035902006) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055269994707) (lf 1157562559563251828) (lf 133055269994707) (lf 133055269994707)) (node (lf 68727329169461) (lf 9224119724561060380708) (lf 68727329169461) (lf 68727329169461)) (lf 3252619))) (node (node (node (lf 10035389090458612408334) (lf 6715326497336932417564) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12685107379) (lf 9372081028500401651824) (lf 12685107379) (lf 12685107379)) (node (lf 67626072629275) (lf 130849265893390) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 8781541999571487998020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 122058542678175) (lf 7822230222052832739358) (lf 122058542678175) (lf 122058542678175)) (node (lf 2105521) (lf 90170758299674) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 1108019656671526926) (lf 1777825) (lf 1777825)) (lf 3326229)) (node (node (lf 1417261) (lf 9371864818334892130348) (lf 1417261) (lf 1417261)) (node (lf 13960323268) (lf 107762944655428) (lf 13960323268) (lf 13960323268)) (node (lf 69826572574767) (lf 97861501337626) (lf 69826572574767) (lf 69826572574767)) (lf 3457359)) (node (node (lf 101716973625493) (lf 8855419042361449857082) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 738671705165299724) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461493) (lf 1071946878650236964) (lf 139104664461493) (lf 139104664461493)) (lf 3391869))) (node (node (node (lf 116560313417877) (lf 6715398554930970476572) (lf 116560313417877) (lf 116560313417877)) (node (lf 12685107381) (lf 10805133324) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 882796790993436686) (lf 6241820701) (lf 6241820701)) (node (lf 69827243729007) (lf 945864778902487110) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 99517413531813) (lf 9297996769550045495326) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554316997) (lf 127554154201114) (lf 125358554316997) (lf 125358554316997)) (node (lf 1908841) (lf 738671707715567636) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 16040452263) (lf 7896134300734210031662) (lf 16040452263) (lf 16040452263)) (node (lf 122059751022790) (lf 1098987171535028294) (lf 122059751022790) (lf 122059751022790)) (node (lf 1144046262788374734) (lf 945864778902454298) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3490145)) (node (node (lf 65424767508519) (lf 9298276015816687157320) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 90164919828492) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684412239320891446) (lf 8560172046994641551398) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7526974222785304559632))) (node (node (node (lf 1515673) (lf 8043618171436002656284) (lf 1515673) (lf 1515673)) (node (lf 8523341879) (lf 141299189956622) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1107983372787269646) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 1098993765584617546) (lf 2105473) (lf 2105473))) (node (node (lf 12215189671) (lf 9298239963929923944478) (lf 12215189671) (lf 12215189671)) (node (lf 114912455614661) (lf 1157562554194542628) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 9224263830953043476500) (lf 136904835670185) (lf 136904835670185)) (lf 3227955)) (node (node (lf 11879653521) (lf 9298239976024551850036) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 1157552661676752978) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 1126015363751493658) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3342701)) (node (node (lf 135801968418983) (lf 9372062994310682837068) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 945863679390810124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 1125991174495617062) (lf 66528306077785) (lf 66528306077785)) (lf 8043564121643404345360))))) (node (node (node (node (node (lf 11342651537) (lf 7600977371862391160848) (lf 11342651537) (lf 11342651537)) (node (lf 9076653869361651925158) (lf 9298122896727891165262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 1098987168514752524) (lf 5973401625) (lf 5973401625)) (node (lf 136905775554777) (lf 9003056034351061729318) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 50031738724379) (lf 8043681221830785957916) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 10805133326) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 1044942872669356046) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 1126030756914511946) (lf 2105599) (lf 2105599))) (node (node (lf 10920940896786848227364) (lf 8043618178033072422952) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 128107668906183) (lf 891803994342080550) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117024664621220008) (lf 1107966880113049620) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3359031)) (node (node (lf 168228903354419) (lf 7822257256844736544822) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027399313) (lf 1157562557281550418) (lf 14027399313) (lf 14027399313)) (node (lf 16443662515) (lf 1099009158747635738) (lf 16443662515) (lf 16443662515)) (lf 3309935))) (node (node (node (lf 2080514063) (lf 9150296712871999160344) (lf 2080514063) (lf 2080514063)) (node (lf 16711622825) (lf 9372026971011221946454) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 1098959680723648526) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204713140467) (lf 1044932977064755250) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120957017759892) (lf 8043555122140730982430) (lf 120957017759892) (lf 120957017759892)) (node (lf 1564849) (lf 81372517711892) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 135247849668622) (lf 1827037) (lf 1827037)) (lf 3244301)) (node (node (lf 8560118009301034123428) (lf 7600842279266732589100) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5436448843) (lf 141299190153266) (lf 5436448843) (lf 5436448843)) (node (lf 8389533773) (lf 882796790993436698) (lf 8389533773) (lf 8389533773)) (lf 3342661)) (node (node (lf 64324987297813) (lf 8043699252721969889338) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610195) (lf 90162369511436) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028083) (lf 882795691884707876) (lf 139104933028083) (lf 139104933028083)) (lf 3408249))) (node (node (node (lf 29139004497941) (lf 7822131141761518780444) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845889723) (lf 17247584289) (lf 16845889723) (lf 16845889723)) (node (lf 122060556427474) (lf 801730896981164046) (lf 122060556427474) (lf 122060556427474)) (node (lf 8389615709) (lf 1044942872669405252) (lf 8389615709) (lf 8389615709))) (node (node (lf 270353) (lf 6863008537417445982238) (lf 270353) (lf 270353)) (node (lf 1459212463857270853) (lf 97867339808794) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925349) (lf 801722100888059924) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 11879686309) (lf 9150566939844758159404) (lf 11879686309) (lf 11879686309)) (node (lf 61028331806795) (lf 1098986072023400516) (lf 61028331806795) (lf 61028331806795)) (node (lf 13503521126143666798638) (lf 1107983372787269658) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3277139)) (node (node (lf 134702859460757) (lf 9372080998813587701818) (lf 134702859460757) (lf 134702859460757)) (node (lf 117112149942421) (lf 91262015455244) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618382004) (lf 9076743930354720194596) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3359103))) (node (node (node (lf 14429905055) (lf 6862999529118679597084) (lf 14429905055) (lf 14429905055)) (node (lf 12685058205) (lf 141303216979980) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1071947978161569806) (lf 14832853149) (lf 14832853149)) (node (lf 69826975227967) (lf 1126008766681661510) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1026919682631073957) (lf 8043708244528061857822) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5839118407) (lf 141303619682330) (lf 5839118407) (lf 5839118407)) (node (lf 1621361844068098120) (lf 9002758786880050085908) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260709)) (node (node (lf 3288703017) (lf 9372026949020989390894) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 115459526115402) (lf 5436465229) (lf 5436465229)) (node (lf 7584211049) (lf 1126008766681628698) (lf 7584211049) (lf 7584211049)) (lf 3228003)) (node (node (lf 11437512784544570728498) (lf 9150539935839179931724) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564384979) (lf 945847186716147724) (lf 14564384979) (lf 14564384979)) (node (lf 140204310421687) (lf 891803990651093030) (lf 140204310421687) (lf 140204310421687)) (lf 6641539514444890226704)))) (node (node (node (node (lf 11275534480) (lf 9371864802941729341456) (lf 11275534480) (lf 11275534480)) (node (lf 8120639541) (lf 9371927887421373104206) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 127550328750092) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812360888) (lf 9224480013630762303526) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1270064576834289691) (lf 8043708243428550230044) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292319) (lf 115457378631694) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 1126007667169984526) (lf 14967038159) (lf 14967038159)) (node (lf 3187075) (lf 9003083080138081812562) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402149) (lf 9150503887250951602216) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399365) (lf 945847192018108454) (lf 14027399365) (lf 14027399365)) (node (lf 876619) (lf 747687700647411738) (lf 876619) (lf 876619)) (lf 3350935)) (node (node (lf 133602945179827) (lf 9150512902146787754038) (lf 133602945179827) (lf 133602945179827)) (node (lf 1522266157846528083) (lf 1126027460996972648) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846315731) (lf 1126034055449444378) (lf 16846315731) (lf 16846315731)) (lf 3539313))) (node (node (node (lf 43433863553039) (lf 9371864807339775852568) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624193450035) (lf 9298239996915272777818) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232909905995) (lf 91262015455246) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204578791643) (lf 1125997771565383730) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1302559) (lf 8043564129339985739806) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 88520618754068) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1098993765584617486) (lf 1826977) (lf 1826977)) (lf 3457297)) (node (node (lf 1532077) (lf 9371765739143089799212) (lf 1532077) (lf 1532077)) (node (lf 6241755211) (lf 1071954578654478386) (lf 6241755211) (lf 6241755211)) (node (lf 1639378441600843852) (lf 1044926379994693658) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3457353)) (node (node (lf 101716973740181) (lf 8043708259921224646714) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 108856348885004) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 8560181053094384680996) (lf 139104933028069) (lf 139104933028069)) (lf 3506553))) (node (node (node (lf 1243022086335823893) (lf 9150296715071022415900) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124077) (lf 10804641804) (lf 4094124077) (lf 4094124077)) (node (lf 137453853434066) (lf 945846087204503566) (lf 137453853434066) (lf 137453853434066)) (node (lf 114852675792889672658288700) (lf 1126007667170033732) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 7527109338470707314718) (lf 1319057) (lf 1319057)) (node (lf 117111747322053) (lf 141300532297754) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 945837291111399444) (lf 16443580645) (lf 16443580645)) (lf 3293467)) (node (node (lf 61026049777679) (lf 9371765740242601426990) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330891) (lf 108862456283206) (lf 61029271330891) (lf 61029271330891)) (node (lf 132507192090799) (lf 945863679390810138) (lf 132507192090799) (lf 132507192090799)) (lf 3359063)) (node (node (lf 9002857885867424759956) (lf 8855365006862502707272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 4966268940) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 7305712385186817523750) (lf 2023543) (lf 2023543)) (lf 3473791))) (node (node (node (lf 117659959279768) (lf 8043591149838238384156) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091037) (lf 141304022384652) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 882803388063301646) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711701987074490430) (lf 9076743949046417866822) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1368103) (lf 8043735266125826129950) (lf 1368103) (lf 1368103)) (node (lf 13826064583) (lf 141304022384666) (lf 13826064583) (lf 13826064583)) (node (lf 136905372803301) (lf 8560090972305744085012) (lf 136905372803301) (lf 136905372803301)) (lf 3424553)) (node (node (lf 11879702701) (lf 7600977391653600460852) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 130852689133642) (lf 5436448841) (lf 5436448841)) (node (lf 7584161841) (lf 134148203823130) (lf 7584161841) (lf 7584161841)) (lf 3178857)) (node (node (lf 12416639143) (lf 9150566957436944203852) (lf 12416639143) (lf 12416639143)) (node (lf 14967038163) (lf 1125991174495322124) (lf 14967038163) (lf 14967038163)) (node (lf 1117028513516011702) (lf 9076689888258703278118) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043492064049366286352)))) (node (node (node (node (lf 109962438312080) (lf 5829873772398985314328) (lf 109962438312080) (lf 109962438312080)) (node (lf 12416639157) (lf 9298276019115222040654) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 81365605449742) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 891810587720859698) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 9150566931048665137180) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 134151224066062) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 1071965570347876366) (lf 14966972575) (lf 14966972575)) (node (lf 3318163) (lf 9224480037820018114642) (lf 3318163) (lf 3318163))) (node (node (lf 128105521160359) (lf 8855364989270316662824) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769540) (lf 1157559255793827878) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 90164919828506) (lf 16846282987) (lf 16846282987)) (lf 3473729)) (node (node (lf 133053390684339) (lf 9298122883533751631926) (lf 133053390684339) (lf 133053390684339)) (node (lf 120410953392339) (lf 1126030759531855982) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 747687703063347236) (lf 68727597867093) (lf 68727597867093)) (lf 3342709))) (node (node (node (lf 44531361898509) (lf 6346391615862070296604) (lf 44531361898509) (lf 44531361898509)) (node (lf 11585104751533025091634) (lf 9372081016405773746266) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 67626072694859) (lf 4966268942) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 891820483325509700) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10551960966121102983182) (lf 6862999530218191224862) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1515681) (lf 1098966829697499156) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 1099005860212703246) (lf 1810593) (lf 1810593)) (lf 3227925)) (node (node (lf 15772115119) (lf 8043699245025388494892) (lf 15772115119) (lf 15772115119)) (node (lf 5167947789) (lf 1157560356110778418) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 1125991174495322138) (lf 1957999) (lf 1957999)) (lf 3260747)) (node (node (lf 99517816152213) (lf 8043744288718243676218) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 134148203331596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205941) (lf 9224263839749136498724) (lf 136905641205941) (lf 136905641205941)) (lf 3244411))) (node (node (node (lf 98966516727957) (lf 9150341751067296202780) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107765) (lf 141299189956620) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1107975676205760526) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 9224317900536851087428) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 160531650773029) (lf 8043618172535514284062) (lf 160531650773029) (lf 160531650773029)) (node (lf 116561924391109) (lf 17247584282) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547813) (lf 1125981278890573844) (lf 16443547813) (lf 16443547813)) (lf 3473693)) (node (node (lf 16040468655) (lf 7600959373956556062766) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967751) (lf 1157552660871446598) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773485263) (lf 1107993268392067098) (lf 140203773485263) (lf 140203773485263)) (lf 3408225)) (node (node (lf 1499191) (lf 8855419050058031251528) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 135247849275404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975031351) (lf 7305793449980110340134) (lf 69826975031351) (lf 69826975031351)) (lf 5829873768000938803216))) (node (node (node (lf 1261056277933719577) (lf 7600896313666168111132) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4228341791) (lf 91270269943822) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 1044932977064558606) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 9076897071433748742214) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 9298140884738121613342) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 1157555957124677668) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803273) (lf 7748524305053594992660) (lf 136905372803273) (lf 136905372803273)) (lf 3359023)) (node (node (lf 11879686313) (lf 9371864822732938641460) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 141303753916490) (lf 14027448525) (lf 14027448525)) (node (lf 132506789224625) (lf 1071972167417741338) (lf 132506789224625) (lf 132506789224625)) (lf 3178861)) (node (node (lf 12819292339) (lf 9298239989218691383372) (lf 12819292339) (lf 12819292339)) (node (lf 135804653068487) (lf 945853783786012684) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 1071947978161864742) (lf 66528440393833) (lf 66528440393833)) (lf 6420241635954756255760)))) (node (node (node (node (lf 42334217805837) (lf 6862900447727854010392) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622761) (lf 8855419057754612645974) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 882786895388639246) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 9002902918560800620594) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280076) (lf 9372080982320913285148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 137449758998542) (lf 466993) (lf 466993)) (node (lf 761945) (lf 115454224449550) (lf 761945) (lf 761945)) (lf 3482023)) (node (node (lf 12416524453) (lf 9298239969427482083368) (lf 12416524453) (lf 12416524453)) (node (lf 1486246156383649867) (lf 1157532868319674418) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7584178221) (lf 1098968476816801818) (lf 7584178221) (lf 7584178221)) (lf 3178821)) (node (node (lf 64324987412517) (lf 9298276005921082507318) (lf 64324987412517) (lf 64324987412517)) (node (lf 133055538430163) (lf 1126035157578367094) (lf 133055538430163) (lf 133055538430163)) (node (lf 1675407239156768852) (lf 7305712384087305895972) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3277175))) (node (node (node (lf 10035389090458612408332) (lf 6862900449926877265948) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001394393267) (lf 9372081032898448162936) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 134148203429902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372076526007534436538) (lf 9002902928456405270596) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1318945) (lf 8043591150937750011934) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 90168610816026) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 1126034055449444366) (lf 2105553) (lf 2105553)) (lf 3375385)) (node (node (lf 3288702989) (lf 7896134299634698403884) (lf 3288702989) (lf 3288702989)) (node (lf 14765654221) (lf 141300398112836) (lf 14765654221) (lf 14765654221)) (node (lf 62129856700463) (lf 945853783786012698) (lf 62129856700463) (lf 62129856700463)) (lf 3539279)) (node (node (lf 134702591025317) (lf 9150566947541339553850) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330785989) (lf 801722100888010764) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664330421) (lf 1098968476817113124) (lf 139104664330421) (lf 139104664330421)) (lf 3416479))) (node (node (node (lf 954862087519273109) (lf 6862972507520915324956) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12685107373) (lf 17247584268) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 891803990382395406) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728991) (lf 1044943972181033030) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 125905692598437) (lf 9371783745845017919518) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 141302814277658) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 7231871355800711905300) (lf 66528037642313) (lf 66528037642313)) (lf 3490079)) (node (node (lf 16040583343) (lf 8043708253324154880046) (lf 16040583343) (lf 16040583343)) (node (lf 130855844044998) (lf 1157559257941311558) (lf 130855844044998) (lf 130855844044998)) (node (lf 1144046262788374702) (lf 1044943972181000218) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3514795)) (node (node (lf 34638307680295) (lf 8855365009061525962828) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1125990074983677964) (lf 1761367) (lf 1761367)) (node (lf 1684415537855774774) (lf 8781532975879558823974) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7600761199080276983824))) (node (node (node (lf 1777817) (lf 8855274910680699322396) (lf 1777817) (lf 1777817)) (node (lf 4228243487) (lf 107762944606222) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 1125997771565187086) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 1108000964973576266) (lf 1056895) (lf 1056895))) (node (node (lf 12215238823) (lf 9372026940224896368670) (lf 12215238823) (lf 12215238823)) (node (lf 119310502125765) (lf 801732003941990438) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621449416) (lf 945837291111792660) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3277107)) (node (node (lf 16174686377) (lf 9372026952319524274228) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 1157555960211685458) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 1071984262045827098) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3162479)) (node (node (lf 16577388723) (lf 9372081008709192351820) (lf 16577388723) (lf 16577388723)) (node (lf 1777753) (lf 1126007667169984524) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 8781596026274342125606) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7527082309176361648144))))))
set_option maxRecDepth 524288 in
private def p29625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ba347c3a3041e2df433e84bb096a0f545a18045059a06ac38f87050d1e1a6c3a087a707221014301495b8b0a2df434381c9156616b44ce89e9075e2d0a096c6870d1a27e434489ff0a5224f428e812d0a32256c5c48b6d0a7e3b762628edd063d3e3e1648f7b01ad1e2634f8788935b26b430e89f29f1b12fc15f82bd0e5e037402180128e5f0af4159814a8b9b1e2c39745c78b9a13242e349a3808a0f724cec4d505b9262e3438f8b13161a1c346899d0d12149c4d14f8b897e12d419f4f89887a2da27c3c0c500f13e163df87bc9f073dfc1664f81898a3c843b14f7f8e4e3df637580da9ef71ba4392c7530e491b2635186c89ef303740934f7785923dd6262871f1ee71ecc3b14f7180f601a2767c4d70b0e3b3a4f7c68d0d1627bc2938a2c9edf0cb47654f6d87e60bca7b5c1a701b53da623380aa9ecf0a2405e4f65855612b405e4f61894a3d843354f63894a19bc7b0c7c70ea93d7e0658261050a0b027aecf4f088d3d6e26980ea85ff12247ab82fe8aff1a341c2857e94b3296452d82c09eb31a342bf4f5788c2118c16e4f558a32157a7a9c71305413d462b3854685ff0de417f84c29e9f0e6c1ce858f08953d267a482a085ff0bfc1ae47a98d461d8234ec69d0f513d3625286d50f7e1d5a3aec0cb08de02aa350c6a10eba12927a5c4a906b93d2638887c78f921f1a7a3cdc90872370a7a2c7bf0e093d0e3a286cb8f3a1b2a7a0c4d105b5091612281f51e7f16440cc4f3d89fa185257ec2cf07a52bee57d8afd05813cee2c484cc9e73146c2664f3781ba3cd613281cc9e6709940bb82c09e63136419c4f2f8b221332796c7350e891eee3a987ba9e5714642664f258ce217ca384c7c90e113c8e28b84cc8cdf19fc3374f058d02117c15080a10e263be63df86d49d5f1a142b882a10f121e2c38b4b37878e0e7a58fc79d0f6d2b2626b84cc95731634266474f8f921d3a34bc7490b4a1a5c3ca47778f661dda548c1c901d925a63b284c492b71a34344868712d2259c293895a9327162c757472b8ea61caa4a7c3451d991a464a786910a2e1bb634486871e451a6634c86ec929f1a4428b868b0d121a1c4c985890c6a18dc75785eb0bda109411583df03ae253c78180011521264e348851701de1a34344868705720aac10389930992157431a84ad05560afc05e84b5088e29f625f84ad06ba266e1f9807093330d344974993929e1a4428b86890d0e264c31d822b1332000454e49999dde1bfc34a8769000213142878a88932f160c2e149938d22145c25a84ad088e163c26649918d1a1a1c2ae494f800229f2497c50f1d991cd63ce87348d231a24343851b1df218ec31a822b0992160c2c4858f0b22264c348892f16662cac58f83ad1d8a1da434a8747132e0e4a497c4b509760f4c159822b057e253c497850b1d8a3b6c3b48ab90d2a1bfc0c4819b015601724a7cb9b03c6253a348c22b13261a445958b85125f3bbc78286fe8d2308ac4c98f250d2224bc0f18aeb16ee10e41c983a305ba0c9476f492f8d161a1c59b8997072a17542eb8a348d2308ac4c982ab01de0ae41038991125e0e543488390929f253c5994691932e1a445ba843915cd265e593843915911a46346868903161bec348879b0bbe17742cb8ed70a72266a4c8cb37129f142c76b492f8d1a1a243438997133217444ce8991134614fc4a781290a5224ba4cbc3df097e12b44ca835a932703bc15582b9040e2cc45bf8b93172a078c0c586fb0e021a4434b879b0e92264c7958b7f172a1a343458689097612b42ee83910bee165c5c4899709fe0c041fe4f2b87be0f845ad899586060bc24c9cb7f17261a2c34384bb096a0f4c5a283ad0722264c2e889949e530eb47874f2781b21bae34c86ea9e4b3c143a34f238b22092431b4f218d1e1b8406d4f1f875a3c761c98f1b859a3c6675a87408d6b1ecc35a4f178126023278ac3df07293c4e0c48f0107253c463a987489e1b3c342624f0f898a0e4c786c7691e171e143a34ef99df2268625a84ad088d2666346868b0d0e26844cc853b131d3c2618084fe9e0f0eb41664f058d2a1da47624f03872a062c780c7490ea61c0277fc10301b13be6212851b0d121a1c2c78637045609247578ef91d623bfc0028b509dff143c75e83231dfa2e541a58b609dfb078c76bc4c51dae062a77ccb311df22c9a77dc34505e53be628984251d7a0c8c1a88a7c9def0cc47604ef586623b7a779c09300a93bc6000800515093bbe0f1818a9ddb1a54775c76909893ba606d86f91dcf1ecc3704ee59dc23b8e76b84c49dc3067c0c446a58f661a9276fc50f1d813b7674f87349db706842628ed983123b5e3b48ed58f0a1bfa769c3251d813b462ea8a189d9f1a2c34481b90b893b3675e832292cb13141a5876b1d920c8a495c68d0d1225944954ecb86423ade75b82c89d931d4c39c4ec786560c82762c50b09893b0e1958ec19d7a0c8275fc68f0e3e0b2a75ec6930e693aee1958eb986420b3475bc7311d6b1ecc38f4eb38d161a1c1f885ea9d6312fc25683f306c20bca757c68b0d0e3ab61fa85ea92cb1a34344852b0a5a2592495c92b0a4e24a2755c14306623aa604980249d4f2b8c5b8843916fd1a4e3498ea58ece1312751c3f307413a86295852d145d3a7e3ce87669d3b1a34343815d0abd3a6e07b81269d3312fc25d82eb062d) (ReplayFast.packedGroup 6 0x1a2411185b30c2127362c683a08dff134437f49c5894e12ac19f49c3882a123c1bc84c2933b12944e680ba92ff030c12880870139259e0cf81a719d51abe2c283c9073d01d610a8411094a1abc03a494b8b1218da490c33f05ad23fe346868b06023d3244ec213020d226e03d800e910b162c75948538f1a1ac63af86b0906705b41ba803a905f16042f548138b02203e26784cc8f7b135c548476387e601aa3a6c4d51f251b663af86d88e27160426647058606005236ac6d509991bd626a84cc876f0edc44d88850112214a1dbc3b711be02144e146dd86060b6236ac4d506851b0616783428357161475140b7835612fc25a80b683570afc7b2812f03551a6e1818012876f021c04188f8835712fc25a833f001612d415982bf0156001c34486870a4e018c4ce889f0106271a099c30305b502861818010800f0acc25a82bf0d0e1a3400380ab1139018e56b833114a500260c6824a800f3e2c40784bf096a0cfc003869b00c60024005868d0d0e1a2451e868b147612ec25a82b9056606ac2ca859912fe028402283d7039e164c1db86430ec629bc099812f0c6d0ede3468687097e0afc15e83b681431a1c3468689147a001c34d800b0daa117c06184bf057e0af41db80a08357001c34d800b0f7a1b5434486870d1a28f412d845f0cfa12fc15f82bd0c9e06ac1dbc01b1f2d06ae30b86890d0e1a3451e825b08be030c15982ab013e29ac767824b1ef6295a004c00b0d121a1c3468a3d0d1628ec50e8597081206ac004837189b20b720d5c74d0daa117c06180a1066e0eda004c68d0d0e0af415c82b30556012441980091026006c52f81a9865629620a2c4d905b502de19f8f5480c70344003869b0f7a1c1434486870d1a28f412d845f0d1628ec33e8063028a02dc4bf8599041e193c0d481830c2e1a24343868d147a12d425682b30556092c4e2861d089628c20a2c68d0d0e1a2c51d882f0a0e29940498ade816f0344003869b0dea1a1c34680dd12961a24343868d147a096c25f82bf057a010c409801902d20512031c4bf057a0afc343868d0d1228f422f80c3000e1a6c36a80a10d1628ec12d870501a202dc4bf8f970d1a1a1c01a801900c6252a05bc599041e06aa031c0dd0025001e343868d01861a2c51d86c1000e20cc208821500ed001e3d386870d161a3451d867d00c6289c202837110261b7403d800700122484283821314ca2acc3008093016d0dc6343868b0d1a28ec0318a2706e2084c4ed892086e31a1c3468063144e1c4c06186890d0e1a3451e825b0cfa259c150875713b600d400986870d161a3451d84050d1228f422f80c30cfa12fc2568f9911fe11fc252837106da002c50a89fd06060d727ccc68d0d0e12b415f8061131609cc7b389c493b70afc343868b0d1a28ec20287570d1228f422f80c30cfa00344ed8373094a11fc7b288fe80c71a1c34687130d1228f412d80c30d1628ec33e806300ca23fc4c5820b04f60a84343868d097e0afc15e8f9712cf1a34343816902ca252c09589668dbb001c004882e816f1d5c36e86890d0e1a3451e845f01861a2c51d867d097e0afc15e85d51316018447f847f094a02dc01b8f978086204a7cac68b0d0e07f42c685ec8de31e2c3784f938d161a241e28f918b0a170a361c7ab0d851c5638a82a09ef708cc4e24f558ec6002a7a6c4d109fd3d1634686871ea93bb60628079007e3b6636187ab0d591c1e3e487069d3b030c04284791e9a027a4fec4bf096a0cea4fcc7af0d8f1d7c36349e996ae2db41a58b88922708142f640a184b60282417c68d0d0e20bc26f8912905f1a34343882f13b5273636d87548d5f1b0c3d587588d3f1a7c35746db8f921b6a4cec68d0d121a1c481852711fd1e6e3da879a92ef08cc76b495b87223c040c3494d8d161a1c1fd85ea927b01ec036480f80161cbc3b142e585ca0b2a3b1c68d0d121a1c3b1880f1479244e27289209217135c075488d96960cac5bb482f89c2242a407c52b12991d8e34686870a4e14b44a5474787a2267237fc31305b11ace16686a39ef60362096c68d0d160464280400b80161a1c34489ff0d1a27e415e82b302961bfa056c6a30d65002e068868b0d0e27f434489ff0d1a27e425a82bf056604b426f84e1139a244c005880f0e8e031c3b180dd12ee095c49e80ad111a083c006882f0822011c03c81ab1e8a1b0249ec68b0d0e27f4107868913fe095c34689f909c2244c26f89cd008a06ac382869b0d820034417841100f11da628c8e9c8ec71a1c34689f90d121bfc4ff47478d0e1a2c4fe868d13f204b427089130d1227fc2cc897701ba1bfe294893c8d1f134c346868b021e1402324c1e3131504b6345812d09a61a340908500825b1a2c34389fd0d1227fc34689f90a5224f409684d701c62e2c2cc8976825b1a1c34689f90d1227fc28e868b13fa04b45c585990c86165c5c886490b1e16442c48b7d165a2e3477686ff0e8e061c2ea83908c93146c34486870c6e08ac12484c51db22cb2096c6870d1a27e434489ff0a3a1a2c7678b2d025a19242e285c303360e8c3478b7d078a2d0c38fcf7505991a563b184c48d1f1a2434384c50ed21a5437f874703120e4c115861d0c6e2e42324c5950d0e1a244ff80d10d1627f425a82bf0566160c2c28b9112b619244bb85c70d1e0f440568ab301d60b644468047001a)) (q (ReplayFast.packedGroup 6 0x1ccc3da872905d20bd40084909896a12b44c581d71e9e3b444848b2d14062db2484c98b0d1a1a2c48489d501ee25744ab85d11ef52a860018aa0940b2ddc49fc5131d99245648c89b9136624545c28b7715d6144c21c8ecc922b246c25f8919095a0d6c324898d13722bbc4d989150d0e146c34484b5088e18ec11584bb07fa262c0eb893f07c22cac5b48a038a263b5a49fc95d025224fa48ac4bb095a0ff4346868b17422e447d7898b140a257450184e101ee2452577c649123626345af891b170e26e425f8919095a0d6c4d98aee970f146c3764aef895a12d422384bb07fa2dec5c38faf1f4e2bba50cc9991529263625f8919095a0d6c344868709760ae41558b1516322c3458e85130696146c376820713160ff42c78635084a3b324c5c98b0d161a1c4c649d58d161a1c0038a1909be27527b2c65d0ace001a48dc9b90c2e246425f84b5095a0d6c48d89b3089626c248dc91b0c2e0acc155824a953b000c54947bb8c4a1eec39c491b8c92246c4dc84bf123212b41ad8a9d16bf164c5124a9d8d161a1c25f84bb16262c64586865d0696001c50c85f709be2c5c4ea874d062d26e648c89b8944b28ac0fd898f826a03fa48dc98f1236185c15982ab1443092c7db4a0780062a724ddc4b5095a185c22284bb07fa281c586834b1375263e48d84bb095a0ff448c8b31172a3eac4c749b980062a524c7cb7f0c2e1a2c34384b5095a11145b889b9086e08ac5108f971449246e4c78a01123528ae0fd8198940312ec25683fd057e07ec7b28070923712ec25683fd0c920af415c8b131632281c32e8a01123617dc0938ecf162d263e25d84ad07fa24644c78b949403185c34586890d0e12d42568a29145618642248a20931f246430b84b5095a11144b0cfad152919265008649099224643458687000a2d6c5af85110bda17ac0eb83df131e2c8c4c98b55098a1dac76b8753141a25824c7c68b0c9213243438005131e2d7e48c86171f712b3e48c89168c931924500c0050d222d924a5c6890d0e252a324c649159e264c48c868b0d0e12d42568617088a00145ab8b5516462d4421b8a01099617b42f589d103ae0f7c7d98ec4940300145a8864913262d5421b8b57123212d42568617088a28044e88ec4940300145a8864913262d5421b891916b608ac500871316bd3ede25a84ad0c2e111425f891906b626c44d9cf8906962a224d8c9b1141a26ca567c64914231a2c3438a1093671a2434389b28c932464324851b1f6d192648c80ef159e1a4426685930c913ede0028fb8959f2464567851b1f6e3ee65ad8b6116ae2d944e8865d000d3ede25a84ad159e146c22284bb07fa2464077892915ae3ee44dc8ec51f56159c7db4fb982722b3e56780ef12321a44324c0050c912b3e26689190d161a1c25a84ad0dda161c224800516b62d845ab8b65159e2d545af865d0bee10ec51a4fb5800629e27d9c22b1e0503560cf80d49413282454e4ed1897e12ec1698316942316344c7c1ff0bd924663b4891900023eca4c5c68b0d0e263c768898a931f17442eb898e93a3159c5ad49cf8bee1772484c68d1212274427284e1139d2746346868b1422138c4e8479f8f0a1e7a3dcc7850f7128260008b18931b26345044fab9f562e52484c68d0d1624227d7cb651f5e2e82503cfb5163124fe34686891406281c294893e9f6f2d5c5c683e116f93ec6584835316293e267d88f8916b53ed658483e116213ece0018b089f630d441a98b509f5f0f845c34fad895a12fc1b18b9916b62dc47d5834d13753eae5ad83e116fd3e261a68b709ee7144c4b246e1898a3dcc3704ad795ae3e2456d4ad7887610dc56b4ec58d1a1a240038a2f0c3626f2511c68d0d12001c30c8a12940314443218ec50c462c7c3b349bb8d121a1c5038a090c3228024dcc6890d0e288c50689bb0c3226e27d4c79d0f053e9e21c8a009f4b14547664fa38a2219747ce4fa18a4e002a3fdc4b5095a112c346868916e21fec53389349f3f145421e832294471a243438a23136d3e7631286938d261eda7cdc50d1e19275e21d8ef0923b1a3434589d7145a139448e464985560ae41038b5b16ca2d84584864916453dee29e8a1092bb1a343438f7b12b926364c685d314093e660fd80709f2f174c78149d98d1a1a2c34489d88c931974324491b8d161a1c0038a2b09c2246a7c9c1d71dad3bc6786839492c71d4c4b0c749072924667788a78922f001458a4909922e246426f89088a9319742a449578d1a1a2c4b1896109be255a7bdca090a7a280a7aac7b50f013d365cd8b850e9a2d2a511ca230c3628923b6c76d0989283e2eb862493b328e448f84e513b1283630f80b6936726c4507861b141926c63448687135e26cc30c89b09253001458e4927925214ec493406380c610f44034ae385ee0b22533c33114cd29be499861b1291201e1988a6e8a83150429f80068ff72b8c21e8b988fd71fec40380330fd53ace0008b0c8ffb2acc3f780330ff92ace016802f115d2a4621e865d141d29ae21e8a578a2a3b0249ac9f113da14a449b45bb80161a3434489df0a7624d429489e080f3030c024821100f116a62d485bb0999294e0bc80428a8f144c2a3831f0f0f3b243c34a3b891619ea518c54509c2176a513c1f703320a240344a1d86ee0d7250ac37f08c6130a2b8c6850ae127f61c3804293b7) (ReplayFast.packedGroup 6 0xc0c1774b859ac6000c61f4b6583ae2d8608080fc96b717dc2d14b578f7e13125aac10d01f92cee1958f06967308fc0cb4b2d821a03a2595c32b164710e47604b1d8b06145c31f863d0ce6194c16041bf837e042c4854b09868a3b72580c1a1030d2bee26c80ec95df0cc476e4aeb838603b2567c7a71f0a193a084c10901f52a8608680e4953b043407d4a9586f62a52494c92905dd2a560bf8f5895230cac1d782cc950b03ec08080d694f31de41918a5387be3bea51dc43905de0bc41a283df14570c8c79687789447040407d4a21884a18f250ecf110dd1286617782f5059128460a680fe941f0bd4503c34505dd28162c186510c79280e1d787b29403067c4fecee9030d27560fd80fe93a3164451549bb9d6e0c7a4dcc5830de926ce2fb89690f3617724d8c5170f55263e1d68390931b01ec02c498b8d421f424bfc2f505dd25be32085650a5d25862b2855c92af0cac1664929868a0c7a3dfcf1107211ed679683208f673c6c1c847ab8b062b223cec331063d1e4e0c587918e061cea3c5c43906451c3638684a48f0b066c06d477988720e523b8c5df072a196c212863e80eb031403a475f88b23a723a9c0c31e0901e620580788e3b087c799470f8d163cf2301c6830c0518063418600813f030c04f409d81860272335c67f0cd519b633f866c8cd319fc3344039818e00e22ffc6830bfd00fe063803e8077031c01d4077818a01da327c6810c9d1c3638e870c8dbf1d7c36f47038e1e1c0a368c70f0da11af638786bc8d571c3c35546cf8ea61b3a35dc7530d751aa63a986a88e7b1e2c39e472d8f561cb23a8c7bf0ea11dbe3c287928d9b1e1436646b98f0a1ae23b5c79d0ef11a9e3ce86a68ec31ed43b8475b8f661e423acc7b30edd13163b584c4894b1d8425247578eb612923aac75909491c663ab84a48e2f1d5425242a18e320a82060c717054102e606080b8807b031c01e40bb818202ea48cc489143920ce3438a3a8f93033c52947b7819e27f23d4c0c710651e0e22c897e8f03032c7b4476781923d9a3b2c21f1e6d02a606580a88087033c02140a78196029a052c0cb014902ae06580aa8afb1a342be457b8d1a15ea2bcc68d0af1196634486588c2b1a2c30a467b8d0e19ea309c68b0c25184634586108c1f1a2c307460d8d16183205ec0c9017919e634386788cef1a1c33b46758d0e19d232bc6890cad195634486548ddf1eac37747498c8218f238dc2a1094a1ea438d47118e220a82394c2a10e3a1c6a376c4c51dae1dac3b387530f3a1d243db8a0f072919261f0843706460d96796839486bf131474f8782857f0d94255835e825b1bb44c986ed0c921a24343812d0a36163c31a84cd084a134415f8b5116760d8e1958ede857f04b428d86490dda163c34386890c6a246421286910c2e1a34345898d06c626cc28589690f6a1ca415f83df05d20bd408c8506857f1bb428d858f095a0aac15f80bd0c92133426784d1097612d41ce806b00f60f721b1ca1916e104b648c89290c921f243478957095a12fc48c83630f0226cc09684d1099e25843b2814d122d258615982b9039a12d425f8339057a0aac59c8b7b15f62d345ce819f065625ba4aec513063d1e0625684bf12320d8c3248689096a2e645b88a951f1204b426884cf06722d145c9832b0c862782096c12d0c911d9628884c50eca1ed43c08a070a9314442a449578f922d7c37647c992321f24494cb5b16ca2d8432e80b68f9312d4256844b097e2464256835b0d0e001458c8b1d162a2c345628a791f622a4237bc7c90ded242632e8b7a8ddb1a2434384b5095a1bb428d89090b12246e2238634922f046407d4909895a12d422389090dda146c32486890d0e18d4264812c92131bb44848691161124263768617000a2632376c9b90dda24243248913840a1ce2484c92912320aac3768a110566288448b473387be3bc2376c6ed1542246439989b3096a12b422284bf06c60acc155824b13611ce608c80fc8ddb28043764733896a12b422284bb07fa25845ca46ed92320aac15e8163095a12fc1b184bb07fa1bb45cc8faf13662572376cacf095a12fc48c835b000a26ea324c9190e662d6c39c89090d0e146c344858f16a2144c3768b230c6e08ac3248b091dae075c4c7490992321ccc5b287390c922c243458687150a255c7ca858b164617b40eb8b5b0a22246c5a847398e662d5c48c868d097e12d42568363150a1ce428d8b6513a211147c48a2314151ce6324873316121a2c34389d50e721624489473993aa1ccc54284ad097e24641b18909164612ec5b083fd16b61a243438b511f12144c4c584c503ae1dac76b875304561ce431d84250645275639989b9950a24645aa8b5b16ca1444262876b0ea61ce45ad851116a23e2421b832292af1ccc48c8fb892131ccc48c864916122e1c7ca8fb88e671a2c34387331212162c756494b8a260c8a48dcf891dae3af4506832292131ccc324868b0d121a1c50889090a3616244a586350bda17ac115842503ae0f7c1028b011e062c42484c733121226e410280ff153a2a84288814d123226cc48ac4c50eca1ed43c08f50921319247da47339236192448c86890d0e12fc256835b131a26e4577891513662a8428d858f099a18d431b84250456281448483df131e0194212873300062a22399c513057e12fc15e83230086))) (q (q (ReplayFast.packedGroup 6 0x41f45bb43998d161a241c7906f0746265c5ba413185ea1a343458689097e12d425686170a92001c28689930c32190c09889d9105e0ce44f6844507323b047c88b7487331a3425f84b506721a5475a84ad13da1114003868b0d0e0e8c1cc90850bd627ac2e882cd169520be4908a35145e3bac78583a305861d3441783df071e3b045b4482f800e1a343458687143e174441783931e9928d630b84b5095a11143a68a2f9d822dd24ecc68d0d1612d4256844b145904c64c9852d064a190c2a480070c32185c17a868d096a12b415982ab05b2112c7628945049604a40988f45099a16342c3888d0cba2e4a4c9c5490c2e1a3434484b5095a264c2228ad7145d264e344868b0d1a152451c82f50a1a264c4ec84cd0b0a1a543bb852f064a0b6444685f716ea0cac5a449d985ea14644a3c12d0b5b12fc25690828a93276417a84df0b5a159c29486430a4e04b428a8549128e2e544b484c50f363b241778515068a0c6c30c901d05e128ce58482ee928f146458489908a9304b430b84b5095a221422285490a321da426685811531152609688850d161a1c5c98b7f0b0210dc2668947146a04c42a445d98cba17622d6c9d90a2a137c30b82f509ba1a2c34484bf096a12b415e82b91246296c09e85670a5627ec19c892107462c5c2228a33086e3bac5bf876f0b3e2e0c28c8769099a049c2d680ec962f0e8c25f84b50d121a2c4fd83390a2a1d3434a875b0b3e2e4c3b48a99962e000454c4a5b8a2a296c767cfcd0a69296e192832b06620b6452d49ef8eb61a524ecc4df05ea13743458689097e12d44ec8941167e0ce417889ef13f6283619b8a5e93df185c34586890a52190c293893916ea002c30c89ef210a3e342e349d985ea12fc25a8a0d0a4e276419f800a941b159c5b8850d09be185c17a84dd0d161a2425a84ad12461db477586950e061dbc3bb89210746167c5ba874d088a28cc50682d9064a14d409e8fad01da3b3c0cd8189164d3eb615e82b90ed2049a4ecc50d0c32190c5ba874d16d23bac7858fad05b5248e17a868b0d12276427184df124542260d380d8a10f3c2c1c949a1825a22144d05085896a12b41cb8444a1070d8417750819eea0b1a83fc1fb01f941f62fb8b748a931a2c3448a330c3626fa1afc35f0a9141ee2fb85d8a0f314442624f7f9efe0b2283bc2f51eed1efe3df8958a0eb0eb45ab507383ae1c040c55071897612d41cb83d2a0df0eb41c74a03865a280a836c32d1db90dae1b5906b9f0a1c6236bc7890dad41a61d190679eea0b2a494cec912510dc619283a306e1419621b8394a0c710dc77850618bb6417e3cf8eea9dc73b8c0c34921897e12d4490505d96fa0eb45c5505b87f60bca82cc3fb05e12d462898edc962b2e4432e8b8c92b314e4262494392d21d84276453d8d1a1a1c29e494196da2d4417b8b3e925b14ec4ac49278206040407d8b148a7b14f4493892c8a7b15043468687128214f44a1505785ee3e3a82ac2f71eed0a7e2ad867a818f031c3ab87550d3e1b0c01e829f1f0d414e021817d0029414605380ab209f099c02d504d88da098613080aaa097118422550498b2240aa823c1750af5411614980bca087159c7e68532950329fc54084c2a08317dc274503f86960c7a81ec735063d40ee24a835aa0730bd417850378d561cea81ac64f1f0a3d4a819c32b1fb940c61d18425073d40be0eb80fca05b043c07e502b836e065a814c3a30b49409e26984cca04b125c05e5023800a3202810cfd51e35407e132816f058140761ef85d895b718fc31b84651fc1298e5318a6105812b6656d8ad90581406e2fb84eca033048426980e8a02f0eb42d2501583c6061a809c5f70b4140461fe806aa01f0eb4673500d86620cac5f04b398b2206c459c500b82f615ea804c07b00b5401e1a6831ea00b1c94164500386f60bba800c10f01f53d267a4866c9fff1cd41904ffd8372065253cc4391d4a131439a8f1114f13fee1ef82f29ff313642bf817f02f603a27fbc3830f913fd61da89569fe70f7c1c84ff189a6048418585029fdf0e447f6c2f507be0bc27f5ca0706450c1e1f98f6d05e20de41834fe987460e7a183c2f11f920c1c7e74fe78b1e0e7c1ce83e51f9d3f961ab8f96906718f431b829110653f8e31f863504c619627f0c2690cb13f7e10e861092531b74181832512513f761908425073e0e8c1664fdb800631127ecc3031faf0fcc1784fd5868a3db27e9c32b1f8d0f0e1e1839e9fa3011c7c34fcf8882110c2614fcd8eee1a527e5c3c507393f262c783a09f8f131450cc7251e360d1450c4fc587221d143a087351d6a0c7c50782c69f87145c7d94117822e07bc07e4fc186963b727dfc37b0af53ef61918fbb9e5a0e4a7dcc51713713ede2b384ea8227056408980fa9f6b0ec41c84fb38b06203a515c43914553ec679683229f5f0c4c7a04fad87460e4a7d5cd3b1dd2358a7d3c6ab0e4d3e5e17e82ee8c770c0417746398c76132c31c4f9586960ba229fc31f0a7e14ca7c4c30b05dd3dee36f82a09ed316447824f678dbe1c2a577caef174d07960008c4a83bb07940ee871a9e9f0c2c178473d8e7a1d5a79ec30105e13cde1928f3387460b7278dc32b1db93c1e20b86109e0b13442664efb80f60052774c19f030d3b461ef89949d6f00146af4ead884a0c8274fc98b0cd93a761d1838e9743) (ReplayFast.packedGroup 6 0x12d42d683390252133c00385670a4e002c19a892716290cd609480070ace133c29384bf096a16b419c800b0b2a04b426484c70d161a2434385eb110a26841ef8a330c6a2e4430c8962800f001c1cc80d3066a04a2003c007099e0e6425f84b50b5a0ce4069812d0252142c346868b088a2c542ec850b0cba18644468922888b001c26784bf096a0ce434684ad110a11142988b4317220cac30c89ec8a6312d42568885088a1324343868b0bd6001c25f83390a161a3429886190bb32d3449087be8a631a342ec8a0a873304b40948399110a14c45b48b7b0c862dd4267873316d91766175891c873304a45bb85d9099e2db42b380071212133c0948b6d01a6142c7528fa91ea2053407d83988bb304a412c8af30b5a2cfc285868d0d1624322d6c12d060616b2298c6870d12131c2648637045618d4212868b0bd617b444283df03ae2da43488f03164d0cd634386890992131c31a8425127d034e0698345174204b2069c335097e12d409480d306a212ec256832b15010cd609480d306a20d14096850b05de0bd425f84b5097612b47ba82c915010cce185850682831a743aa40d382520d1409682590d1a1a245238af30bb202dc29d8481123e0bbc17a8303167e034c1858b6c820b2cfc094850b20d1034e3468689097e12d419c89f706660cd43458a390426142c26e810509b605041d185c1059625f439080d30ed614c20a0c5950d121a2c3468a39016e19f450d85c70812066c35084a50f5e17fc3338f8102821ca22ecc345025a2e8409484bf096a0ce42ec853b1f41176612c8af3167e04a4285868d0d161764486cb7509b6141c17a8f770a5a1db434a86eb1d6a036c2ce82ca8bb304a459f84bf096a0ce41a2850b0d1a1a2c2678b6d0bb214b43dfc90d13ea13947bb45d9967e0964579812d0252142c34586890d2a3e0475a819b0b8e0e8c4bf82ca8ba30eb416544e3a0be1762163ced5030d0966094825909b22cfc28584bf096a3cc426b8b7509a62db42b38a0d0d1a1a2c27189f5121a165c272908084b312fc25a8f3109a6135c26c81290992131c346868b0d121a1c12c8b8b16860cac00587bf058e2e3432e8b910c6a249c4fb89f5121e174483889ea924f1a1c34484c9098e18d4212850b0a76248e75e831a8f7f12fc25a8f310016134c285868d095a0d6c4f4831f13be3b244ac42c789921a1c34585eb07be12fc25a8f31001613642698b4309ae1a3425d888507a62df482e87bf13c9096612c82b9057a0aac19584d905660cc452c42598ace001c25f84b51e62134c26b84d90a161324346868b0d0e19f425d84e313ea243410984e513920c5c1638a4b12462794204845b04b22e6c2ff85eb0f5e3a644ef8481068e1a8212cc2130cba199c821825902ce40d2491cb4912230e8c84042c78d1a1a2c4fa84bb096a17dc487859707a61a544428eb5058e2d2a487c68d0d1627d42cb89e489c71a34345868913ee244427089fa825325345b88a67158a2e245b8850f09c63a9439a84d5172617dc345868902520b444878b990c86248c4ee490f96e2143c26484c70d121a1c756863482532b145c484e309aa2e4c2fb84d915ee1324263868d0d161a2434389fb121e27d43218129124d138e5628b8916e2143c346868b0d1212fc25a8b4506720cac56b84d7172617dc4fd890f13ea1a5429484e31d6a24e416380e30b3a25d256bcb71168a0cac25f84b506722b145c4850f0d1a1a2c3448af709b61a547738eb512ae0b241d189230b8e066c7c080d90a5213944fa4ac589a22d14346868b0a0e0bd45b8832b14b70b24392850f098904a62948b99127204a431b494d929a2e5251ac4e301ad1cce2b380070c32142c3994a3396fa133c5c1473389921a1c34587330bd5258e4b18958945f0e8c2e3494d899225340964a2d8c32237a50fc50f1db9265e5ca888516fd24a6326871a92370f845ab46918b221a2434384b5095a246a098c12d01e30bd409880f10d222dec2878a328d23201c5bd40f181e2152417a87690d222b145888b0d09d3143c51d40f189d203c42e982f505de0d142628f1b12522d12274c0f10ba615241c782f5140e1a343458567096a12b475289691f521d847a884e9029a040407d8691088e2b145888439145903c62e9838f05ea2dc42b38a0705e20f7c79c85891d4a25a45bb8fa90ec21e6c7a884e90bba053408080f101f62c322e9c50f0a162dc22a4c58f1e710e3e0988549132e0e3c21284df000e174c0988549025a0bd45bd82ef068a3b744ecc3250dba24822e9c6890d0e3ce431c8b870b06162411585d30d222c624cbc12d05ea0bbc25f84ad0ed20d824c9c94112f7043403280fc8ba717dc2e98ed7166525060868014905f0194008438f89be04c417a8549071e1a543bb882f0a5d0e3e098854905ea0e3c417c32505b204c4417892196f60cac5a6482f92420cac79c85830b1220bc5a449219e72160c2c48b75105f17dc44645498a1e142c5bd8b710ed20e663488b0c871f3b040988b7b09be0bd425f84b507320ce449083a3071e2dd43a68eeb210e2da21c7c3a30d161a1c2ca85f70b322ddc2c485ed0bd60f7c2a48b691e1a0e3a2a4c68d0d121a1c15c82b3072e0f1c31c897b031a073a1ccc13116f6137c17a84dd0d1a1a2c34489ed1dd60b647858941167e0bc41ef839916d2163c44283970b86)) (q (ReplayFast.packedGroup 6 0x244610c825e921f125c15f836106f2019c178490d8a320574486874d051e02f2486c4970932158a12fc17704be074a484c43d0c4923fe1da82ca914b0bac2f5488d821e1412442c3930d7a1d2a403c2eb06b91fee06780cd0ff5103606480cd08191fee086800e8f7f0f4c3de83d48ed33c641c947678b260e723a6c15d01fd1cce33885ea8e5f157c2b18a9501f51c762c881968e1f0cac18f46df8372064a351c59103291a462f28fde8d1f105c30944a3893e1284251861b04f240d2346c3f50b160e72345c2270e1d083e10785990bfd1a2624882910bd219da343c587036a064a2a7c54f0af519f67ac857b0ccf195c331c5170bb33ecc32c40378dbe1a8401b80b88ba7124c3b345cd884618522d5c5ab04d213342ddc5170cad001e003901e860f001c18345a1800e2c7229ec0071fcd130e0038fce897f001c50a44bb800e270a17fc00705fd12d6003871c895b001c7af42c1800e130a0e9c007058107460e982ad03a10ba61f082e8871f27bc2d0433587463c3a12cc2d111ed04b60a18f808253021444140f192a6255430c8950816f0b34392879480c728741c9400b8d460b2a003c4bf096a0cfc09680b70016018c00389d880c702dc00580f1025212ec03140f1816e03c425d800b016e0bd4031cb4d14b6018a094c0b70016001c346868b05ea0e3c27f8b90816f3e2c05b868d0d121a1c25f84b5095a0cd42238639025e04d40948f451d4e0d8412c853d0b7614b42958a128b5b0ec47874541890a0a0c7b040f1801604b4003868d0d1613fc4e580f1172114c61d687b289eb0684771439792d21d847db4335800e152215ec5891e710ae644488e50106269a159c837114e021c45242ab872e111a12cc54112561a342a0892c8353040427641318ec21e6c2768b650bb904a63468689025224dc4a48527128904a609e868d0d123a840d4400b8d161a34003800b09fe0c2c096410585e61c841a2903c801704b40058885020a001c098838b00c614543458689025209647a68b9b0656161448885c284b304a400581051eca096400387690a3213342c28a9884b304a40058105000e04c403185150d161a245c9874d0b0a170c5a283a306564202094c643016e04b40058885020a001c0318515025209642b3865d1d4a1dac29783250dba223212cc12d0016041400381310716018c28a8617096a12b44cb85f712d23bac3b0876f09da404c2cf810107460aac598859304b10aae0cd8007033e03ac57b4129800e04c409688850d1a1a1c15c82ab0ed21464266855d0b26081c50480b70d161a242fb899f13ba175c1758a28820b04b40058885171a02dc32e8b890ed20414589400b80c6002c15984bf096a0cfc031851514ae04a478780071e650ace28a82bd05720acc1558ef714c5002e25f84b5067e018c28a868d0d120af415c82b3055610dc5be8a630662002c30c89f70ace3b745bf8345066912ee09680070db9111675284c50e6a3c4419183451e2a0bca214c3df129e0bca1ccc32b1d950cd628c899080c704b400384bf096a018c59f833f0db9018e19a806316da001c09885d3098a1c9450682c880c723fc59f80630d1e2bcc003868d0d1613fc17a850102020cd42e986890eda1314375872501ae036416482cb033614ac29683a30b8e28e42cd8b74866b1da4031433387f6081a168c9c101062262031ceb31511001e0318a89000e018c3b48eb284b3112c1cf410580022a4a031c063096a1a1c34484c9098e18d425684470d1a001c2ae82b905561da45c389a1017a081c53e40638a1e018c08241a98d1a1a2449a40638d0e131c34680070aba0d1440380631f4904a615e82b905660aac19881a8820b1a1c263868d000e2c242ae40078852251c16880070732037c3fd8105066a297a082c429128e0b44003839901be13d426c87fb0a1612d4256844b01c2135c19981050d122e2c5a18adf0c860cac21e89f0820b1a340828b4915ce159c195843d13d90416094856706560412094c00b04b204a2199cb9d100e0ccc5c84429800e251c27a8399097612fc26c83170992131c3448687096a12b431a8eb1088d0e660968eb1128e0ae400382bd09ea00340938399095a0aac05e840d83f601a21ccc9470572001c15e84f50e5e003409384c9098e1a2434384b5095a0acc1558447017a18d4125813b01ee01a219ac4d909ae134c0708b3f16ea2db419b83338ace04a217ccee701b1096629d8edc82531a34345868913ee27d42cc8972820b1a3434482bd05720acc1558b4d14b2190c19889f681a710e41c940078d1a1a2c09483330ace0be4003850716da0cc4532400786660be40948567025a001c198830b14c9001e17a833305f214ac09480070ace034c09682590a161324345868915e62db426884cf167e2dd408284c50eda1c9437582cb01b60eb42cd8b69142e0bac1ce42f982520ccc2b3850b0d1a1a2c17c8b6d09a2141c83b8b3e85f3001c0698689097e12b417c82d106c22782168c4bf096a0b4419c42f9800e034c3458689097e12b417c8361142d0be6346868b0a0e001c0698689097e12b417c836113a50be609483330ace292405b856901a604b416f850b0cfa103417c85cd1d4a249c39a8b910636198c21487568667001c069868d0d1212fc25683611425001e09682590d1a1a2c2d680070666136a003c399097e) (ReplayFast.packedGroup 6 0x10b606780cd053a13f4007429d819e033400841e7969613dc00b40c78c8212f425782b70552031c33d86770c22145c2c1863c818f032406681e6807312bc06482a9019a185c01c8677018e079e2f185e100dd031e01c84b70562185c32b80c90196031c0f38089010e187442841e78c2e12bc15486770b9e19e406780cb0e0e079c216829d010a1f6c1ba836d10fe154443b442d845a104410a84b70562185c32b81290d0210d421680cf017e032c26082bb02821a8426e87af1eb217fc322871b0c8e02143ed816d10fd191e06780c90fd205b446c41e7896e0ac430b8657025208b425782a90cf219dc2e7864703cd1c1e06480cb11b6021444041298192032c0944647819e032c14e808504fe1f6c42f83750aa621fa14ec0cf01921fa41ba836d11b21544468422d8192032c0668819010a207a0f3c299053a10d421680bf08221a843d781e6818f185c25782a9007219dc2e784b70562195c06780c9017e130415d80cd018e3d643ab822d11ae20144e0882b137e26f4340825b042a10440b68647015a1b2439480b104631ea40498f86845b033c06480bf045a08c412c808311ea23dc3f7870711e51d5e06780bf0196033443e8899112e1f8440d8895045a08c4383c681042a10440b687290c8f1ec40f3c6430bfd031e30b84af055200e433b85cf0cf212dc15886570192032c26e80c7046608b4118864703ce225c04188f483cf09642e780cf017e032c3418215082218043d287ad0f621c1c3c487290eae05044118083090611fc3f0888f1126079c0b2855b0bd22172411c537019e03243f78a1502ca23cc2a988ae8eaf14dc06780c90d3e020c3f78a1506da23cc2a888e68d3f14dc06780cb0fc228541b688950aa2223a323c4b70562185c32b80c9019613e4323889889f3020c22f88f684b3032406580cd1046020c40d41418d06085420881410c01031e29b80cf019202fc06580cd11ae20144e0887d105626fc340845f042a104430087ad0f5e1e2450a89bd0aa226bc241836d0d4100e625b82b10c2e195c06780c9017e032c26082bb019a0edc33f8259168a235c40289c110fa20ac242845f169219bc0b4816d02d6059453789bd120e03c48058f5909f213ec2aa89bf134a26bc2088373005a1d5c063869f012600e2337c0cb10fa12dc15886170cae270422f825b0192235c2428283019a20ac06788050cfe02fc26082bb136e1ca43e987b10cde173c5a689bd1eb213745b489bf09ee26941b9840f0e352da625b82b10c2e195c4e080cd105610443218602969b02fc394878f019a20ac0678805097a0adc1ba8a150e3613742088613137d26de06488d7090a0a0c066882b019e201433f84bd056e02fc1088209042a08344838989137e25b45a589bd06ea2d343098b150b9e17944da866f136e10044c54b4d89ba13f42b889a50f1a103c3504b4b89820aec27c8f58969312dc15886170cae032406583b704b22d1425784c1057614dc2bd89bd0a760d844d740c1807a1a7c06040bb84123dec05d42598192032c30f861b04b12d1606480cb0c3204a609488dc968712bc2608360967f0ac415d814a96672b4c1988a5096630f847da47bb8a2608cc21e8f9f0cba1eea593c23d032d2c7628c8560881310242cb85fe963319dc7e1867a962f100c23d84a4962b088c2dc861496270bc41bc82f28a47148c2d241cb84ca072a588c7610dc52c3626c83c705b92c2602a808703112bde1d1805c8933126433b4af3875a2d6a573c1b90b0e172a56fc197042e0662488c28501da24444854ad7875e0e4a562c50b0d292a6635c86e6817309dc11c8f6701712a5618084d10a052a4e0a180d686670adc06482a9019a01a4199806a951319c42ae4a8182ba158253ec50b2085299e08085048ec70324066876294cb190c7674a5f9f0e1b0c38a4a5b84b6193a52cc4cf0c0a1412525c5870329292608080168c6318c433c4a478b2208fc31b4a39843e085c07e4a33836e3d6a155c461090e0aaa514c43b07291f260078015070e1f2250dc015001e10541c382c0942f144c81f4a1582da0dd42b84a13842a104403b8ed90079283620a83fc941700ac13f80ba851308542ff40678b26019c0cc8289017a0fbc50540678b260a3c03380bd141712341d04a0988760e4a4fbc4cb01fe03f40ca8199050e05c410f81b503a5106e20d841305e127d61c88f19059527b6392877489770bac25d82d908d205122bfc57f20063d624f5c20101fd27a635e872693cb043400949e189b203aa4efc21b1283003c3db894093bb195432c84a708ca19ec31f49c9939227664ec835106a6385a4ecce29069a38724e9c297093202f24e5c4650cad086e10d80fc939331e4638834b18e5270e08784d301d204ac80049a189ae1c4a4cfc2e1072918ce24586330ced265e31c863f0b0619624c8c49512ff0a4433b497d8ac605d47ac44bb8976123c0a28413058112fe24384be92e70cb41644963892641124acc4371f792556835864e92a710dc1c9494f80e6013a4a6c11f01d1252608f80ea928f043449c49458842185249fc469058124e6074826501d50d061fd806c867b0d04259833c926b17b42f984170c2924b624a8678853f125414f492b844a01a2493c3e11455248e0aa817f01f524860c089171eb1247e28c85628ee71e7c3b944bf882a12fa48ec3510645)))) (q (q (q (ReplayFast.packedGroup 6 0x3d4c38a86c7046e3e1437789a504b2241c03c89b5018e196430a82d109ba13dc08389bd01a214a40a5893284b302ec1448255018200e412c42898192235c065828304f60edc21a898884ab032c05d887d0192235c15884b704aa096c4b6866905a10966066882b019621f406788050192235c25e80bf05423d4c3638f85046e269434580c7136a102c02442378d8e1ac4207845a818f16542d882d108be193a060c0cf100a05ac0b68907169626f205dc039019e032405f80cb04b202ec04182510fde030424d84a1093e102c203840f082223bc47888e111ea031c0a883b7046e0a24394816b02da228c32288f2851312f40648211041a228c45f85b90d1508de25e82b701921f4c3e2866b0b9e18442ca85b10d3d054625e84af056e0aa42f0861316321842063c0c9019609cc13c88c9086a0eda060c0c90176020c06787ef04a2096401c82b7017e032c15880c7114605ac1088237076e0304479868506ea054413988c9086a23d427082891dda00fc02280470d5a22fc34e86ef0c0622742ca80d103a90a26108816b0192032c15882bb0032024c1598f8702961b1406886f111390546108816b0542054435882888183033c06487ef017e130415d857b0aa2120447388af06da2acc13a8a41018108de12c8211019e032404187ef02d6094405f84c1057619fc13c81510e520a8404987d30d6200fc24e83750cda23cc29b857a818f032405d8083019e1fbc12c8039017e032c15884b7018e08dc14c8209042a083446488f5117e2d2c4798375086a0edc2f185cf0bca23c423e866b0fa21a8427c86698b6619622f1c0c90196020c21a83b7019e1fbc1ba8251097a0adc05f89db0c263f7c27c88f70c7213742ca8b9f0c9e1f043e187890d42199450a4435897a12bc15b82a90bc6184c58c8fde846f02ec04180c90072032c11b827504e609e445788c9076e03dc24088f3086a23dc33485590dee12bc15b82a90cee081c2c8863c8def19c428e85271d822de2334c4af055219a221ac0f7056e0ac425b82bb0cae19643148153086919a633d86790aa716242a7c51b0c79120626082bb0aa615ea11bc0bb0106031c06780c90fde00e405f80cb0562130425b82bb046e05940b688af11e6153c2bd86450a6e15542a988e111ce0edc4cb83730902195c33684f9131508de05d8083018e033c06487ef04a2096401c84bd017e1ca438a82a10f8a1b0c358845b11c219a445f823711ea1a2c2ca85b309f21a7e32788f6846f02ec04180c90cd222fc12c80cf0fde02fc06382510e2a1b0c15086b108b6238432288f30e221c2439487c5056212dc11b86590b7e01244774669817e02ec04180c704a21c543618fd104b101260248f86846f02ec12880830072032406584f911ee193c2cc85290b2a22fc1598765030608da322c4c1057613ec7ac445b86e610267c38289812600fa063c0c90d0a1a0c4798b4b11e902ee12c80cf019202fc06582b1096e033442587e104ee031c44c8659017616cc2d8886f00be2244126820d0096102c521815110aa2d2c44a816d14bd05460b58a5e817712dc15880cb018e226432b86590b060324425827704b2130415d889705723d6444a84090c5202ec126886f0b7a133205dc0cb019e1f841ba816d0822085434185950192212c25780bf05521ca438882a10f621bdc3588603051213842e788550cf6191405d802b005a219414f888e817714dc06480cb109602fc05d815110e6116c43246458196033c3f080c9109602cc01e445b856e0aec07b84358f56049a204c0cb018e226425b82b102d3195c32c858302d10ae625b82b10cae19642c1815302d3146c31f4153895e0aa431488131631031e06480cb109609dc06787e104b213043208253018e225c10a8411081218e415c84dd02a605a40b2816d10b6219444a85532015054e32086390822085434080cb019e1f84064884b095e02fc15487290e221ec439f878f0dee18042e7867b0a6e1a7c75788950aa2154c4478865090600b41aa800502a50ae632082150822102431c86810196033c3f084af017e130415d82a91eb222540b683750e520a843d886b10d8e0ae43008eaf0b9e14dc33d42b981960aec2608f59112a137c44387c5019e1f841ba8411042a1a04064884b007202fc293851d057210d432784a50b2e1664059876d0f523e1c35e8ef2886b032c26084b708b61b0444844098d02032c06787e10192212c01c84af017e130415d82a9081219dc1db8485086a13747ac889502da159c7a444358192032c42584850d02033c3f080bf086a22540b683750e521c6c3d8864b0c0510d606480cb1096121434080cf0fc202fc26082bb0af614dc33687cd0fa21f4c34e87290c06059432588650d4215541b6888e88131a0406580cf0fc200e406480bf0982173c20484dd0c021e943d887c70e5205a40b2816d10b6219444a900b0aa614dc33483b68813173c01c86810196033c3f084bd019202fc26084b705763d645c788950ace05b426f84e10a4e14a4394888710aa0ae442d87d30f6219a42ff8409041e0edc2ca889110de1d9416783d30b1a06642f489cc818f094c34086410192032c4258277019e1f8412c8039097a0adc05f84c10576031c31c83b7085a3d643098615171e22542e785950ace05b433487cb0fa63e14394864f041a116c43785b91121) (ReplayFast.packedGroup 6 0x79a04cc079045a00fc3838411017e03240658095107e11640a9803b076e11dc11b403b80f208b401f8707082208540a980c90196025441f8459019e1fa405f84c105760264252803b0af6084201dc15300f208b401f8707082203240658095107e116405f8099094a1b2405686a10f5e085406787e909820aec11888d104aa3d6424084dd012e22ac301812902ca00bc2cb845b0076234c0b488cc84ab032404a815300f208b401f87070822032c41f8459017e026411bc4a5042a033c10887e88463054c03c822d007e1c1c20880c90196025441f8459017e02642528215019e1fa402482118c8e079e36480ad0811026603c803f0e0e032404a803908e610cc218847511aa234402488d90132079c2ab821116f202d633880b48423032417588cd09be2daa05ac4bd095e0ac425b83fd0b1e18f405a839e83cf12bc15481078cf612bc260835b07e22d9a04cc095019201e423a88d10092191c23988d5045a00fc3838411042a033c3f480cb107e12bc26082a909ba026433d85cf0c021ebc11b88cd05d640ea060c8130cb218f204cc4dd012a032446c8079045a00fc3838411042a032c41f84590072025c094825b0132165c2cc85270a52234c45b88cf01820aca024c4c1057615442bd403f82a6032404a80790196041c01f804908e611dc46a8151076d054e06480950072032c15884c1096e0aec342867f0d02293446c83b711ba3d640a98658807f032404a80cb107e01e411684bd056e102c203840f11a623544668151076e02c43238169007e184c30a8b150bca16c445b88c70252095c023820d04fa1d4a01fc0b10c8e032446c8107019e1fa426e803f0d621e342b885370a762d0c46841698192033c3f480cb107e130425b801b0d82233a058c4c1057602c2083c0c9019e1fa426082bb06ea0dcc46c88cd016313dc7ac404980f203240658095107e116406787e9045a02fc26082bb0d4212943e186f3015a1b2402488d91eb22d2c27b88a1119a05ac108845a809301e406480cb012a20fc22c80cf0fd208b401c84bd056e0ac426084b70aca05b402485950cb2185409484dd0a4e14a446782b30162234c06088b7041a116c36088cc81830ac426084b70576052c1a184d301ba0b3c28140b181920ac415d859d116e052c06880dd1142084408340498192032c41f82b1096e296c46e86590b6216cc46988b7041a012204ac0b1096e0ac40b480948177146c4cb40958182033c0658079010a1f6c05d887f06ea05b406480b1076e19fc04a8479045a00e405f81290c72115c5cb8567171e10b4383821508221c6c350864d0f5e180a060c0cf019601e404287db017621fc1ba816d019202c41db867f012a11e41168039097a0adc05f82b1096e14dc33687cf0fa21e242b884dd018e195c09484570d42104438380c10c29031e15884b70a2e265a060c5950f963e143e880bf0196115c32786a104ae102c43385b910f102ee06480cb01620edc33f8095019e01e40428479045a00e426082bb019a15ec7ac853709ba025c33681290f9a1f443e984570d3a02ec0f387068177033c06587db017e085420886030d4219341b6872910ee05942aa885e8163025406780cb00f202143ed8479007212f415b80bf09820aec058887f0af63d6424085510a96025c42f8877017604a40b2802b06da2a7c34086711f862a6c3088a970e0e17e42fd8928816301e406480cd0162031c0608706818f033c06580850fb6217c1ba868508f208b405f8411018e1c5c36d8a0a818f032c15884b708ae220c12a86568163025403c8085095e032c15480b10cf619e42e78589018e1c1c11884571106095631480ba846301e41168411042a033c06580850fb60dd43428479017e0ac425b86a10f5e17fc2ca86590a9d031e06480cd018310d40a8806e8163033c06580850fb60dd43428479045a02fc2ac855b10ee00b405d80b10e0e054443d8407133902c620880b08177032c15884b708ae114c4418879016b16a432c40b1819e032c3ed837502da1a1405f84a5015a00f204ac0cf019601e404287db045a032414d8283016209fc13d83b710be21c4240843510fe1c1c1ba8a1280f3032406580bb11ae02544de8079050609fc1db848112a101e606580bb10fa032446b84c1057602544de857b1eb2025c168825b08be14dc066882b00f226fc20882150182033c4028039017e02d41db84850cda1f443e986a10e520db40b289af0aaa254205ac4c1057615ec06788050192235c05f84810aa225444d7816509060db438d4099959e180a04bc2b1096e199a04ac0cd017620ac03c89bf0822085406080cb10fa033c40280c911ae02fc0b68375016a025c04a80991dd902d6066882b019e201406488d70162284a04bc0b506ea05b438d82a1012e1b1c7c340b582da02d405982a10d621b1c1184079818202ec066882b019621f406788050192235c01c84bd056e02fc15884b704aa01e41088209041a241c4c4896d169610d44de83b706ea121406386590c221a2c16885cf134a117c2078540818f033441580cb10fa032446b80bf0b2a16e42d989b505a211742058954818302ec06488d70072032c15884c1096e0aec342867f0d0229344de83b705a218a42ec8f5880f302ec14482550182033441580cb10fa033c40280c911ae00e425e82b7017e0ac425b82bb0542)) (q (ReplayFast.packedGroup 6 0xac4024865700722bb40448f590af612bc154864315ca031c46b86190176237a063c4af01920aa430e861b11f202ee33b854b1025022646c88f30c3a23f2024c03b019200e41548089015a012424088e90ab602ec14f4049815a022406480c7115a012445840c7815a022401d80390192032c15884b7019a041c28b8129012e209447e80c70cb1025e06484c105763d642a8809711d904a628b86710192291425e82b7019e02fc15880cd0c82117c12d863d0b22160c3088ae50252154446888210fda23ac13a8165042a166415080b1117504a612d845f056e033c06480bf0562033441288d90fe223ec13a8165042a166415088c101631b640584107815a022401d8039095e0aa433d80bb8b1202ec320854e81772b8428580c9019e130415d857b0fe2196c2a1877f0eee14bc00d8a50815b0ac425b80ba811300ec01c82b1096e022405d80cf0192130415d80ad0af63d642408a73020e1fd401788b4820f0ac425b8662815b033c06487f111fa18a40568079116102b625b82b1019223f432c80cf0fe223cc06688250cb6032c0a680ad15c2031e04c85a91182017c0238aa4815b142c2a2877f0eee14bc00d8319179d022601c808915c22b4c1a88a728113190431c8617007212f415b86710a2e18f42c885830c2229cc064803915ca00ec52280cf015a02243f488d9005e120445540ad819e03243f788f309022aca044c25b08be0adc06480bf0562033423a8089015a0db40838481103a22cc20885990e32031c454410784b6117c15b80c9017e0ac4066882511f610442cc87191182031e77c80b1839e011404e40ad819e03243f284810fe1022612d82b7019e03241588275005e1fcc2cc87e7039e01143c1803f8da61c2411c403b8072032406580cf09820aec41f884b0fae00ec426857b1eb2025c428861d15da18e42408551011100ee06480cb109620fc01c84af055200ec01f88510c3a2bb431c80958aa619ea01fc03900762b842b382b915b900ee06580c9007200ec01f8850811320e44228079805e29ca01fc4b70562195c28b8659019603240668817013216a441d884700be012c552403b8aca0324065884b107e00e425e82b70c8218742948aed106e18e433885170c7a2ba426485910b061844572884f0b3217dc41d8add0eca140201cc4bd056e033c06480bf01960ac425b80cd007201e401d8089010e205c3eb803f109a1a140b68375012a02b429b80b1076e031c13c86570cda21443e587cf0f8e115c1298f850f121c5c32785710822165426e8615109d02c60568537012a032c03c803b0112033c06480870fae00fc42683750d0a02fc15884b70162041c50a878d0d42115c2298851108e195c32c86290b51041e03c803b0112021c05880ad012a032c06780c90fae00fc426837502da1a140668817007212f415b80bf056212dc15d84dd020e173c338865710a2115c12985290e321d5435082b31f0a1a7432785950c2a213c10a84e1041e0a8441a883b04e603743b2883d03fa049a083c4dd0162032c06780c90fae0dd434280cd102e12f415b8613109e085426f8841019603240668817017e130425b80770d861d5422a845310861b0442340b5800a29da056c0ad019601e401d80890192021c25b82b10cb2214401f884d0982149c19f88428163032c06480cd102e101c208884902a2213a056c095019601e401d8089019e032404387d7007e21341ba816d0d0a033440b8039017e1654056885108ae094c32787c30d42102c2038411108e212442785b902a220ec1db820d094502b615884b70cae160c05685bd1e7102b625b82b10cae02540658079007602240648087007e213405d80cb019220ec25b82b10cae160c06787d706ea033440b84af017e0aa433d86290b9e13342d485af108e017c4278453009605042b38ab4812b01e401d80890196032404384af055211cc23b8433086211d442483b7108a041c06580790076021c04480c9056212dc04a8253049a214441d8659013316f42d54095807601e404480870192032c23b83b708ea21142ad883904ea155c29b80cd102e11cc4248151109e085406787d7007e21341ba816d007202fc75784df10820bac05a868916c603fc0028b1a807f01e401d80870112032406584c1057615ec01f847708ea0edc2a88844807f01e401d8089010e025401f80c90196130415d857b1eb2025c428825308ae1a0426e80cf019a00e405f86a1094a1d543e186f30d921cb4327809910820bec16180ad109e2d2c00b40ad8b2a032406680cb102e12f425b82150b2e3e1c4d188468133165404a80c90196130415d857b1eb2025c42884dd019e1f5c0668817056e0ac40588645109e20d410a859902d6227441d8f8701a201140ea4095819203340658817081e104442080b1109d00fe01d80c900f2022404380cb09820aec2bd8f59012e214412986810a6e033c3eb80cd102e00e405f849d06da0dcc42288410092155405883b71072213c13c8165042a3d2201dc0790072033c06480bf01960ac426084b7057608b404a883f0fd2054c01f8707042a00ec24e837506da2364468857b0092155433e8537076e22ac094828102ca096c7a4403b80f208b401f8707082208540a980c90196025441f8459019e1fa401c80bf09820aec01d83b708ee1a8425287d1013215ec29b866d0536) (ReplayFast.packedGroup 6 0x16147e542978a2e3cea144c50f0e1d04260aa810885070e2449040f1882203c2140c4d715cd09fe26a83d105b509f62c983a084f7146454042778a2e2a2213ac4d3111909ce2c48f2484b3162439942578b0e1b7a12ac15d123d094e2c9902a84a30a5c24c423988421a2a11bc2290b9908c620b8690845f0a2c319422d8b26066210ac4d905b108462c98196841f0df4021420d84da0826235865683cf075c3a6416983f605a40b5ca39032905a60fd8195033209740ea4165896612e41bc82d905ae13541eb4153889e129c226415180f624f42e980688283081407f41318b1a07fc0ca41298b0e1722087c2ad055e3a6a083c48b0cf103c610a8600818f067c34b839081831a543ad85a4817f17dc09840bb8a220d7a04bc58b07ea0e8203cc0cf0192239c408802b12bd00ee2c583f1074100e632e85de806f00ec03c80cb00722ccc15884b714a2025c00c888910ea00dc30b861d0cae222a04bc03900f2033c5998803101200dc06782b1096e185c30e8657101900de01c8a5102862af401b82b1096e030201dc03700722b4c2878b330076294404b8aed0a9e190429a877b0d523b2418f8023005a29ca04bc039012e2af405f8079006e2ccc25782b1096e0aa430b8657018e02ec33c851901e102ee05d89f10c3e27fa078c0391666025c55e8ad30a1e3b3c01b80390c862b2457240c78c2e12bc15489ab1262241405d80df1e5619e2060caed0a36153c3d58658817f040406780cd001d025e03c803700722ccc15884b701a2025c32c8ae50a9e2bb43218b3f1275025e0688079006e00e459980970a9e2bb459f89371276187449840bb935a186430d89a68173133c30284fe8163057407d40ad899e1814280409780722b4c2878b33019e0ac425b80cd0c82195c29a877b0efa1c94375808915960b2406b82f51491022628d89b880f3130425b833e806f00e45998ad3056e0ac426084b705760aa401b85890b02162c32b8aed15ca2b643218437012d00de26580cb00722b4c2878b33007612f415b82b1098212dc15d82a915d201e430b89970b0616442c786270c222b6419f80ad006e02244f88459111500de572864b006d02b623c847f013b0d94190409583c63b8a01bcae50c9a143c04a803714a1025615b80cf01960ac43ee8803101609dc2cc82390ffe02c43854037806e26a401380b8806f2b1c5728a45056e02fc15885f90bee166456e80371dfa25ac56189c3039900de13b803681132b945998a45019e02fc06584c1096e294419f89ab111627ec406827704a217e401bc0370e1608e203cc039166612bc15884c1096e0aa432b8aed0cee01e4572864301120cfc4ff40898072190c59984c1096e022430f833f1355022601c86431666130425b809680f312bc154867700722bb425b82b10cae2ba456982b7057616142c38ad9158e10dc044807900722ccc26084b7012a186c04bc33f13e1025629b803915a6143c06788051dfa19bc561816502ba03c2044c0391666130425b833f13e501e6265803915a6143c59984af056e0ac426084b705760aa42bd8ae1011219ec4cb865715da0254572858500f10256065803915d21974599803b148a12f415b80cf0b2a190c0238611113e28f451b8815138e093c00c8a3f0ad217e43af40898576143c15b82b1055216242c58aed00f32b64024c4371d81011e2868a64807700e403c808900762ccc31484b70562196402387ab14a2050c55e4047807200ec569850f0c823b3a01dc08900f212bc15480950076025c12880890cb601e402480c90072291425e82b7017e033429b86710a2e2ba431e84c90b22163c2c1861115ca011c56e85f70ade15b447a88271202116428e89690f36176c83d8273041211cc203871a808f2b941288565019e032406684dd0a0213fc05d80ad11ea209c46187f308b2011c50a86d7013902ee26e8ac7056e0ac40cd8765039e0734022810f158602ec0f1851f1dc502ee06780c9114e1f8c05d8a14815b033c06480cd015a23dc3fa8829118a285402380bb8f1a1b643c140ad897a032425b85270b32165c45c8afd1179025e03c8097019200e415884b715a602b432c80c10176233a060c517065626e456540bb8a2e130425b89b9067102b60648049098212dc46e8527067e233a04bc08900f2012401c84af05522b8433d856715ba146c2c482b1096e0302044c0ad00f300e406484af05522bb404480790cf2025c30e861b11f1025e51688d680f3032401c8aed0112190c57280490a4e12bc26084b7055201e405d88d7119e22ac30c809711bd02ee25780c9098212dc154861d0c36239445788f9012f19dc2ac809680f3032401c8aed0112190c57280490a4e12bc06784c1096e0aa4063861d0c361fbc47288f900f219dc05d88e6818f032401c8aed0112190c57280490a4e12bc06784c1096e0aa446b87e9119e186403c88df11a219dc05dc557012f160436a4089819200e4576850d096e0ac432b80490076291425782b705760aa447b88dd08b2187c12889030cee022404b8273045e232c56385e9139a2b6421b8ad2812f032406787f502da02fc15086d9013e006400d8ece8113033406488290412085446584351201012601c80c9019e0ac426084b70576012432b8aed011215ec05d88f711ba1fd430f89030902025c03c88b481770aec26080c9096e))) (q (q (ReplayFast.packedGroup 6 0x3ce20b7c947153a043459680fd01d605bc146864690bf28e400347ab8a361eaa42ec7fb15e9088e2e585c304461a3a42dc001189d01be037814120b6125c822485584663bf2428c6410336172a427c2331f4521360008c209097000461a4849800231c2423c1a11b65210e37c875b16b521060008c90907f10e42878eba907b00046e8483b89920fec2f7483987e20bc22e9c1030dcd07be0f785d28a430eb429046ed84661bb2342c33702861a12037c20507f6416407e800d00dd20d61d787ee905709740e74829800230fa413c50b1d2520960ba84da90470bcc1a282fa9043142c7a8481f834e0ed4345481d941e3eda345c32d0d1520661da8ef2902f144c3b647cb8a1e1f2a3c7c1431d561e3c06d48158a1e3f4a3c4c19d0f110a2619587251d920a241644811865a0b32379c6f303152036289880b86a23b32404c43906463cb456b43f787ee20161ac82f29007144c26241f182aa07c23abc1430ead07c60ad81f08eaf0cdc049875705991ffe2de86368feb0eb419581048a8f0d442a3417582ea3d3a082cfc507be04123f9cf110f410fa61f483088fe3066c77147ef8e961c9c33447ed8a160cdc0a190428fd3398c2678e5e8fcf17bc148892c8f5b143c3d647e5890e111a3f0c4390a1e3b1a3eec3b107251eb619587ac8fb70cc4755903706411f4e10e86148fa313242638fe28f9f143c3d847898eda3b8c37587888de31bc43b647cd98d2135462e47cb8a1637da3e3c50b1c911f161d790668f871f1426987c28f8b346c2678d1e8f87135c6c047c18186031402740f181e227e403b47b585c60b223d8c439098a3b3478887af85ce1de23d6c4390f6a0eb406947a9866e1a2e3458ef28f4b000c626478f8d521ba23c6c09101151e265b286e68f070eb424d477f876a126a3bec50f065641523b4cd05099e34023afc4d709aa344a3abcfa700491d4e0a18f7c8e930cdc0a180248e7f19c431f47339a3e13646aa472d82863daa394c6b50df11c8619b871e8d2705f410746278a1a1a4c313471b801e1edc00a45018eb61402388c15d15391c3e338815d0e5d1c2e19b8ae28e0f050c0ae8a848def000c61946f3811e1b3c38046f18dd61b9a377c3b5034e11e2373c19d01b11b7e28689768db7000c0028c5c8db310943a485a480c70e8c03146d78a1a131236ac0ff043203ea369c20516a91b160cd80d88d8300d400846b380e6014a23fc3ad033e11fa358c1032111031e1d680c68adf0eb42b74685898a3a9434a87250ed63b9c34282c88d5b081407e46a1833a3b8a34fca9900a51a760d0805288af10e4287832b08ae2a4234bca1d21111a46287876c8d1727a41664685946a14ca13bc4c70ce225f413b467d875a0ebc67d466f87622d5a295c2f71dce3ad43ac80d715c614ac275466d8912412a144ca0f051105d67c4811901f603f411881748cd71c9478886699fde0b2a333c3f31e9d198e0e6826700b1192e11186148c8f28e40e946458122023231cc76f0b490306321850d018118d621c877905ce0c8a319c439093d18a608080d88c4f190c311461d81b614d43b586e489330a34116448583a207541248217045911fe242847f093118662918c448c0332641da8c20885b075c771440f881e10b22f1c2850bc517e626485f886130c2417845ff8dd6053451180d88bf30f9420d839c8bd3142c1958fc08bcb07bc49580fc8bc70a1c07f45e182021aca0f8c1f103a50f7625384a907b91766338863483e307c42e9c11501f9173661b8c3d069630d22d9c5f7193516a61ce85a9074116c628584c48b570334065805682eb0bac0ba85aa8b331664613819d18f516ae175850706f615542bd45a988c20f722d0c0d9058f0b1c3734295852a19e20bac1750a0d12b626484c704de12b431b459d8dd61c0c2964599833e069c60e4597833e14b22b8c3df1e9d15be3b482ca8ad3046405844e59dce3ad43ad80d9059613942d1456588720c82296c56501b1031e0cf8391018e1d047738eb501b614b41664565820240bc0c3455996c203622a9c1fd032915462878f75152115160ae81408a83089c30a453f83f6065229dc4f10bdd149618282ee8a47001462545218a16128228fc0051921147637480d88a0317d42d1431b86560c6a27cc0810029002e0cf800a89ef067c80a44e387ce0e7225dc24904211286262872509761282270c4610581137e39384a089770f7c5ab44a58a1e2caa251c34520b5128681c82ca87b70c2c82c43d987b612c41ec4105820a255a24fcfbb064112760cf80d88937143c195871e88f3121423c8499859a1c9c39186eb0ede148c06d44798a4a148406d84790b491216775876d0e3e1dbc37585a50a5a036a241c3a30d1912062128ede88bf10dc195845e88ff149429080db202e11e63b786e688ef0014634445f898a3b243928eeb1e160c6c4cf82c888bb0bdc833445b8a1a143c6544459886e145475d44579ffe1c82229c4370a2a3c3a227c10305ee002a226c50d19651126119843b1e0510d62248036886308cc21d8f12885b30941da8cae881f0eb41d78c268813040c64a43b78a1e14fa1cbc10d12810d96285891486bf1444271435b82a204ea04cc0991fc10ce6285839685f7143c78d42d186d22c5a15cc10d13bd0ace26b8910853f136425d429b806e168203ac68300e905961bb81648533) (ReplayFast.packedGroup 6 0x10d2042c0cb019a01640428032810700cc06580cd01060164042c5ab0746066c06480cd00d201ac0eb83df12b5020e0198183097a12dc1eb8085155a2a941a18ab703060ac415b81cf019e0334554819f01060eb40508aaa8fbf0c047a047d989a2299a1a1c7fb066502160c182b1056e073c25b84bd07ae00cc0428acd15ca06841d880cf1002032c43684c1096e0334528801b12e202841a14085806602140d08b5d0fb2024c53447d98342067457c84b7097a0f5c3ec87df08722dca3efc0cb095e12dc22388908fb312dc25e83d7075e2d1c1818144810b060c15882b7039e12dc25e83d7019e033404183af07622d1c0508b5c81070324065886d117a02140418f12806703240668b530066075c03440338306032c06687d90fbe00cc55880590b5617044538434806700cc3f18187033a21723f1c0cf019a1be4773800f0ff604043738af48fbf2d040c184bd056e033c06582b1096e2e041e987df1562073c58081a1076a1c0443688010e4a0b3400d8a608fbf12f425b83d30196033402c47d9819a033c05047d78202422221ac4af086900ce0c18332805b0324066806900d608141fd8b0f000a2d4a00ec0cf01921f7c00e802d003e1f8c01987f6805b033c06480cb0fb200cc3eb401d8192032c00e802d003620da3efc7df003621123efc0cf01961fe400f87de90c70014590435386a62d3c4cb8b5886a70d341a98b6e908b03240658863005621123fecb0b161e10e45614079819e03243fe8078932f0d2c1a88a82914312bc25b812f114117660018b20879b16242ec43cb87960f3416048dd89a623724c5c58d032926262c38ffc92fb11a41eb410b821603f24bbc4d10a091ade0b880ff0526074a190c3210e6a1ada4b5c1b909ae04a200bc4d9023625ac00b4911865a3ae213ec48b04f922fe0fe817088d7195432c844108d62482347c6130d1e10741ce417181fa05c407f44198832107c1ce464b8b1a17b44888417882e192a2a9c58d0aa51d466308c670696317a06fc0dd01be172a38cc5171f7d1156147806c847f08fc38e443f887e356c45f8e5c887f10fc738843d1ab910fe21c84371acd0e2618c84550e321d4421f435585c20d52052c0ab014906061c4818092db051c08d80e88567161c0dc82b292d705e4074495f80f602aa4aac07b00ad0f061e088fa8e530ec40d08729160122161d888851de5222e1d8888a83db07b40d7819492a305844f549418746016a3e4c07b0f9102ae02b805b08da02aa49fc587032d24ee230848b058101060208123062a005a472cc39193e10f4659415f82be2392499c933126f24dc21c843b1c9d24de72b843d1c8924ce6ac8d4f086e3532498c92b1a46346421b8d1692573d1c21e843b1b71243e4878497208a03fa494cdd9066e2f92446c88d1c0634b421e8df2911b223421d84371a5522364468d369243164c1cf455586f6155482340e78372135c073491f83fe17ca48ac3f503fe01c2488c58d03fa17ca485c6431a3d241e690865d1a3924164828ddb1bc20ec466f4905920a403c6724905876a0ebc700422183d6088403449038b260652480c58d033123f623880aa81f307ec07c41818302010a159c2b3032d23ee2c2839e91f31084306427384b20a5c139821d09a218522ecc5170bb112fe25f82da91ef0cb41904621886e145431045c5842e08742e248f58a1e3baa479c7791e5a159225fc2dd097e0e7a478c489058123be08085a091db0b6c16c8413127d23ae0a180da91d3048451947a78392242a301c603087e1d443d3487f899e21fa256c2af09591cce3af873285730ad415c45c3899e170a473c50f206523960ab81d282ff05fc2bf470f8a361c3a470c6890e5d237e1d78c22870b0e1480548dd824203aa43fcf89061621fa46dc001195123660008c5891af0f84162c513069613145ab872b1f2a0b1476e48d585ee234e1f089f4818f0f8406348d18746172a061c5f50a0901460618050818b0ebc1724051818a014230fc61f0a85233e0018c2e88b30ebc22c48cd9e1e10dc6d5457b870215ea14ac0ff0bda17bc24882948af705fc2bd48cb800a37f2464c3e10721231e0008c9c918b32ec2898ca890a30e8c42845c38b0218142e148c387461604428ced50f720624428862291830cb476042e58d2a2d5c75a82e4917f10ec73348bb9b8614446de48b98cba188245bc8990a2a362a12bc1f904ad22d6248867491673c3456b48b18a2a1db2457c3a31de522b61da8b5a9157145421448a98a2a29e2453c5831e710c261f583088073144401c44df875a137a452cf431e2d225e3818896914708cc5048f011ddd22862238036913f06740c3870310691ca63948052913b1c0c3f748998a2614446b94897875a1fba334c3ad0cd122560cf888291271d3c1f14429886e10a4831488f8a2a10dc794456f887615ba21ac2a9096e0ac41258434911b10e46fe488b834210c234fc69f01b122260008c72910f142c74342c7858e1b9a441c59d0ed922063428bc289bf067c063859d07be137a3f3c7e70bd521fe30280b90a0a05fc7df484f8876213a01cceeb0f3e00e243ec14915d505be3fd816e90f7000461b48798b023caa43bc54d0aae160405c8605114921d630285ea90e7000462648718b223c8a437c43d0641219e0008c9e841b172410685c490cb146c7d946478b22)) (q (ReplayFast.packedGroup 6 0x11861ce841b85e62c4c244846108360aa2145c4cb05e617cc24a828b0aae18c2210c4210c2112de2688f4f1f5e1b747c4841308d2123c25b82a890730c0441c425f850a03b4075821904bd238626c816e8d831b0401048bd82ca3e5a421c1a110864052382c1a707221d0435a8ee700a6422403981010e09218607d83130dfe004c1c1874a8e8b1d1439a8fea89c7123c43043bd877a138a450c58709aa172c49f805d04c623f218fc5f71285063e1a88513065a0c7a0c6c18d031e20ca448c1f704860642436c87d01d603b40bb81d290c70cb44dd486185b20b6c1bb832881430b3c03d80a1002e0e0c021485f80b6085c331485d840a0504822807090a7067c23c483793d608041498068870f01ec17f405980f6016c02c8a39106d0c5e6a784d91a310bfe00a800f070e0c5a0e6c07b073e0e7402d805907de099c23381cd043e0bfa422c07b0cc7198c02d483784ce073230ec33702861872413c4251d71200615782b503991ffe1fd820500da08dc2f747fb866e1fea3fec50d104d1fee0a18f7e8ff336b40cf8e6c842b13241fa82150d191fde1a68a1e8fd727bc2d147e387ea0fcc73247d59d6a3b2447347aba0a2016229fc15d11c21d32125c4c904960e8229ec07b099214f429f47a18992131c0c687fe8f3b019c48a47758662011a004c25d050a00223b1c6710a2e157a1aac36906a91d2e0b980428e8712241b0422789a23c2454a82271e0e3cf239fc3f90665105620a82a8807b2854429803c803300644c447138b0a0f241ce46b789de3d62336c197040d17e621182290c210d5623d8354807b0dd401e45d981fe0a4c1518171147216d40cc858701fa01a403d810d03a916d612e828703a516ae0fd84cf0b0e0bac266433b851a0cea29eca3903f606cc183c30700d10ff624983fc8a73124c03444e186ae0aa222ac4550179130e669819d1a8911d6682819d1c550e261c4819d034e38d21c4cd0d033e33ba0b6c47506ce0e2201ec16d007913061e38342814b01ec02b826b014912fe7b683f305a612ba238c07b00d509be088811503a502a6238826f015112f62c485170e7d12de1bb830d05b112d624782d906ee0cca257c39d0cda0e8224fc585078a0d0a21ac30b00251036156821f01550f5620983fc879710dc766434386860e721a9c199032a178c12e81d28567132475183f30495006600c82b28687006425f433b8032217a0afc01902bd0cce00c88ec865300641e5431d803224ea183c0190d6d07c600c81f085ff006450d42eb803227da14fc019053d097e00c825e800f006400342d380320c1a160c0190a790aee00c84c2856f006417f42b1803212d2154c0190581074e00c81d2853b0eb424f424b80320bcc2448b13073a17e4270422f8b6a107411b861503e601b210ac20501fa17bc27982270b6a107430a41a98f421dd42fb81a90a724104273810105ea03f417881d707be273a0d4c5f70f421dd483d85db07be075c17880fd05ea06a204ec515086e0272067c1ff1201033600c846107aa0fc458988f105e5032e2898b2281930b8c76e40b589aa1c4a059c4d901d1026e1a58f9e811b143c18f40839e421cc203cc5890bdd01d60cf85a0806f143c3ce40338b2209240cc402b849208b200ecee72111006e19282148033007400d840d00322c140008a8280330334064801b00d60f7c0348763095e033c26084b7088e228401b8249031a04d42d5829d01420bac19d80190056293a00cc2b705620aec154801900f2298c52e843714d900b628c8f04803b000c00d840d0169006e0168a55005a29ec00d84af096e00cc223401b805a2c9406780c9019a00dc1158ac7003a2bfc034820500d6075c59a8a7b07be020c3b18b2908721de43a187450f361b2c39a8f17011a023c04d80b301962cbc0ae8079068a0c74194801b0bba01d43ea40cb86a20216289878a810700b4041401d805a03bc00e40838bb229ea017c3af0ead00ae5438a7114fe280c546401d8666218a00cc0cf0192032c00e87eb0056249400c8860805700ac01788e2806700b43b185d8805b020c3fd8085005a1d8c25784b7006600dc2258037084a2a0c5a7850f045e0d4c766422f8a360ac415d815d029604ea019c085005a1d8c06680c900d60fd4541806903ae020c25784c10456062c3808ec9006610941178b4f06ba09545ac8353129503de0ce8ef2806700b43b18183097a1304019829d01ee0c5a041c02d03060adc06482a9019a020c0354085805a130425e80850ec6092c019c02d03060adc06780c905520334034800f00d60464019424b862e0a72042c02d03060a7404280f7806e0ac4154824b0b1e3ce4169839e810b00b404280cd019201a40eb80cf001e04040358183056e0aa41fa82070ff603dc1a142c7833a0b1a1a1c4af096e112c28d8b3f027608ac0c586f91dce000c53886e714e9021606580cd078e0162041c06900670fd4103402d80660b7c04180c9019a01a410284af096e111c01b822b019a032403583df00d2075c019802d000a1ff47814083897a12bc06480cd202100ce042808303060324066806903ae0d0c21a8033167a143c3d587e31dc500ce019808501920334034806b07be075c3fb83af07221d2c381818b045600dc25784b7088d1fde3fb8aaf065623cc55247f78a1e2aba3f1caab033a2bc21a1c1830112) (ReplayFast.packedGroup 6 0xfcc29ec3c70a7a0b724cfc5930aad0f5e25384a907ad12be26585608577267c15d84af05d924961e3892488c70f741e3846309123d72534c46308d20e6a415ccfd0c8633ea1eec3c707350dde1d0839b0b0a0f7217ecafb129a20aa111c4d50b0a088c23289a685ab0bf416a83771f2d1916322805c94cf0c3c1544a6582061b62531c50909990d061248199032e2b6c0eb834094c30c9402444858c860e3a143c1d10b1e121401582ad04d20a1a4ffc0031751017e03d805e904f1a341fa83a3104e195239dc73b13fd297e2c584c094bb05440c84a5b866e0b2252ac0011bc9179e2f3897e89f732cc0008e0282ff13ec0bf4a51833209740ca4a4f80023662210cddb05d70004642423183f60baa10ec231043a10841784535865614d2526c1bb127d193e28485eb0a021a521b5c36b0c9d292e16d897d05b1292615983f31eda1524257494589e22512522c50b0a1e3042443c50f0a1a221a328c65109b5290e0008bb293f708f44fd4677898e157c58e84950ced27ee132813a81cb051c07249f393f627ca520c005180127de26484c7047a27da51fcbff179610f45fd4a3d82aa17b611e81d2882f105c2f64a378992131c12481970c7a066c3209016946b19a4374498f931e3bea519c0011759263e17786930b75234e0ff817290770eb446947b782020e1a2a5c98f0fe6273a1a0c65b06a50a9603d85bb002a05f409382a5017905ce1a082371075003e00a800f02e61eda235c001080700145d743bb8b160e741d084cf102621d408386050776152c201831c847f11ac134823e912706ec44949d787c2275a4c8c689132128b60fe874c932326441794a23869a19221c3c3bd070d287633484c48d031a04341859e94370bd477d4a1580b6284e8268056941707ec0b54a03875e10e478e43c1814e119c1e049ff8e4e239a4d6c9ad032927ee10c821f120527e613780fa93ef04ec15881969247248c7ac473f878e0f2426d427789aa134413b84b904e51a8e0fe816a86a717dc830416b82e213240b5835289c7138c39f41eb9346074c0d781eb0d4527d60028d1493e7048c0e9439384560e4a1b2c0fd01fe04040a683648e0b26541ef870493e30004618488991123742222c51508891c161d8870493df422450e8fb493d3000461d421b844a086a4efc9df1c6610f471249df887210ec717436586ca283c19c481d958a3b8c3ac81d701fe03f40a68101103a0d9236cc1e3058d0e4e26484c70db20e4a4edc3eb055123be0eb88ee939b123c45e8360938f143c44149c187f626524dfc50f1bb101d60f180748f0f1e1c41047dd8872203234bc6970fb926f67d887dc937710e43ee49b7899e05d24dac50f14f115ee282857b09fd26be08c891702aa01ec38d40b98656255c16483a305ea02e2083c60510ea17bc14881068a8f0fec82d847100f6125c22a414f829e151a4d6c9710331262e19e833f1eb211a47d74807891e201a4b7c19704be262a4acc3c71e811cfe4ca8303117a1cfa1ccc50f073124b61d8884280931454024464b83fa192a48fc51512b122e60bb8f78914b144445c44e38606138a450c58d123d224e1e888a08637143c18d44ad855a12b2324c5150c9121d62c0887485270a4c14680688923123c2488562908f0dec2b140f183c603c223dc3691c3e259c6cf42e188f60b82201c31509fd0da61b4819d033e33ea1b4c84719b50aee15d8fc885c3100c17083690e2f224c38b47b58c7a122c31b4287831a20cc1428206800f0a1c003474f800a352a2f8c0051ab902e62e1896f017113f61e3859306850a2e1888145083e0042130c1ff0b1a033c14584cc80f3416482d83fb040a0504356807109fa0a4c2f8855b00f1017e0dd893f07921abc02f846704c11ade1988a7c8cff0bd419c46698e4a3c4433446558b160e8208dc43b114a2822072c11b01c9185619687b51db9183e0e4805c8bb307ec0b885d903a501e682d83fb00f224b42f845e38b2209240cb401b85ea006a2ddc07b0021127e26a849e8b5f1a9475a8025059a024457b45a78e9e1afa2bec5e303a5108e33f8f628453108c1148612871f067c1c745798afa0abc15a85790c2a12c432c45798b76169c2d782970af115f62dd85a70d6e0a5c2be45bb8b4e16ec2c0860e8b7716ec307cf59055e19522ddc5af1e5615e22d3c9ad135e184c30784b10b4e13347ac8579055e16ea4d7c2b51eb126b62d786b7056a183a4d5c6bd0f2d26a615484a909560aec2c783ef0741269e1e288fa92e309742f1817112e1269626884c0934706cc11f499f87da0efc154499d93de2d6a4cbc4d9036e097c0ca49719472074a4a5c19d161111f6217847d072914be287856d064e14ba2dbc4c90bde16dc0ca494385e2003407e493b89aa0f1416d492585b614f6264839c879714541e541ed927a01ec0f6853d0a72283416d44e187be24f21acc35909c1138e4ca84e305dd24761988a1e860f0bd41d68ebe838301ec02d81c703820c1a1e9c46d07a524560dd8a4a920306dc09848d5875a235219dc4c901fa03ac07d833b01d123f6243844a82c30584397829101fd23c637e81888fef0cac3fb48ed8b1e3c8a471c35106c9042e0f4810a917f06b4003486189723d2a318c11910c116d6289891c8aa702bc1ef807083db16340f6855303fa22fc0cc85b501fd18461f885578742))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3546ad854d1ad60bdc35681690202002c69e421383d6153410283fc81ab153406a8509074a35bc11888131ada0574286872f0ce235ca0f5c0bd1a9a345c2a68d710426075c0f58d6f0752356c1f0854b08c235aa1d4cd6f0a9a02f41d481010a3a08721d4c231075235b20f5c4b903d517461d184ec897335c410981d71a2e353405e80d50a1215341188d6d02ba02c408084b91a7a227c2d08ccd0aaf066c294c07b014a015c02d904d027512e62a682311ada02c40ae80d50caa07d42ab42318a160352109cd4d1a2e153405e821302020ff46b782311ab620ec17b860284630354284854d017a147469e816b099a164411843fd9a2e353410981010a9a03fc1fe8d3d017a0ccc039807b199a0ebc34f43fd8a9a03540b58654866701a44b1806c84eb1ce42a6423191321992109c0fd0a9903562a680d511c235342a682130da6035210ec1fb1a79084e05e8d71042635bc1d68eeb1e1608744648d5a843b02f46b882131ade1a5475a8eeb0ede0eb406a854d043a35ac5ad819b153a04ac550421da05a08742e882f504e9084e06a816d89ae05bc2a640d581aa34f468b854d1dd61db476a86eb0426165c6b740d58a9a03540b681698b1a04c40b481af036617620b6c16d01aa153411880b481ab05b468b854d017a35c41098d6f0bba35ac2fb8eeb0eda1a5478586eb0eb21b846ad87c31662075c199816b01fa34f4080838f01aa14a48204333999a02f41c5807b127a3dc429c83fd141a12e419946e19ae2084c6b785dd1ad605b437081d71da226ca370c54d06ca19963a68d6c8427084c0f545dd82da0fde318854c842705b426a80bd0716138a0b6cd171a9a084c0b643a5874a04042ee42139a9a19941fb8d5b042635ac295869487ef153437088d31ada0fdc1fd885c8d471a8c55c48d39ad6153410283648dc301e42a646658a9a04043564603823235aa2eec54d017a147469e83ed8b1a07f44d64213842604642a643a5817a153407e866903fa1ba438085971a79084e356854c82db345c05e8d7102da35bc1f68d5b074a040451a821287db02f41d6891a875302c42a643a5817a153423f907f1a7905b66b8816d0dc2084e5498bce82db1534080816d016235b20b6c0bd15a22b544698eeb098a3c2c3cf872b07da356c1f082131ad6117417b9055074a0ba40b68394842702f41f085950a9a137439c81d711920e542ef85dd074a0ea433282130c050fb64698d730b0604042a680fd03ae0fb45438d6a87db133c1f6451d875a067c335851c933f000c6ad48d38a9a19747758ea50f3e3ea44698d6b01f7040407d80fd029a075c51848d38a9a02f439c81d700720f7c1f08f4f1ab51c660e4827f001a1c623aec4d500f60f4416e898d00b6099c3ae48919df6005420fc07f14950fae180905885db0fec46982608143136436e80a102650a2e25c833e802f1364181813314960fac145841f05da005c107487b836e029457d486d8606193a421c1b7112221b238cc3d100b519562c38a628247048c50d443582423fc40c08434843316ec10c8efa8c9f16ec77d864f043305f410c81268c9f24f47b883f9054917ce2e889ed2035153643d8d2a87db3d3c7c4830b099a0f7c2848eeb0f3e17742fa850509fe048c2a6871907d912362c5868d040a085432a85f3091a1332317c64f091b122c317904a877707ec5aa43118776204c3178874856b0f941ee892508e213247ab848d06210a3e238807b127a0a3c10382b50e35181e24684708aaf27dc4fc44ed83364022230c6311a9a1bbc4d78ccc87db35b401c8d7287cb0f1c0e642a9a0362c4406c40bd817a07ae6ad8003186d01061f389a903d601ec02040bd9ad202f47ec8d4c84970fc41f683e509aa0f1411182d5055102f66b480bd08c213b4125816e88c302f45418d691a5613b46b581ab1ade267c2308d710d1a106c01d44619a7a173c53e8ccd076a210a0d5c58508c206aa276c3f31ad102f65448d3d150635a46b58d1707e6181c6b7819f09da0bcc1a282f10c22155c6b8858f1ae617fc6b68951100a02f4546c06b001a02c2303c4ed0496161438984cd199a14243c444ed9a560fcc08186071ade067c06c86e31dce0acc17887610d2a0bd428484ed099a17dc2c58d708c0f040c2c28713199a0b1c36c81d71ae217bc2f9868d16263a8c303831c95132a146b44a878d0a2f3a542c59314912a0e3338d688bff144405d85ff0ed9097e481825f042111e61d684788c23162c3084a81927a29fe238828f204a0bca53ec2b307e605bc49e8471051e081c53dc1bd129129de07d904701591f0e1f089b28ebf040418f45258a4a3452082cd170b2a1f0c3af81050efa3452292c00318590d6615483590a4904160828c2c94cf0d4417d4105978a1d7c0828d1d0b623b240c78d16820b0acc68c8d170a1e2f143af8337099e131c082800107460ebc6878cc302c205744c6807b209e27e2188c31114cd17063388259083a12622dfc4bb049200ac28d85bf0b823c8c419497192e2065253ac249019d1a7e0ce869e87370fcc1cd4415890e1052539c00318d5276e1a5906c917f123c4ed835c869b31041a68d708fa710dc21e8d3e8bcf11540354495892a179a19cc93309c610fa00dca7d00360ce224cc5eb0fa617ca131c499117d0826131820894e308cc0c44a6f84ca075415a814a94db) (ReplayFast.packedGroup 6 0x3bac3b782d306263ebc37f8003074600b42bd8c17187e17d40d387ea85a7332c6b18643034e40a47d7424d896e0b542f84235896e05b210ec0d5016e0b0c0058d230a2a08742b88d1b046a34440f180051a2a12d44ca82d30e6508d628a8d1b09ee347c775876f030610dc7528b1f0ed617dc55f8abb1216189c809852f0c42167c126865f0cc20e9c1d5870d046913de28a889705f3135425a424b8696192210ec0d51a46002c28a80b71a320be468d821d1a22078c1258d1f0bee26cc4b484f506a60f7c3b08cc30cb6241c29e892508c60f1c17a839d09ce132c4b0424b9a32092c4fa4223878a0a644d3822311f90be668c800b01aa348c28a80b7043a34440f182f91a3e13d466183c70fbe27d217cc2d51a310356005875909ee03546c181030a1e1db43758a9317ad035627b8759016e002c04482f901aa040c41480750a1e176e3b686eb15262f2206ac0d51b010be604485910a3600cc12481d7032e066c56d865b13d2040c41485f70bb60be43cc49e997a6143c096499f8746267225ac995060612d417740d581aa35024b1c50f068113de05b84f7096e0a7227bc0b70eb2002c4b184b7133e3ebc1d189e9143623d476a84f7146334ec0018c309437358c4f6c3e10a1e2d5a4f4c4d10c8d267e26888a692c71e844abc4b70be11e86268854885ab0f147d742c185aa0b023acc0b7001634842b887591a3227d468d850f0752347c1a08d11125a21b466143418a3616441a0424b84960a622b8c4b713e902de00580b70f4235646898d2712ae15c46a885150d2a3b9c08183fc8ae335646ab85151dd63c2c2b888cf1a95255e3d08d571a4e02dc6898d4f0e9e002c6ac85150cce35440818a4907e60bc42c282f5063e355222fc51508bd234e1e583451ff6419242ec51510b9233e1f09064913f227c17848c9865a286244fc3df20c915c62b89064913301ec82985ba90970e2c00589311095225e68a885d87c2418a425cd230a2a131476488f717891f5628a8f288f431e8405b8d370016145419587d51a5213147649007185d1f5605b8d370be6002a3d0c00b102a1762393c32b200d1a863508cce8ccb0cb438f45f38a2a3f4a1fbc22b027a04ea1d2c51520410b4e1ef89b284630cb4571421d8b260b4a0dad06707460e6a0d5cfd505f505b60028d6682d30fcc0d540b78e4e05b400580b71b06143c1959055098a28646b240b7843a05b40b4800b016e06d410080b7036a27a42ec8103000230fc0eb85f31fda152a0dac1b5074a146c11888150a1e1df4332423187ee3ada0dac1b50c8d02de6878d1b13ea0ea468f83ad046234442c88249032e066c5e28af3065a02da118c1d7125a152c66183df14fd087610e8d351af6152400282b31ac9087610e8d2d0a920acc394421d82da1f54118821d0f4220ee0008c388f430acc2ecc005109514761968ec120621c7a10ec5491af2191c10e851c8463002c1188d2d1a5e152415985618efa34a2118c583114e08c42ec41b58a36160c12481970336085c2de818d0f4206d42a7829102be074c212813b02f604f42b080db068a1ba4764831a8fab343c68c87598b1e0b4e52489f482db05a4169816d0e4f349c391c00118650a760028d6482db075c00587590a1e0cac432816d1a660eb414e8957084a1c9c39187030ede1f547748d248fab28dc32347a3800a358a3acc00b0a1e1a5475a88651676347a169c7591a4e353c00282d31a951d6600587590df634b23acc0bd0be212e637d800a82d305a425c8d65000a34d225cc16909721ca64678d288df7163c2a644b9801612e44fa874f0dc3001434fcd5f0a1e19963428bcc8cab040477d44b98972002c3a788650c0700142eec7831ac500562fc801489731d3c25c89f50bba136c01985490a39177600585830bb300146ae854d8a1e01ca28ecd5d1aea35e469f810305ee067c15444b9801612e46898d4f0a1e00ac69c81e30eda146c3818fb31dd2355225cc00b13ea00cc432850f0d2a131475a8ec90a3a12e413a8d788a3b34fc25cc58f11cd03560f180d511e909d60cf809482d305a400584b91a5e343c13a8d268973002c05e8d511a26040c230c50f0eda1bac1feca9317950fde6a081e307ee160c287832b12d23bac34a8efd0f363c2c75a822b05923fb43b843f79b02225c6a084f71b010ea608288a6874b34bc13ac50f0d0a2f1a118c2b31aea143c3428bd080e701cc34a421d843a078c0cf85a10206084c6ba421d9a7e084e159854882d3002c432806b02d2355c3c18d8c82d3219400582131aaa344c693816911e9084e005886500d605b4100c7831a6505b63c1882882d33b5427b80331a7101ae05e806a81ab3b5477440bd902a002a039c7d5098901ae1698d4e801715341098205001615344708d710426075c2a680bd1a9a03546b581691ade152c1ef83e11ab607ec10082f31a7a2a048128ccd00d601cc394416982da002a06ac00b13861532005c00b042608142a6400b8426075c06a8d6f1a2e153405e8d7102d235ac0058d5b07c2273c3d187031dd20872005c00b046234f2005c1691ad635c410981d701aa35bc0058d17033e061c37d879b1da2273a118c54d03f6084e2a682310cc907ae0b58f2e82d30fdc00540d5801602f41c584d5186e138c4cf400b8a9a07ac005820504e9002e6a680bd042635bc1d68d1703d6)) (q (ReplayFast.packedGroup 6 0x4e42c68131019e07fc094825d13a6054411081d4871f27a468d413981aa005426a8ab90272033a15ac3350be203c406a8015071e0ad4176c58b0d1a0fd41df83b907420bb422542b5871e005419a82b501e2035400589f51d6e0014081858b0d1a0fd41f285c11996358c6b090890dd6205a1c7c01501aa0d061e2868c866b03544e08014856b0ad42f8879d00290bb62458498856b0054078816d856a0bb2078c0f101aa005400582d501860fac0b642d589a20af2078c0d5002a0b540788956861b0c4c44840f181e2134441c858b14be3c1416b87a3061a08d60d38234861b331c0cf82358b161a341fa823485af162c1e2893b0b860c3414c839f08ca105216ac01501aa0fac3ce85f081e3346441c89f481ab035416b82d5002a002c0788d131ab2354469c851502061bc466485470e9d03c600a80f101aa0b54005884b066a0ea43704335801620540b642d785aa035400a800b05ae344c6ac8d510a2a040c34a8ee70d8a04c216bc0150b1a0b5407880d500160b5c19a83410a2a10dc06781290456196c7ce43419b0a363c1d6813105da066c2278d66866b0e2c0058d2312621f5468f42d785aa03c400a80d500160b5c19a8515086e1a547758ee71e162b5c098819b03763bfc6684335856a05b216bc58d0716002c6918931020a14542628ea51e222c7c56b8cc30376293411586230c82234478742d581aa03c41c5801500160b5468989331ab2145416b8d39066a35540cf85ad098a3b8c6648f1103ae13848324335871e3562188c6050b020cd418842d784c21d3a16ac0d501e20054005834105ae0f6c00584370a2a0b521edc00b0753128c1e5434186820e3e28a84c51d4a3c4458f845320ca0e8c1ef85c310ea190432d8620868305b4267887910fd0cd62c0880f10ee416a188d05b07f61f9a16bc00507b6359a16acf290f4503c600a80f10e9e18446a740f1801603c440a82d39aba143c14ec32b098a3b248038c3884c316340ff83fb20b214ec13041078b160fd408383a0846b0e8c31783a081ab005406a829d05a608d46a8810308c2002a169c3db0e9d0a7606a823500160a7405e86e0856b0fec0ff85b704c107ce1fd905902e609640f98944853b005406a800b017a180c05cc50f0d2a3ad43bb80b8846b344c005815387521e0c68f40d581aa20ea094c13103fe105c45040d581aa1d3c078c00b002a143c195882681ab00542c48a4881530fec82c84f104b1012e1fa8311074100560058015015234b40258d37111a34d428a8eeb1e1611144678d28816f3b4c16e404b802a1ca400a80b7015234b40448d330096343c18187050c9e3312054c0151a6a012c6978d0f016e002c0548d370a2a088c69985f701aa121469240d59a5e34d40058d370a2a3bac3b78275198a069c3219012815334d46978d0f0b1e143c1098d29011234cc2fb88f51daa146c1a08d25071e3b846178641045628844cc404b802a34d405b800b096e3ebc69483a3009627b4696404b802a02dc7d783a30626343c005804b12b224ec69b8cc51a6614540d387eb116217d437587d712ed012e3d080b6802b02dc00580d5002a364469085150096351c0548d8302061db477586eb1e161b9c66a80f11af610dc787906507460f7c03d875d10be24f2078cd211b06040c6a38d91001614543b686eb0dce3354231829c815336446a3800b0a2a02a46bd8437066a3eba054c4dd1b22002c28a82d51b1a067c1898faf12b20e8c66a87eb0eda13d410586bd00a6013620880f08097002c06a80151b22145469080b7009636340268d8302061db477586eb1e16422466a82751af60b4c14e404d8016145402680c31af5013626884fd19aa069c1898faf07461db43f586eb0bea1f6406c404b8016364428a84d50b0e08d46bd8153086e030c4498d8319aa040c229876d07461bac06c819b009a012c09485cb045202a440d4235878a3ebc111421d89aa0f4453082dc802b035400a821d016e002c11a82b507de05b428a84371dd63c2c24984f70206012419287a30b5a0c7c66582f507c23a7416b44f799a2357c5988d80892722c4375849301b2174422944938a2a3bac7858103119e357a233c21908cd0fbe10e8235001602dc06a8015056a21b41d58d8f0e0a335a1d5c5151dd63c2c169c303113d0ad626a82f902da012479b8452846b02dc00a80d5001612dc0b680c388a60e8c7d74015843a035405b800b002a08d41d580c300163f6415a82d30a2a35246c28a6519ad0b4e3b686eb0e060fbc0f182d3020633445808d8087df35046a286b1198d0ad6287876d0e060ad40028faa856b075c0f18d411a8a040c18f82b51ee20bd41f782a488c729b41f984631ed90eae10e80b701aa005411a800b075635f46ba8d790a2a22c4081831f0dd60bd48448ccf0c9e17c2233cf71127a124c15243ab8016143c3b686eb150a09d475b8103000a332c8448d6284eb164c1e38b370ece0fbc126c44b08ce263211ac0b709aa08d400284b51ab908d606a80b7043a088c00ac00b046a12dc1268015018735f46bc8d3f0a2a09d200ac00b062605b428a8eeb0ede22c437584d112b23ebc1d180c303c60b4c08080150a090b4e00282c71995030e6a28cc7034e42242d181010185093600582d51afa34fc28a81e3062609fc3504235801608d425b824d0be21454268859309fa) (ReplayFast.packedGroup 6 0x30c7738ed50b2e0b4a174cfd900710b966218c3d049630e211ac0031995086e1728a310072005411a8a0b03f603fc07e817102b60ccc10d8a3d03a61a1c03d800d083d0b9617380bd0072005400582e51a9230c47ec817f0fa620346a142799a46348468a8c2d1446346205ec0bd05d200e400a800b0a1e0c1c28d89b904f10c1e0788a30817b005403780bc822730fc6c3880306a23b2401b8bd4817b002c28780150072146c4dc82e9096e03c4183800b0426054c08986170f1225a4262879b1e220c0c4ca820105de0f7c45e82d3017a33545538aa3068a22fc1c880bf20f6075c0f083651dba11441d3836f08fa3a7a089c2010225054e0a98d78860f005407882130072146c4dc82e91a7e35143828201198d0ba600a82e9185a01bc0018d1485d300e400a800b05d21492176c4251fd22672174cd2105d2143c28d81831372084c68c84c51e22347c4ca820107be3ed466142e98a3626e468f8d111ed2258c68d41138306044a110c07b04410b9e00a863100710b9601c801505af282c25a42d5898a0f2c7888fb519ad0b4e261888284430e8c331420186060bbc4ca807b002201641fc837d0651054e0cf89c6822735041c4888281870f1c02c40bd99aa33444d98cd2807300e405e8015186601bc1104039817a00e400a81130a8a030c0054129868a0952061c50f0402030a089c0bd002a002c0378c350a8a299c6b040bd807202f40a986f70016044c0948d91001610dc28a84c51d9a3c4417390648253217412e4113802a002c094850f01e20f84262872b1e22235c001891b20ea0e541d1842505a630ec6188c3d022630fa169c2f720aa0c6417441138b06133c0898883033617242e5860b0ca615f414d420186960b14172838d1d99061612089f8817b054c05e8d4b002a002c34f800b186a299c2b48d60817b005400580bd0a1e3a9434a87351dce0804619835103090ad60ae89d484ff01ec0fd833313a906d61a883ca82eb046448b817506163e2426785550a0506ae0ae852882a700e41c5800b1a260d8c0a98930807306ac01c8d5d000630e201cc03900de00520d5c039027301cc00a40fb83fa00ca039c3f5091900e6005803900e6353c6ba88150efa3572078c59103f625c44e840738072002c07880731aae03ec6b287f7188103ee0058d57002a05fc6c48a67188101ce0788039002a002c28780731a2635643b686eb01f6352c0da8d53016230cc0808999152628fa07dcd511a26002c2878d590eda1bac4b4879b1eaa005411a8d3902fe354c1b2865d03ae0d4c07d85df1aaa1b9c1ef813880e7002c078850f0072005413f807316be0ad4169876d0dd6131476487250efa34ec473858503550b4e3be8d66856b13147648d5f0656401c61d40738016143c039801482ff0a7428c80b10e9a0574178817f1322157a14ec5190a7d09fe2878d1b098a1c948108d150e162f1212ec003188506ae0d5825d1ac509e644a8b8484bb067c31480b080e70fcc7eb8073121a2a3211fc441078503c62c7800b04261534078423596be0052110c0031a9505ce0cf8089816223bc3a6406b856204ea01cc00b00d605cc01c8d4f1aba35f428a829c807305cc0358089002a002c01c8d4b1ab222c437581b50403354c058810107f906d628a84c51d920d2c0c2c037179500e60b9806b0112005400580391aca364428a832b1882401c7648119016216c46c440398016143c0da8b5f00721314764832b200e15a448b814d0b9a02ec61e40399162126c3758703074615a469d81ab1ac2161447d839d084a0f7c7d1852d030a00e20dac50f1ace0cac2628ec9200e310a0d5cd3b1ac2358c0cf85ff06a230d20b9c06b002a002c3338d4f1afa145419585691aee286483c41398e263322039c3f31eda3f5c589874305ea06d2035c00b00d601cc1698d4e8253000c620407380d601cc078c6f71a9501ce00a80730ad23584061c003187901ce2c7800b0a2601ca05cc51b047e12ec0c6802a8113002c6898d190112348c28a80b91a2a1314764832b200e30b205ccd130356002a044c4b91a2500560058015011202e469b80f10252030c09c8d331a5e34dc21b85151582173c32181731a520884775862700920f2c3b787b906ce0cbc1a4862104f2108c2fe83a70b3d05ce1d48d368273135417c8d29044221e469840c3818634da094c0f1011202e468780151a5a04a41768015068203c2094c58b05ae3c144d28d33046a3312078c00b011202e469b80f11a4e15842f98d26820f120c22e40f18112002c05c801501e2349c0838d2908be34da083cd371a5e0c4469983ad086e14544a98741060e1d12078c0891a5e343c693800b017234dc28a80151a5a03c469986430f3a34940cf861d178d03c62c584cf1e56041a05cc0891a1e005400580b901e21ca428d89b91a660af428784dd14ea34940cf842d02e503c604480b91a4e002c2b080bd1a4d02e60448d2f002a02e416a8d268173002c07882010172002a078c5890a9a34b206ac49d1b1d022600583350112149428781030d2a00147738a9317990226094808901e2002c68d8d811a82067c1c7408982520ad407880d5002a002c26a8581099a142409c808910f209744fa81030bb6160426a84cd0a12040c37880051ac2332c33f827e84bb357c6c28d7f04430d2c1e5413985f20352094c0f1002a))) (q (q (ReplayFast.packedGroup 6 0x7c21a4c7f30ef10d061fa868d00da0e8c35943358a2602da194c50f016d0c6621c80b7816e3c3a188c34f08021c5a15dca79002909de09284f8815b29641c280ac84e7144c4ed4267833e0252117c4a5002908a60178cf4844f0cb478f403980720052089c4251ee502563b68ee30dd603cc06c40859f120c2c2dd86931df5019e1d7881080830d2c042403b86a2257201cc005000200e401d804100ce09dc11f858f18e23254081807b077a26a425585e707ea326c0f185a10336067c02d83c91931019e0208039000209dc638858f134a3204648823f00f60ef43d589a9175e0e8c1e48315065a326477d819f0bc1010601c8277008200e4033800101de325408184670f3a3dc4238805f05ea326c0eb83df1932406c3b989ce808300e403380408077000401c82bb007602540898fd918e2308464a81030dce1bac36c8817193608bc64b4113844e13447d78c71184223b41e2819d192e32642898ee30d2a03cc00e40958076000401c80ef093e1e8428d84bb006609cc5d7821703aa308464a8c9901260a8c15789fb04d2099c5238103050e049c0b18671045216cc42b403b800200e42c78113012a320460f8c6f0076067464681e3030e1be425f8ee70ba6321a04ac113012a000401c82bb0426163c6388c21192a0674188409582260aec00080390b1e12fc28d8c711842067404a8c99103e2eba04acfc31026325c64d85130129044e000803902262a1464041138576000401c80ef022612ec0cd831904e7019c13943198b1e3254188ceff05831bac39d4113800200e4077851b097600cc10b82c103aa0a8c15789fb04d2291c0b1855b1f12180408942c18a36163c40742bb800200e46488fd9000200e42c7803b194e308c64182bb18e606740f185a11dc6040c2848ca1101e1bbc65242bb950a00e2113c58f1e0a134441c83010a2e0b041e283b9044e0aec2bb8fbf0c750c1e28b8671108e1d8a01dcfd9007508be14b83f50d1a08bc12c4287824e1c6a139c4bb0a36163c3ce82b307e609cc438839d0b7e0a1a066c2af100202aa01dc03b07e20fa4066839c84ef163c75183f300f609cc221845484e70fcc2384041847e163c03d8a27008211c211fc58f047d02d628b8297016a09cc430827682a3054406742e98ce2162428b84bd05a718dc23286588073001401c42358a1e1c9a03ac1d70aa500e603a80390002324c64f8bb3060612dc655810315261ba41778ec9068a00da01cc07501de000416984b7007208d428782e917562ed408183030de2193c5d1423581de328463981030606193c82c8c230db2329a01cc4b7046a2ed45d881030a1e00e211ac23505d3050c28783310aca1cc43528ee70046035c01a81010d3508d625b8591046a1b8c37483030f363c4482c851b049200cc65381d71da21dc211ac23519410b4e6488baf0662050c28785650e621a947738eab00462a4c61080350202226a0f8cadb032d068e793881680eb01d41758a330002320c198850f0286159439886a51dce3aac01280db183e02440cd895482fb057c09d407585a6068c03a8a4301de00045d884390f5a0e645db82f510ca193a03ac1a305a601d419684a502fa000463a850f0286151c65881e30d2a07c4771417d8b22268c28d82490066065c5268adb042e066c14881d30ff60bd42dd817d1df50b9e0a1808280eb219c0d182d301de00042a3851b05ce01d47d98ca10c9e040c17a8143066e3e3a03acca718e6078c0778ca5075a067c03a895b02020f7c14742e780f6268c0c980ab194a066c23c41a380020b9c6128bb3193e1d5c0d1850f1d5640dc47b41a3885610cc40f832d15162a3c30b83b30a1e3aac0a186a70d521a94372877b0e62036c2998535006e068c1b542e780020b9c5d8845717450b9e252802f18450b960d388848133146c50280990a9d0b561d783ad1a090b4e169800108d63244649832d087201ec78e83a30f5612cc1cc82f511310b4e000846b1922324c610832d14050a561d7819d1f0509e64dc836884bb0e8c1c68644846b040c549415183fe054210dc337176507c60cd85ae8327268c0dd895e82d7078c64d41538002324a09cc0011901044e5d78c810eae308206ac19f0a1604b205bc3a3016d02f61d7866480731a5477382490d8a1c7200ac01501aa151400a803901aa0b9c12e821b027202f4005813702a6002c45b878902d6044c4b48f55028205340018c3b187a1734410416b916e08d417441378b1a07f40b580ff01fa2ae414a815b03e204dc34381930a82192c254867884bb149410dc01500de03520a9cd43186235243e9880c827304e406a411392d23d546b38d5f1ac630d46b0880d1dca159c1a8861e81ab0974173821b017a00e400a800b022603546b28d911af60d341e540d584f203540ae851901621d3408081d7058e143c771819b033e14a45c28235182d03560a988b70f121a547758ee70eb63b541698235170a067c774901303ae03f4321810101a908d63ae823485a70b9461a41539b0a30ec6af8a231ae9044e12e82e7043602f401c801500160b4c0bf88b7030612d4181899509aa044c17783df02a608041a282d485d313546218c39182e10dc1e880b685a7005405e82e704ba05fc0058931185a203468e425d802a00e400580bd04360b9c17482230a4a0b4c28a825d1acd0b4e0c186951dd6) (ReplayFast.packedGroup 6 0x133c1ef89290a6237e21bec047098e020c044874d016205740cd819d033e075c08083eb050619ac1d1835789da22043b44283898e14a4679410f8106011c036810f1bb237dc5f287ed1bea3d3c18584cf07be263c49489050f65043e0238083136e043c7238c0f09be050c19b82950ed2220c2e88720821f011c087804705061a1460842838106011c44184c50f1219ac1d184ed0fda2f0a087c9b701a2131c4418789033633cc03d8529001e0ccc08780aa8107020c25a804700da020c71284d909aa36e473e819f181a327c0a180db00023b9c6f98ac5088639ea041c06d008e38947228083079e01b4141806d02de36e41ab850906f90d5e036816f1b7214643a680b102ba075c08082c707d616841ab8cff0e4a066c17a800d12820b2a1e7c06d008e0a0c023806d1c4a020c03683cf0e2236e21e7c06d098e0df60ae8089033606742948cfe86af01b417782f106ae07bc4a888bf02b222543c48e7d19fe0f3c051898c86c3074c1a6c15b13d5020e023806d1cf63894722850b01060bd403684c50e4a296c606408380da020c141cdf300da219a041c2f105de123c036836106fa263c67f878913ca36e2023c04701060a0a14fc0390841020e18184e8808f0a0c181806d08463f9417782f1096a0a7c26a80831b4638c42218bf71ba60cc40a1834d008e38ca041c283084612d426a830305de3f94178829f068a01b422180830a1e0fec1a68ecd082210f40f18e96810736647008be7033e050c041803688870c0c7f282f1096e248c20f442d86a22d42211c28302cb0c0c03682f105de123c1b0898f02c910467758ecd1daa10f44958ee91d290ff617882ef09aa123c1b0820102c90e4628987870f150a0e4da8282829f159c0a743898a2a144c7494283902a0ff44da8283086a2a7440a814d00da394464288e302ba394a141c41105060e2403689df06c50e261418411071226d41c844218002116a1c8c42300da0e4428a82330842318c77e8cb0884308cc21e851508650e4603684fa8713104414189b500da0e24659851500da0a3c5d94389871201bc0368dc91b8e10ac1bc8dc4871310b42108515046610ca1bcc1ef12a2056415783890e9a0de41c8820f105d10ce7758ecd0d9a00c4047442d887a108603684210a12144c749815d0112066c0ce85291a151086036828f18290a0e208828307fa10844548c8e884329e428a8a5487fb01b4210428380de10440368937085a0ff453c85090e9a05741bc89910abe0a0c417839086f30e241bc839087fb0ff453c442d80da321470a806f00da395c28a8e550856394c7668345071110ae1a887ba830b091c0c2442387f6208a0c2c15d0309107e3a680b104f601943498379002110464da8410882b0334112c287044a1c6a208c81500da10546d4850f0d223a94375873508221c1c5fe441782020faa20acddb007236a2208ce53190a2ff4198803a881b34245328e8287df078c1f78efc87fb14542898e5a86b3042c1ac43f98a1e14721cdc39b11750f6e1ed8d9687ef16141e4868f0b8d0fbe11983ee877b13642a443b3876606741de43f39bee19746fe43a984660ea21f8c65d1211084e1968a6a82d32fd471387ed1b4101b6542806d07e205a43088ca682d30fc4109845b00da0fc4639821302d23184654885500150fc67ec800100da084c0b48dd91bfa0fcc17882f51252401436b43ef9d1613d4684435983ea0d6213ec8b504fa19d21f5c6e90e02035c1fb818a87d3067c321861c87bb067453843db833a338a1e8c00119050f1628887888787318401c8c4c877b06846cd43b399b2067c67343a98a2a3b5a1d2c233087a1bca036c2131fb201b422d84c51d9201b47b69021068a00dc5d6439b8a2614546e543778a2a2312036c00100d90dae321853486b304240e981b1047a084215bc43d10190ace0188f9e82b3074c0ac89f885530d0c0cd899e80db2a14036428f865a3f1a11bc513112901b603681699eda0fcc589839106c21d0c24b8fd906ed01b6308821300da199c11b8169102a0a3c15985f70a1e3db41a28fd705ea25a434a8ecd1dba1d843ad842509ce0e6c1d185270b3d0a3e6f1825189b212d2074c7c901d108de70485151fb240846ee406d842618440368e0f074a3f646f1406d851e01b428a8fd91bc901b61b5876d0e060a3c333816904a208dc15482b303a217dc03642519fb2364a11bcfd91b9901b61f9819f1dd2075c4cd806d04a208dc4c085d712f10ace7ec8de085530acc1f982a9124a0f7415b82f285530ea46f0428f86d6199c81083f30a2a0dbc6ce8dd505e220140b482f511f238340cf85f7055204041848359051e2fbc53481d1065a25d21d4c64f051e0bd43af42fd89b20bf21c0c381131502a605481f2874f16344b7407980f21ffa112c2250819012e2c5804a84c7098c10843a1854627da1ccc15b14790e3e38c87a6820b135c082421f843e22e21bcc379100d082e28a886e8073034401c41ed83f607b2026c20b00990dae7ec838f07e60dac1798b130e860d84487837788e20dda1b5c38f0cce31947048ddd1c0a0dac1968be8871f199c1f982f305e20d1417a838f0723201417880b1001a179a1c7ce091bba14544318be887131d344c88254870b08cc3c98f9e86df14542898e0a86d700ec1b4cec920f10d9e1d78910869b00e442d41f18b22)) (q (ReplayFast.packedGroup 6 0x10dc1968f6f1fda0272023c02f008e05bc00a40478a1e011c0178079002a349c26b87f51a6501e60178015153a043407e81d702560df2023c02f010601b400a804709ae132403c40838a1e020c05082f5061600bc03683171a5a35ec0828d751af225a417d8a53017d0286178802f00da00544c98d2c810700bc0688014808f20546ed402f808e00bc050808304a23682041c0a1008e05546e880391c5e00bc041899507be3e6c5144155805e011c050808311c2368403684e309aa38ac382820119d9028601789c1014200bc0238155096a136414f887282ab011c041802f014212d425b80ef060613644ca84c507be3c44514864f10e600e42068e8c821f03bc00083c2814300bc0238083021e055425a40178142005a0aac4b709b213546cb8df90e0a21b4671410f860601b447084e308860ff2017c047005e31cc41e802f008e043c6d08e13010605bc54e84d702ba38ac2908e28821f00bc0238889008e00bc709817501a22fd40b48143066e38a4058810102223e3c2bf82f5083e0bc2017c047010600bc087815503520af482c854705ea07cc28484cd0b020004654856f194907ce833800111bd06a60aa810f008e020c13381a9086a21ca0d4c02f021e0554023808304ce07cc0d481e310e600046508ca90506237c45141f3808e07ca0d4c10f03c6011c04181550352099c0178873000232841418c23125a32944d882958a16328a141c047010601ec43e8a8101560f7c0e4854b1949099e0f981e304ce08cc21d88a30892000437983af07be02bc2388c2284cf00e446d41a98352043c02381f31dfa08cc46d41a9808e020c0878155005e131445380010cd232920c3c50d1c9d055602383d1021f00bc0418047050614240aa810f0352365c0c382bd20b226846fe82f50ade37e20c3c047005e055408780830352365c1418dfb030e37e44538304830f10d46fa83ad0cd21e540c38b5a8353011c01781550106043c141850902de01bc15881751b820eb43348dbb0f2a06a45ad8dbd033606840ae852919b90556141802f02aa099c0238083052a0c162868dfc852b229c23f8df884cf01bc0178267114e0de444342678106137c03680d1008e07bc18482670b3a20d43f782211a09099e0cd847500f613b41e9805682ab011c6ec806f008e376401780831c9a05d47238267114e392c0f7819f01a216743cb815484cf01b416f83391c9e08cc1334283805e020c0238283052a151c03782bd19c62f946fe83af0466046a14ac02f01060a0c14a8a1d008e020c1588be51bf2365c39083a3075e338c15cc1c920110ac6036816f1b8236fc45389311b8608cc7d183791b790a561418083143a0a0c023829500de03445f290590a8e0bd41ed87fa852b0a54041804705620ae41bc8dfa857301b41bc888d0dda37f2158c295008e020c15c82b11d16213c74242b99bf63a34119843b098a1e244418f0f0d9e3c44683819b04ba0e52158c283008e01b415883f3111a37f41198f9c856305d40f783090106011c30984c51d4a1e24441866b163e066c1d185c709da19046818d090876229214ac283005e020c02388a71bf213143c488830cd617446824283805e011c6ec810f0506011c44a8e4a8507376403682df114e0ce4727823304ce21e472481751c8e3e4c1b242679c9e37647268fa306f239220f9c001194d061e0cd81a101da0294671410f9bb205bc6d340a981222632017c047010600bc054829f030e043c2ca8873086a000422d8bb11942142c19b8ca30a6207cc1ef8ca7150224b4611410f808e043a0c3c04707a200ba054c02f0106011c1e88a1d0152011c017810f8002313426b8ca48153011c01783d104ce011c01c80a91e9e0c2c26783fb131e0fbc74440a9808e020c26280010cd60e8c1d78ca10d2a3b9c02383571dfd00be023808300da043c0178dd90612061c6cb843509ae37d46fc83ad0f9614346fe80a91bf6183419e89290bee14c44f383df15020f620c3cdd9079e37d414183ad033e19a427284310e021e543a081871bf90a0e5f280d1061237e42868143066e37f414a8ce308ce0bd418287fb03360c720c3c3931dc100be2638047010626dc0178283057201bc0f7830912a2184c0ac82af030e02c40ae8379030a04ec412857f04da0ac414d841f0836171a15cc7111b4d0a0e0178083008e1f1c0c3850b1b7900be4db84c70106011c017828309be1d34058815d0112075c080811503360fac33583a300de0c244a885290c260de40ac84750ca6171a141c02f008e1d34058815d03ae040404482c703360a0a0aacb5b07460ec44228cf2805f03444db8083008e0ae426d888702aa142c522802f1a05055618481ef00f6263c41b8305063a071c0e9815513f10c7603d84c9098e14a4055805700b604d41998653095a0c7431e42b9808e1f1a087c047021e0ae46ec8d970106011c26b8411943a37e215cc4c7008e26dc15c80b102ba043408a8da717ba01bc4a8830906f2184c13781850276209413682b1145e1c8215cc9b70106011c2088187084636ea0c3c4d7153a043408482b90256056c07e81d31542075c0cd81c3030e0b5444e44238106011c2088dbd098a19ac1d183af19ba13b440e4411936e391c6d38e49153a2074095819b15410df63f88aa0821f020c023810f06fa37645f283cf0d0a37d21e7cdd91e9e) (ReplayFast.packedGroup 6 0xd4a031ce5d0a2639aa012c06302aa029c6d28dab004a0bb409640259b56369428d8cdb062a057468a80c31b5a163c0c28bdb0276024c196813d004a1aac39d40c39a2a0de466d40a782aa36ac0538dad093e36cc0618cdb062a143c0f384f4814f05546d58c4b014e0ce4096c1a91b61029e66d83151f7211ec6d98d15087222145ed406382aa029c0318015034606ac0ce812d192632445d78439038e022464c8c9709aa0cd2096c015035606740968c0118061f740448c04825b00540d5819d0259071e21c82e48357146c67a8c2119ee10e44068cf904f202220d1c015093e11ec0d18c99035632420d1c1a30b1e04b46008089180a205c40686bd0e0610947f4894a825b02240f5812c834733d46108bc101120f4c67c40a780c6029c5d78bc1033a02245fc8c0114ce3012053c0a7034633c400a819d0f1e38da0d1c015034608a472e41a3834606743c741a3894a33da053c1c7002a029c1e081a319e2067404981d11c6e28e419e81cb02860cc442c41d19c6e0cf419888688347068c2c78c211922067405441a3834633d40ce80891cc2089c2a441a383a20674196858f0e76050c37580d7020202c40d141d18b1e02a20d1c42d19f102a63a9873a814f00542c781c708f6074467d8e3f1cc632643458093065a0e8c1cf8441014e21a448c886b01120d447394063805e02a41ec81a300c608dc3ae8e62846f067c2ca807b019a1c6c080811501b2168433186e903ae0e8c7888ff31279018e00a843900c608bc1948c98845f067c0d5c089046e325a031c0150a3608bc21c807b0eba018c3ee819b035639ca117c015087216540cf807b00c7033438d8101022a036403186628347397403d875d019a1fe438d80890202068c73540a987b202a40178bf9180608bc60042cd894e0f7c2f340a9815200bc71b81c70352398c2c18e611e72089e3f687e8838f067c04481eb110507060a0820500f60cca054c15507b202a46408e39002a1f740d48e3c8153005405484a5192502a605481a982ba24342f2851b12a206144fc85290276071c79a40a9865a01ec01a8e6b0872089c78e8e730746070402d81d7033606a201ac07b065a144c1a8818f10c61cc417a86a51d6a00441668035074602a401043d9847e152403d89af0e7e1eaa1e9c351123907361d181cc80b30f1c1588058879f05743a680b103ae04042ab85a085830b045494393865a415a1b4c51d1c21044e08986ae86cf16144074349850636c218ac0671b610a8e357862b07ed07ae287850b1cc107a61f083490bbd07961f087708237019c6e2409d865a0272087c3671c2103ee7648f110f5e3e7a050cec91e2218d2041c11914b20c5453b40678a6e019c036828318960c5c033853716be046a033c0670106216c6cc40838a6e046c04182490b22146c0198f390d4607a4419871d0b7a03ec0ea408380ce313c6e48db906a234641b48f9e80cf043c00a80a100ce020c21c8001183231241d78911174d043e28980838106043c050c5370236020c0f28067031a02842898d96814314dc0f2808302360054033818d1b26311466c80a106a220220c6c51b0b22092426681eb0d4605d44198651032e16f47f040a18726020e04180a100ce0632050c873010714dc0f2811b0546144c03380a101060054289853718920d4451583df05e6243c7cc40678a6e019a1c9c537023603c46cb43919d9200ea151c067073624c4151406780ce07921bec0bb141e419a0c6c18d11b200040b1c459189102866ce816301423112130c093011505b6130816c86af161c51241e585060d5c0f2437988ae36921abc35701e2046a0f2c1e51b290d5e1418dad1b6e144466d83571b4a0ebc4664357850636b46db851119b636ac21b8c4b06a226f46d9832989aa0ca208dc35700da0a0c08d8da51b560bb65338c4a82370d5c036828318960c5c1ab806d0506312c08d86311b5e36ac1bc858f00da144c24f8db308f60bb4406437980e636d21abc02f050636b46d58c4b06731f7468a411b8506046c0368d9f18960c5c141806d189601cc141806d1a2a36dc6da842b1b550c5e0008d94823700bc08d42a399ba22cc6d3411b8506336c6cf8db71b5a345411982a31b4a0ebc08d8bda8547312c4458db30876144411984d51b5610ac2da8351062e36d20c6c0011831058e66c83af1b2503ee28d82a3055e27ec134816301f60632141c2830f4a0d2c289800315dd0c761d68720862f1cdc461891e8617045c1b04309886e295c79b8f0e860b0e8c21288fa80eb01d404741ed83f60fb403d81ed127a14e41ea42fb829a0e42178c49f078e01ec1f2898d0f56132423782dc857b00147ed42b189aa1614260429f8006311a141c00318a5080626a80b6808f060c023402f840205a40aa802f13e105a60b48155005e349454e815d153a053421a8d411a86238c61842678a1e1992100c02f001507ce181898e8353050c4fe4155805e011c0054127824e1a6a023c04704a205a2033c30300da26544e682ee808f143c017804702aa06a4262872503e600045d28067182d07ce017804702aa05a40d48eeb1daa01ec2a38a8107be41d45ab83a300b6066c0e490151b1906a6036883a82d300bc00a4155808e00bc391410586620122023c815008d02fe1968048808f011c0178d2681430d4448f4083851e2ef422c8bde80f3)))) (q (q (q (ReplayFast.packedGroup 6 0x323c6418515098a3b246418bad002a0cc4105407580b200c403a8c6f004a02a463c8c7304e62eaa03ac03500ea020c10a88ec8107020c01a807511da145c2c7803100b20094058815d030a005408081150232044409d816109b60564347829b035204f4132826d084a035c2e386e907461aec3928ec90596030c171831a810700d403a88ed042a020a044c5170162057408c872e810700c402c803500ea23b428b80b102ba022408a81190e5e136c0cd819d0546307a03ac083004a0164018803500ea163c2a48025006200d406a84cf01ee043e65a8ca113b62ed207bc6951d4a415475a873511ce0cdc5d840d58062016426d8883135e1662061cbb101ee308a041c031018501d66448c830a261e2444a8c1f0226322a01ac0350062009403a8c751862020c0548c7f18e614543d840a98a2e02c40ae818518e6040408c813b18ee04f41c98baa810730c463a8c7905be31cc4e48513124e31f4489814105f631da03ac031004a020c03a80a90a3204a2054c01508b602a203ac0830062145c09480350106009428b803105be02c40ae874d030a02240968101023204ec0eb819d0e4a3c4409e80d70dc61e6c06a858300ea07940d48c2881ab02240cf80d5176e08c465b4083806200940418015013a02a407dccad193e23947b940a99dd63c2c76a87b119520f745388a090ba2308a04ec377118a14446514083806a00c401280150106327c2f48cac8107146c04e80a90e72075c2c1808301861ec47758ed7194e3c2c3cf822b03c9030e287829481531f3c6518ca10a161a145d8409d8f9e11fc6524035806201640128c6f190a30cc0548c8f04660274644874d006a320a054cc85013a322428b80c31906143c050409d8a161ec46414059813a00c40548c7518e61a4400a86ab013a00c402c8c1d1d562eaa054c031013a009461887cf18e50276054849f006202a404e808905e2166206ac1550111027604e8025006202a424f850f1d4a1cd444a8cb9069600dc5db40a9804a02a401880fb01aa043a094c74d016205740eb810101120b1c0cd8529184903563a6801503ae2ecc36f81431966280406a410f995a144c1a58ea50e6a00dc5d940fb804a02a43e7801481ab3ee465740a98062027400a874d0112075c0cf86df194a3ee4654409d80622ec465181430a163e040cf819d194a1d74611407582ba146c2c186710ec609541bd835d091212441e688750af217aa039c19f14e100d607d90728063000c012c031005e345462580251b6e367c01a8031005e367c0128db71a2a312c6d5807b015236d421583490e9a24340eb8471070a1a240944035862a1d340eb81d11b5500c601780311c2e00947118d3b087a00d403a851518e22fcc039815d122e1b540e082f11c2208844884075805e00c46388035004a2fcc70b8e231a7633ac28a809300e602c408080750b0a127c1b44075887a33ac70f90890dd21b3c76482b3011501ce7118e171a7610f428a89d91d9900d6039802f0062009470c8c711c2e01d47088e2317e6027401a83df1c3a243423840759c4618c40da8e1d121a0a742384073805e00c467580251a7638647118e1717e6145421d81c71c3e043c28a843b040100c603a802f004a00c464e8c910a2a01cc00a82331dca326435783c90e26121c1264073805e00c40128c9d00ea30846488515002a08cc21e83dd0e021bf47648b1f064618941a280730cb6326c12a83f1192d01d6017802500623274648801500ea2eba054c141040a0cca03acc93086e14540548c8111ee1cdc3668ed500e902a621b8515045e080464c4031805e009401880a9002a06ac06a82b70466145477281e71ce605ce1e486af00f6028e4c687ab01461e0206acc0b01aa39d40ae8917038205cc73c41c1853a1c4a06ac513112a00d406a41ab9cce06ac0f38e60835708cc28881ab1dca398a0d5c6af0e2610947d187e2815306ac0548515002a08cc21e8432815306ac67e80a9033a070444a40a99cf216140ce849f1c8602a460541c18a26022473a41ab9cce072c67a40d59cf20ac472140bf878e2cdc26482dc8063009401781ab01aa00c467b81e71cd6023e21f880c806300bc0d580d5038210dc05f851902ba02c43a6810103ae0fac00a86cf0466023c0188384817f00bc0d580d5038200bc0da8c0519f207ac05f8e3c83d700bc3ae82371ce50706012802f0356035467e81c11cea079e28c83ce838339c43ee801481ab33d406a8519121a0574044819b038201ec238805b09220f5206acc011cc2079c06a8e6283cf398467a8c0103ce26bc72f41e78fda1d7471b41d1870a00c41d241cb833a02241e28e60835700bc01281ab002a10fc11983dd0e021b3c7648f17011e0acc60041ab805e00946058e67033a050c198808901b639d41c886e8834722b44d5881882ab067c65240759e1608cc21d8a2900ea062a096c519018705743a680b103ae105a012c025005e31c46cf80c31c2204b470c858f002a385c5f981551c3a02c408082c082ab063c01a873119d61a94755412d9b3e384469d8e1717e610e41968f1d075e33ac0a187e10e623b9c3c285ae8187009401780c31c32127c70f8e171b3e2fcc0a183311c2e143c6388d9f143e3e044ec81a912cd030e012802f0a36030c4dc8e1e8187385c6388d9f17e634ec0e387dd19d606a470e40a78a1e) (ReplayFast.packedGroup 6 0x11b43df411b8236001472e8c0300c638e4196850f0d221a5439086ab1d6a0e8c4b9898d05ea01ec04886c082370014061811b02520ae41d1850f094a1c845e64129894a177208dc06317f2018c77a84391a95046643e896d14f6074a08bccb1046a39fa08ace63063a3002089c2d30c7d044673b8c09063a39ba061c0051081018e0618063021f00e401840ff9c3a0a5c71040fb800a212207bc56506e2034a061c063071e030c26c851b10fa29ec4b681d3048e01ec14985290e361d9409d40c38b22030a078c20b0f2229c206ccbaf186a029c64e40cd800a02ee28780cc80c702ec03183c7028a2c341bf83c7067e11bc4c64063817609d405d80d90562018a06cc0bb078e3eba06ac00502a502ee00280bb03e6210205dc005017607cc0a9406381de018c255830f054a08647b840bb81aa07cc21b8001017503560f988c6819b143473340c3836e265c0cb40bb9dea2eba054c4d902420c32053c33114d502760028e66811f001473140678a36019a044c2c32019020e1cb802480d700946cc403581a200d2018c025006201ac627806d0c31016628c805880d700940188619004a00c403583c30a1e0aea035c025057a00c40418c1918b231340b1803118960be4035408380623134018808318b2145421b80311892131476488f7174d020e035803118b20874626406b806231340188c590a2a10dc0358031004a3114291803107563162035c03118923ca462a4031804a00c40358a4e80eb161c26a8f2a80d700940008d970002009400a84391dea2f62033c24903e1018e012807b11320334189822480b3161437a4031804a01b40018316804b009402c82b500620a0c0318c4b189e314c6268513006229e4616406380620a0c0338dad1b623454018806280cf00c4012806704fe046a033c031004a019c68e8dbd14f203c41cd40678062009413f806680c71f746d54031806201665af802480630094031806b193e07ec01880590e9a32b202cc3ed196207ec1a580f11966284405d403180d6018c01281fb19261d34031806b193e00c4659851500b232b483c88c9176501ae0018063004a01ac0538025056a00941f6802500c601ac03a80311d223a5c15b801480eb05b473f406b80c601640128031010601ac03a82b51cd501d67388515087e202a035c075004a0d5c012805900c600c404182890ef601aa041ce5d03f6275407e89ad029a04042c38e7d056a3a0473d87fd01760df43b683450dd60bcc06c83df0b360d7a035c38914ce3a4c747836b0286304a031c063004a00c404180590112023c03583ed086e14540fd84591e5230a448a8cbc811f0ad442e88d7197502260318083004a00c465483ed194e009415a809d0185018e0418063004a0fb464d80590062022464e84370a2a0ad464b8fa308b23ca41158c21149a3262031c025056a020c018809d00b200940448429143a018a044cc9102da07ec4ea8ca7135a05342c38ca5075a0574654809d06fa328a041c003004a0ad402c8025011e03c4041808903f63bac4d680ff06660054785858700f619f4504408f815201641618025031a221c0fd808f13a902a602c82c3004a063444381fb13aa26b41998587128601ec1ef82d516ad02260448082814f0fb4737406b87da3302031c357197d01660318059014e01640318025015201ac64180d500ea322206ac5130696249c61940c393ae0052053c003190901ae1f68c8c80b3018c02c802500d600c400180fa80b30164012806b8c621d3405880a702ba146403581f504de08f44fd81970e5e25fc24a84ab124609ea02cc63100c6009405380150006016404e87cf194e275c65440a98006018a053c1fd145a00cc09b408f866603f400a800d1475018e031808f004a0ad401283ed192e00c464e85111936324c0128c91086e1a547d18ee7045607ec0c8819b0ab1016628d8058811f018c0478c85004a03c464788ab190501664dc8058811f0b5c012406380c601d615a802480c701d4031808f0c6238e2047c06300ea00c4012808f014e398421b81fb0b56045c07f817101fa39cc1cc830b02021a5c0c881b319f1029e0478631036a38da047c6311c85018e03183ed0049018e03a803100c6390c71e8e37036a38e2031c0750062023c7388e6b1cd2018c72e8e6f0cba0d444b48f550ace150a047c075006200940418089098a3c443b686d1087e005451483df141607b47cc80b7180233d405782608113144428a8e60810739d40478e6680eb05d40188025010601d47298e451266203203ac88700ea0aec7244075811206d403a8e46811301d472c4083804a282c271407583f60d92035c2450a2e057412480b100d6178a02cc5910492146c019883303ea2774134871c806303c4012c025006a0a7c02c803500623134012828302ba245c3be8c5080b300d40188c4900ea313c0128035006218c46288c4d05061d3424f801503ae315402c83a918b1016601a8031189a0094141808900b2196c0538c5680eb18c401a8031189a0094141815d0a321d340eb80150a8a315c0f4865b0e5d016605881190e1d00d603a8031006a31fc02c8c6f18e614542628ec9002a145421e88f7175500d6012803100b200d403a8083002a116c75287351dd63b5434a8eb5112a02a4119818b03ae1ce43a680fd021e040429540a9997e32a42c288e68107)) (q (ReplayFast.packedGroup 6 0xcc26b803c80670034002803f066201340198e691cd6053c649404d801a016406a403f893e300a01ec96d0242237437f8faf062616e41c085068067127c006c02b005e0034004811e801b0034011c00500990036006803300ae00ac00280230aa200bc71f4033806600340028057007a00fc28783310d2a13d476e8eb503c60d147fa8e5520b638e201ec02b000204b42a88c6e8067003400280570056002401980510a1e00f2028c77f17f90036002800d009b00ac0a2403d8762068477585ad0cde13d43f586b908e6078c0ec84050d3a0f8c2d38076801b0034002802b000200bc64c4023805e39b2006c00d00ae0014011803d007f0ec40d0850f0b5a19bc47a833109ea25a43f58427085e1ae476e81e30ec203cc34184050f821a7438b82e1009a15b4275403d805600040178c928047015c002800d09b2008c2878319007d008e015802f18050036002807f000200ac02b812d0762114c26c800901de143c2d6866f11ea0cc43b684c51d4a0c64213842f0d721dbc76e86ab0d323b243b580510d020034047809d00a6066c0d28afb13c204f408080230a660dd401e83b70ad6077407a40538b9e1a04028876d0d5613643f585a500a617ec2ea864d00ee1afc36386c30d921c243aa82d104760db4011813d027e0bf44a682a104e2081c4c28987059e260a04ec3310a1e26740cd8afb13c204f408086b700460c7c1aa83730e79023e04783470e2d003626c83ff080a101c52585a3033627840068239106225f4416408f805e03fc711407f800a00ac0178bf2807f0ec422981a10a1e16b447a84f51db6109c35c876f03be01542d2825b007e027a02bc06d00fe023c02b807f001602740d0806d0166001408b8e36813b0ef404e40b380da290204ec07f0016015c03680cd034201b43b6870314e2027203fc07f00da00140008c9880ff015c004807f0a1e06840368ee31dd6075c0f186b9000a02cc07288190682390203fc4d90a9201fa059c06d0682302203fc06d000a036202bc02b00ad00ce5df8bf70aa22fc2015c02b049200cc0dc893e806700ac2c8851b00d20924089803300e201fc33d89dd0f6901fe53a802a80e3164428d80690492191c0cb81ad01c605f2019c291006501a60d88b2680cf074c28b8136805700ac03480670372135c2c38989127e090c11e81d30b8a182c104896a80d300ac0dc858709ae25b408880ed029208340e9811b0486095c309402b80d200ac210800900e201fc2628f110002103c0698a09195101fe005855119ae223c669407182320004207821b0e3d01a6015800900e21364499806900fd01c6015807100d224cc004802b00ff01fc0008c8b0b5a307a03fcbfd1dea3912038c02b0152002401580b3017204444b6807f208a04ac09a8afb019e06c40a081d3051a01c2059c3030dba04cc5258469051501fe01580090172039c088896d002e05042f3807f14960c3c7fc800d06ba02cc49c812f03a607dc0cc84af01aa0014443843f022a0c6442040e7822225b42c683a70362074c12180e6828328341ea82da823f0014426411d800a231a08dc4b1083a195c1404111835a2522073c1f9033102e61eb89c505b900ae01584d90c8e001401584d904be066c2c98343074600640368009017602e46b18e7919f6301c7318ef3087a0cc419040b98b260d0c1d1806d01ce01b42c98343074602ec05c811081cf03046b340b98d2a1ad43ad8ef30b4a190c605402b80da00ac2ec4067828e0474073402b82362ce428d8249005612ec0dc81ad00ce0a440e981470276057c3ce80b8823701b4002813900da11ac036814d065a00045358c9c822f0ed43d44115979a3bd4005411199f633d4415863911e903ee818836281cb332c1a08d64817b000406a8145017a3082007c43d11ed0026007800904a606dc481828501ca02942f640098012003c02bc06d01f50026007811b00c603bc0048005001e01b408d80bb000a046c007806d10fa01ec07080ab033600040b58ee28013134c26484c700da01ec004838700ae016c294811f209a0384149866d0665038604b868d07ea181c82540df87921ef43d386af0282161406f826b139503762c59026801f018c00782eb0236018c0078069001e046c0318933098a3c3c788807b07460e5416687aa80d3143c0c3400f8236018c00780e10236018c007811b01ba00bc0348001089901a606e811b022a03742628ec910fa01ec055819b039201a477181e3022e044208cc50f0a1a3a0208ace3317ee38940538d3e81bb0374030c1b701c213240cb8195047a02ac032806108e1037601780dc81c329ec42140dd81ba135c08d8005017610fc761811481bb21f44af81c90236001405d8158814b0ab4040c0810155003e263807b0012016c0528529082612a48228470801301ec26380e101c6003c1ad8009027501a60e48a7b023201ec10180690526274c07480dd02420d6c265893482b3045406cc00101b10516000802f1921046e0a2800502b2143c08d823f00c613143928ec902c20cac2c78fdc82c325a43cd84d309ae01b471f8bf91c760cc476084251f921f441ef865b190241ec0a78e410ce238f20acc11b02ab00140a6c06d108105162a4811a82830f2430741378ce6044a096c02f1c31046e08d81298492412208dc02f01f6046c0c1802e814b01ec052805b00ae) (ReplayFast.packedGroup 6 0x318421e859500ee0d8c3e640778b0a3184036801318da012c635807f00ee3194119843d18be023c1118c5c811f00b417b8eeb10a2419a043cc610026021c6364089887a189a03bc01318da020403b8c1b010f021c0098c6d087a0ac41b18c5c810f08cc21e862718d102062688a6b0112317203fcc6118ce1d443dd4077802631b4119843d1e562ea42c28f1718d21b2c0d088f0809701dc62e804b006201fc632802d00da317c82a8337175101fe0098c6d01ba40640908519027a02b46308ba90eea31a2025c02d00ee31740098c6d00fe2ea43ce804b18b60fa4634407f80ee31740168c6500da041c62f4077893e31a403b8031002601fc0708c1a80ff00b43b686eb0e5a2ea203bc49f18d2162c0098c6d09b213041a18c1b074603040cd81a1074e316a009c02d00260094026806d18be01dc36d849f18c231a4018858f0eda1bac5d48ef50e5a109459b8c1a80ef004c012804d0df63182009c04d0b1e01dc630801318ba03ec03f4013805a01dc0268c6100da317c2c784d9093e0d0c63483b9077e26a418782d9064a0e0c0098101024231940408c6b01920c7a040c077009a163c26c8343077e0ee44d4830f05b20c946308481012d01fe03b804d18c201b4016871f065a019a03bc16f098e0162037c10d01d500fe6fc8df51bb237ec46a8de6805b00b4037803f0a1e1434465407180f6028c490403f8a1a00b405d806f0a1e00fc6fe406f804a00b4443845b1386000c05d806f02fd019e4ff8be280af01b408e4055855a06bc040404f82862f8a016c067005a015c004804f00e200bc02a4057805a015c033c509005a0166084810d067602c40f78a9d01fa056c095813503a62a8413486ad1065015e00487ca805b00b408780250f9500b6087802c80a301ec20a402d805a0094028802f0a1e015c6f3405184920094284804f1e7e16440cb821700a2055c0af828704d2291c032855b05e60156001805880a3092401880250a1201442c88197033604ec4fd813d043e29bc0a580db02f605e437480131d920bd44388055084a026202cc50f1bcd015626a8b1d137e0d147bf831b125101461248f3f0b22065c10b81931346057c033813b02ee1f22016c025005a043c3e5402d8a12014401684d11f5e1bfc1898fb90b1211a402a805902ae0cfc1c0838309fe17e4008405982763fdc19f80110ae617e427f405580a200b437f85090c5a01542af857507010156028802d0482163c7dc831309a2057c092889080a300942848051006200e402780590a1e01dc124802f00a901de0ab86710b1212f431b846500ee0ba41568f3b00fe09644a284ef09e6004c107855c80ff12f424382ab0d1a111a03bc3670fca21d202cc6710b121d8c2ba80590c6e04ec136814a80b31d8c2ba86710ac60c1c12082470492074c017860906ba124412c4051804a01442848fb280ab000c6f34051821e01542878df917ca37643778ce300b200bc6e8805110a6163c0e64059849216444d181990e3a066c10b87fb0246019a02bc003009d014602880558a1e365a028c50f1bf2379c6e88dfb1bb2031c6f9404f8a1e3182026c009021d00fe027800100da32cc65480090062323c01f804d05f21c1453c8d8e809f000440a8ca8809b018c2878d090a1e012403682f91d021c147454049801200c201fcc2b00c6323a01ec50f0fb500d60018de8803f00d4017801f007a373a01dc30918d9007e017801f006f01346f340239bb237d44949054803f007c6f580230a1e00dc6ff84c51bd602846984037812e109477a89fe803f008c01f801f16062c1c2e780d1006e37a42d88ec91e22005428980cb0f16034c3bc832f064e0c4201bc051012d007e01d801f0a26131476480d1069600dc02b8be6803f144c28d838b0d1a0f1c00f403b8076144c1a584c51d92126c18d8055009d00ee28984c51d9200ea01fc03f0092008a028c425101a317a024c05106de173c2628f1100b22c1c5818df120ca114c200804907960cbc193834f0e2d01662628ec901a2015e020801480ab0e34162405186de014406884c51d9201546f48e030136005202ac0d107ea1a3404b829907460f1c21283b312ca37c40608dec80a30dbc027c4c51d92013c24d83a30d1a17a46f4404f9bae00ee1a5803717c1008e01780d1004a008c6e780d1004a00f2011c0d1004a1f2c01780d1004a008c5398dee8047034401284c500a2008c6f5804f19c2379c76480d118be20341a8803b084a0c9405f8de90f160052027cb03160e1db438186eb0d7a03440ce86e701b63b8c0c48167049e076c0f087150d86317c6f3880d002a021c02a804f081601da011c023009a1314001834b1d9200ae01b8ba8803f00ac4ff834b098a3b243b687030dd61af40688003142e0c8c21289a707663b8c0c480db03ae08ac09e801f02760ccc4a78c1a80a7050c5f2405181a200940288deb1bee377c5f584c50e4a1852028c0d1004a01446f38dd717c61314764818f18bd014606880250db60344012805104e627fa028c025009b000c630403f804637aa01ec00318b500ae0018c628047000c633400d800637b2004c02b005e030c287800d000a008c004803d005602f2006c0050046143c01e832d00660032011c023000a04e201ec001175d00ce38f83051d81008e01180330a1e001400684d700020c6461a4033801a))) (q (q (ReplayFast.packedGroup 6 0xb4771400f805a3baa006c02d1d49000e003800d000600bc6f6400d9a6600dc0068de1003601b4700843917da00b4460400d97da003c6cd8023001a339a01bc02b1bd9003600d8007007a10e4700806d0019008e003800303e637b2007c02310f600b40118d3317da04a4706801b1bc2003c3988eb511d2381c3858ded00da01e470040239a66008c6f0801b000e000c6f6806d1c02241441f4023805637b403680168037025c01b80231b2e012c00d402380463764047802d007e379c0118dd90082338c6fc83b1034e246c6fd858d0fd62d5c2fa83df03fe17ba01fc0231bb2010467180530046376401f802d00be37d40118dd90082338c1d8899d00ed017e0118dd90082338c26883011e7a0f7c02f808f1bf20ec44f78fb502021d04280850480bf01046718053834e00fe0478df88047008c025803f1b2d008e016802319c60ebc02984a11bcd008e01f8d9700be0eb46fc80190045017e01f8d9700a6379c017801900be37e2029c02d0111008e01f8d971bea00bc6f382f700a6338c0e4802280a700b43e2403f806e00fc029404b809601c46ec404b811e012a038c02d00fe37e4038802d0132037c6718be5093e24a475286a7203204f4754800a8133134c4768df717ca127c494800b158a406409086a5027a1e9c7548ce280ff00b4161807f19c60ed4494871e80ff406409087c880e337cc21a81211bce1e9c0628ce28097012c054405f805a010450e8dd8806f00bc01b405380a600b46fc805f1be60eb483380990eda0bd4375865501ad017e6fc809900fe067c6e8805f00e237d204ccdf90dde338a01fc02d007e379c062809919c501de0b68dfa807f027c03b809d007d027e0168410813b00bc04cc07b0376285452640718b261e7403d8a2701320bd413b8efb13e629440d98071142619b204cc02d0082376483383a300e1017e01680411bb2017c6fc806d1bce164c26e82f70f3a0e1c3af8dfa812f012c6f9404183e600da01fc3af19c5006e0168df5007e010400c8df9002e3bac78580971bf62404671801b0015025e0168de71be61f0c59881d719c606dc52e403f807e00646fc403f805a37646fa803f1be601b42c9879d1bce37ec26282f70e4a23fc18f87b719c500fe01685951bb237d41d680970262128401f4097805a066c4ce8dfb02da11746f34041805a00646fc84d90b261e74020401b805a37e400d804b1be622342d6401b809637e40548df5005a37cc26286bb0762006c7798be4803713640cd81a115f627846e8813d020221c400d8df6811f001c26a8003011d008e016838f11ba008a00fc893071e3ee400f408f896a379a044c45d1be9012e03680368083097c1548dfa80770cac6f9401f803e0a0c6ca402b8006001e016800718ba31841958edd1eee0d1417a82e305de317a003c04b18c631840158c6d086e001c26a8098805700ac01d80068057001c7dc802d1d4a1cd46308751005500ee630803b008e316a003c0070112317c630804b18c6027460d804118da10dc617802d05be025c0258c63098a3b247758f0b0b2a3bc406980f707be0e8c49e807b02a2217a020c02d05be025c0258c631dd63c2c6308041016a0f7c0474041805a012c63184c51d9231846338041185d0276016804b18c63bac7858c61137630ba04dc02d0d2900ee630802d0096318c26a809b10e200ea04dcc670096318c26a86dd064a032c6174099805a012c05b8c62812f00b40258c6318d6317c1f084c51e223184047c779185d0226630802d0096318c53c8c2e81030ebc03bc66b00af00b426240138f3a01dc009806d0112012c08e808f00ee02240258009002a02040038a6b087a0c9431386ff0456015c108408f80ee0224025806d0a3d02264e18024810301b4044804b0a3e00b424f8077099e164c79586951d4a3ad439a808111ce3222040c49f0112012c0369023005a127c03b84cf0b263cac0368081067a0afc009827d0a3a2ebc5dc834b0cba0cac4f14081805a164c0098c8f195214745dd4077805a01dc047804b001200c4040806300da127c00386951dce422408f4077811e012c004803100da01da047c1fb011d0206040804b004a2d5404081fb0095023e5aa8024811300941ac8988810301b40028c81005a01b464a800900621a142354077800a1022003c02d194a001c6578077004a00c46348039197e1314788800511a6326203bc0810012238463440078102022463d807700121364634825f02162cb408680f9000e098a03bc06d00ee3262044c18300da3264040800518d2009408684d913c224e4074808783de073a040cbb7005a020464c8c8b051e3292040c081000a31a4369802481030204026851b18d2016602c8024810332f40408caf197e001463480871972092c65240878e220092040c02d05be322c03b800918d204344e18cb706760bdc83383a3073a0f9c4bd82fe80ef009423b4057833601dc0098057009501fe0168f8080ef01b402580770db6320203bc02d0c8601b400480310c3a100a025cc2f18c201dc62d804b18ba00b42c9851d1751012e24f807718b6164c0098c6d18c201b462f8c69009610f40408f731e56319a025c02d00ee316c630804b18d6004c6368c650d2a1d6c044802d04560844116819b03ae404c30d835280ef00b40098c6d0466021c60d80771db631a203bc01318da) (ReplayFast.packedGroup 5 0x7141b0400d801600340038003077601bc4a380868017001c26984d70006136426484c7001a042400c815d02b604ac00d801f01060434550805916aa066c0eb806500421ab400b802300162fd46768e271c56384c0d18e2c804310642d440178046005a00fc0030032056c017801b8992000c0038109021601a40e94019800e2a74001400d8006001c006801902922a8200cc007001a0294001810906c100360018007021206f40e1800d03a5005e4e4892f0fa6277c6a4400d869a000a003c025000700ac003801b001a00544da8002801b003400d801706622f9a00bc0170036001c0018047001a01ac5f380190bc6066c18182e7140e023200cc057001a006c5358d2c802f0034001808f0076003400d8003000e023c5f38031111a3b7a003c003002e00340688033000e3394030802e802f000c0068017003200ba003c045000e0944006808f007600bc00c8905006d001e06882510065000e0068de90006338400d8be3066234a400d8439012600f439887370d4a1b34010808b004e001a001c01b003e375c195801b1a52003400f8dd700062f8c6f4803d0e6210e402f83a3005236540e487bd027a16ba014cee70d4a013c3a480db0122066c02e401f801a37a400188931b9e1d1c192801b1a52007c01f8041007a015c39b807104661b340cd825c8007006c5f18331003600346f4800300520e8c1d88ce11a5210e4020803d07be1cdc3668471131a02bc3c64029801a37a400d803f1a510036036802b17c600ac036800d0b1e015c00d807f1a510036003802b00da00b4694801b066201b476f800d143e10943538029166e00840498ce0805b00ac036801b1bae0cac5f1802d00da00ac01a8ce11bae0ed403c402d805a000a01ac06d0056375c01a8be300360cb403c83a30902248201ac06d0056375c5f1801b065a373c03c83a31a52263403d905100b608fc0cd80f100ad00c6012804d000e006c01886e90e4a3b24164804b011a0bd45038de8806300940268007006202540238034812b178c0cd88ea80af015c036809c80af006c02b8099012a367204cc099013b00ac6f8409980ae02640f98ce88133015c701870505f2000a02bcde51c0634dc5f780571d92006c196803c80cf11ac033409781060a1a04ac02b1be201b40b48019002d00ce0478031003600bc00c80030f5a00cc5e3408f803601b46ed89b51a4d007600e809a8113067c029404780da011c6e9407f814e2f8a03cc267003501de004806303a901c66e780f11a5100ce1d68266805b00b4019405f805a2442029c02d0129012e0169006808300b4479403f805a18ca01ec02d0ac900de016871e8047)) (q (ReplayFast.packedGroup 4 0x132425b8003001203bc0ab81350e962b7c0934001802e000c002800f102a001c0018005001e00040048013193e006404d8c231dce021403d80551942025c0068efe8033000c0028081001d005e017800b8016003a006c2af0019003e001804d118e000c4208003001e03bc0828066801f001c0a98002801b066c0554007800600140018013007200240368007002e0034031801919fa003c76a80730029003600b800d00da006c678801d19f616141fc8bc0803b001c00180890025006e009800700360224001401b80da000c009803902e600340048e3f1cf2007c603401980da018c24f8cfa802f004c003819d00a6000a003c003002600340368017000e386c081801919d6007470f849f0b0a006a00cc00700da000c00680631c2200842c280188043000c00b8007001203bc0284017802e001e0038002802f000c0098039001a00240368e2317e6005c708801f8426005200bc06d0006005c5f9800f0d72161400480631f5e33ac23d88af0029005e036800d002e127c00dce1100330fe45f94017802601b4001800d002e0e8c1cf84251dea2fca00bce1f0072388c004849b01823844031847a80270124001400d82aa000a005c0050005001e00080128007001c001800d037e0424005814906c1002e0018007021200340df800b01da) (ReplayFast.packedGroup 2 0x17000e0014004800300020baa004c003000a00041e88003001200544da800a800b002c0b280030016013403a84b5132a0c0c7f282ef000a003434d804303020a9c0b68676801b132400183a10d26004403e806500ee0652002cfe5096a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29625 : (runProg 6 (evenMask 217) (s29625,get4 s29625 0) p29625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u4 := (R u68 Z141 68)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29625 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4831,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u75 Z1403 75),Z5823,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2243 48),(R (R Z7001 u70 70) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3077,Z7615,Z3077,Z3077⟩⟩,⟨⟨(R u68 Z605 68),Z5145,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u32 Z1581 32),(R Z6132 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R Z7128 u71 71),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7802 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z989,Z5310,Z989,Z989⟩,⟨Z1847,Z6408,Z1847,Z1847⟩,⟨(R Z2676 u115 115),(R Z7266 u101 101),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3560⟩,⟨⟨(R u96 Z1247 96),Z5651,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6642,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2921 113),(R Z7476 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4929,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),Z5854,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z7044 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3126 u57 57),Z7703,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z697,Z5197,Z697,Z697⟩,⟨(R u32 Z1642 32),(R Z6168 u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2466 48),(R (R Z7146 u71 71) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3337⟩,⟨⟨(R u68 Z1031 68),Z5414,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6498,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u54 Z2742 54),(R Z7409 u77 77),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3635⟩,⟨⟨Z1317,Z5706,Z1317,Z1317⟩,⟨(R (R Z2135 u73 73) u97 97),Z6712,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7514 u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3856⟩⟩,⟨⟨⟨(R u68 Z398 68),Z5063,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u85 Z1501 85),(R Z5883 u71 71),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2327,(R (R Z7080 u71 71) u77 77),Z2327,Z2327⟩,⟨Z3158,Z7739,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5243,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6297 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R Z7172 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3433⟩,⟨⟨(R u54 Z1113 54),Z5484,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),Z6542,(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨Z2807,(R Z7438 u77 77),Z2807,Z2807⟩,Z3697⟩,⟨⟨Z1349,Z5745,Z1349,Z1349⟩,⟨Z2168,(R Z6908 u70 70),Z2168,Z2168⟩,⟨Z2992,(R Z7544 u101 101),Z2992,Z2992⟩,Z3877⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5106,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1548 96),(R Z6074 u70 70),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R (R Z7099 u71 71) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3224,(R Z7772 u101 101),Z3224,Z3224⟩⟩,⟨⟨Z924,Z5272,Z924,Z924⟩,⟨Z1770,(R Z6334 u77 77),Z1770,Z1770⟩,⟨Z2646,Z7218,Z2646,Z2646⟩,Z3488⟩,⟨⟨Z1192,Z5562,Z1192,Z1192⟩,⟨(R (R Z2027 u71 71) u101 101),Z6596,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R Z2836 u115 115),(R Z7457 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3764⟩,⟨⟨Z1373,Z5794,Z1373,Z1373⟩,⟨Z2203,(R Z6961 u70 70),Z2203,Z2203⟩,⟨Z3031,Z7594,Z3031,Z3031⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4871,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u32 Z1419 32),Z5827,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R Z7007 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3087,Z7622,Z3087,Z3087⟩⟩,⟨⟨Z634,Z5160,Z634,Z634⟩,⟨(R u96 Z1601 96),(R (R Z6140 u71 71) u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R Z7133 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7815 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1016,Z5374,Z1016,Z1016⟩,⟨(R u68 Z1853 68),Z6416,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,(R Z7271 u101 101),Z2681,Z2681⟩,Z3589⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5658,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6660,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2930 113),(R Z7484 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u3 Z307 3),Z4935,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u96 Z1458 96),Z5860,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2303,(R Z7051 u71 71),Z2303,Z2303⟩,⟨Z3133,(R Z7708 u101 101),Z3133,Z3133⟩⟩,⟨⟨(R Z720 u77 77),Z5222,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1646 96),Z6178,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R (R Z7151 u71 71) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3378⟩,⟨⟨(R u85 Z1070 85),Z5427,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1928,Z6506,Z1928,Z1928⟩,⟨(R u54 Z2749 54),(R Z7414 u77 77),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3644⟩,⟨⟨Z1329,Z5722,Z1329,Z1329⟩,⟨Z2141,(R (R Z6888 u70 70) u71 71),Z2141,Z2141⟩,⟨Z2978,Z7524,Z2978,Z2978⟩,Z3860⟩⟩,⟨⟨⟨Z472,Z5067,Z472,Z472⟩,⟨(R u85 Z1510 85),Z5930,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R Z2344 u77 77),(R Z7085 u71 71),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u54 Z3167 54),(R Z7744 u101 101),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5253,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6308 u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R Z7192 u77 77),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3439⟩,⟨⟨(R u85 Z1126 85),Z5501,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1988,Z6560,Z1988,Z1988⟩,⟨(R Z2813 u51 51),(R Z7443 u77 77),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3704⟩,⟨⟨Z1353,Z5757,Z1353,Z1353⟩,⟨Z2172,(R (R Z6935 u70 70) u77 77),Z2172,Z2172⟩,⟨Z2996,Z7551,Z2996,Z2996⟩,Z3881⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5118,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1558 96),(R Z6090 u70 70),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),(R Z7104 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3233,Z7776,Z3233,Z3233⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5288,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6342 u77 77),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7226,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3495⟩,⟨⟨(R u32 Z1215 32),Z5586,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6604 u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u54 Z2843 54),(R (R Z7461 u77 77) u101 101),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3771⟩,⟨⟨Z1388,Z5801,Z1388,Z1388⟩,⟨Z2223,(R Z6965 u70 70),Z2223,Z2223⟩,⟨Z3044,Z7598,Z3044,Z3044⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4878,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1430 32),Z5832,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),(R (R Z7012 u70 70) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3101,Z7688,Z3101,Z3101⟩⟩,⟨⟨Z671,Z5173,Z671,Z671⟩,⟨(R u96 Z1605 96),(R Z6144 u71 71),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),(R (R Z7137 u71 71) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3320,Z7828,Z3320,Z3320⟩⟩,⟨⟨(R u68 Z1021 68),Z5388,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1859 68),Z6424,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2692 49),(R Z7400 u77 77),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3614⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5686,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6672,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2937 113),(R Z7488 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5039,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1482,Z5865,Z1482,Z1482⟩,⟨Z2308,(R (R Z7071 u71 71) u77 77),Z2308,Z2308⟩,⟨Z3146,Z7715,Z3146,Z3146⟩⟩,⟨⟨Z738,Z5231,Z738,Z738⟩,⟨(R u96 Z1650 96),Z6206,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),(R Z7156 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3397⟩,⟨⟨(R u85 Z1077 85),Z5455,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u54 Z1934 54),Z6520,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7419 u77 77),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3661⟩,⟨⟨Z1338,Z5730,Z1338,Z1338⟩,⟨Z2146,(R (R (R Z6893 u70 70) u71 71) u101 101),Z2146,Z2146⟩,⟨Z2984,Z7535,Z2984,Z2984⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5071,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),(R (R Z6042 u70 70) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R Z7089 u71 71),Z2348,Z2348⟩,⟨Z3190,Z7748,Z3190,Z3190⟩⟩,⟨⟨Z883,Z5260,Z883,Z883⟩,⟨Z1750,(R (R Z6317 u77 77) u101 101),Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z7196 u77 77),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3449⟩,⟨⟨(R Z1172 u21 21),Z5537,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1993,(R Z6572 u101 101),Z1993,Z1993⟩,⟨Z2821,(R Z7447 u77 77),Z2821,Z2821⟩,Z3735⟩,⟨⟨Z1357,Z5765,Z1357,Z1357⟩,⟨Z2182,(R (R Z6939 u70 70) u77 77),Z2182,Z2182⟩,⟨Z3005,(R Z7580 u101 101),Z3005,Z3005⟩,Z3885⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5127,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1572,(R Z6102 u71 71),Z1572,Z1572⟩,⟨(R u112 Z2390 112),(R Z7119 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3248,Z7781,Z3248,Z3248⟩⟩,⟨⟨Z941,Z5298,Z941,Z941⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6362,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2668,Z7248,Z2668,Z2668⟩,Z3512⟩,⟨⟨(R u96 Z1232 96),Z5618,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z6616 u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,(R (R Z7466 u77 77) u101 101),Z2865,Z2865⟩,Z3794⟩,⟨⟨Z1395,Z5809,Z1395,Z1395⟩,⟨Z2229,(R Z6982 u70 70),Z2229,Z2229⟩,⟨(R Z3050 u115 115),Z7604,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨Z261,Z4910,Z261,Z261⟩,⟨(R u96 Z1444 96),Z5836,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z7039 u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,Z7698,Z3108,Z3108⟩⟩,⟨⟨Z679,Z5185,Z679,Z679⟩,⟨(R u32 Z1628 32),(R Z6160 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R Z7142 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3328⟩,⟨⟨(R u68 Z1025 68),Z5394,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1873,Z6444,Z1873,Z1873⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7404 u77 77),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3618⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5702,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2115,Z6700,Z2115,Z2115⟩,⟨Z2959,Z7494,Z2959,Z2959⟩,Z3850⟩⟩,⟨⟨⟨(R Z375 u4 4),Z5059,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1490 u21 21),Z5869,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2313,(R (R Z7075 u71 71) u77 77),Z2313,Z2313⟩,⟨Z3154,Z7734,Z3154,Z3154⟩⟩,⟨⟨Z748,Z5238,Z748,Z748⟩,⟨(R u96 Z1654 96),Z6228,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),(R Z7167 u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3417⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5478,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R (R Z1971 u101 101) u118 118),Z6532,(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2789,(R Z7434 u77 77),Z2789,Z2789⟩,Z3668⟩,⟨⟨Z1342,Z5741,Z1342,Z1342⟩,⟨Z2164,(R (R Z6899 u70 70) u71 71),Z2164,Z2164⟩,⟨Z2988,(R Z7539 u101 101),Z2988,Z2988⟩,Z3870⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5093,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),(R Z6062 u70 70),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),(R Z7094 u71 71),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3210 u118 118),Z7758,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5264,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6322 u77 77),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),Z7202,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3456⟩,⟨⟨Z1181,Z5555,Z1181,Z1181⟩,⟨Z2020,Z6586,Z2020,Z2020⟩,⟨Z2828,(R Z7452 u77 77),Z2828,Z2828⟩,Z3760⟩,⟨⟨Z1362,Z5784,Z1362,Z1362⟩,⟨Z2186,(R Z6946 u70 70),Z2186,Z2186⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7589 u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4754⟩⟩,⟨⟨⟨(R Z591 u4 4),Z5141,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1576 32),(R Z6120 u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z7124 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3261,Z7795,Z3261,Z3261⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5306,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1843 u4 4),Z6390,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2672,Z7261,Z2672,Z2672⟩,Z3553⟩,⟨⟨(R u96 Z1241 96),Z5640,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6626 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2887 u118 118),(R Z7471 u77 77),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3813⟩,⟨⟨Z1399,Z5813,Z1399,Z1399⟩,⟨(R u75 Z2233 75),(R Z6992 u70 70),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3055,(R Z7609 u101 101),Z3055,Z3055⟩,Z4805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4850,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u75 Z1405 75),Z5824,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2247 48),(R Z7002 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3078,Z7617,Z3078,Z3078⟩⟩,⟨⟨Z621,Z5146,Z621,Z621⟩,⟨(R u32 Z1582 32),(R Z6134 u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R (R Z7129 u71 71) u101 101),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7807 u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z993,Z5312,Z993,Z993⟩,⟨(R u68 Z1848 68),Z6413,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2677 u115 115),(R Z7268 u101 101),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3561⟩,⟨⟨Z1254,Z5653,Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z6644,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2924 113),(R Z7477 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4932,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),Z5855,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R (R Z7045 u71 71) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3130 u57 57),Z7704,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z716,Z5203,Z716,Z716⟩,⟨(R u96 Z1643 96),(R Z6173 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2467 48),(R (R Z7148 u71 71) u101 101),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3339⟩,⟨⟨(R u68 Z1034 68),Z5415,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6500,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u54 Z2743 54),(R Z7410 u77 77),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3637⟩,⟨⟨Z1324,Z5707,Z1324,Z1324⟩,⟨Z2136,(R (R Z6884 u70 70) u71 71),Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),Z7515,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3857⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5064,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u85 Z1503 85),Z5887,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2333,(R (R Z7081 u71 71) u77 77),Z2333,Z2333⟩,⟨(R u54 Z3163 54),Z7740,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5244,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1712,(R Z6298 u77 77),Z1712,Z1712⟩,⟨(R u112 Z2487 112),(R Z7188 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3434⟩,⟨⟨(R u54 Z1114 54),Z5487,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R (R Z1976 u70 70) u118 118),Z6548,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R Z2808 u51 51),(R Z7440 u77 77),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3699⟩,⟨⟨Z1350,Z5746,Z1350,Z1350⟩,⟨Z2169,(R (R Z6909 u70 70) u101 101),Z2169,Z2169⟩,⟨Z2993,(R Z7545 u101 101),Z2993,Z2993⟩,Z3878⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5107,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1549 96),(R Z6076 u70 70),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R Z7100 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3225,(R Z7773 u101 101),Z3225,Z3225⟩⟩,⟨⟨Z927,Z5277,Z927,Z927⟩,⟨(R u3 Z1772 3),(R Z6336 u77 77),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2647,(R Z7219 u101 101),Z2647,Z2647⟩,Z3489⟩,⟨⟨(R Z1199 u71 71),Z5563,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2028 u71 71),Z6598,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R Z2839 u115 115),(R Z7458 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3765⟩,⟨⟨Z1375,Z5795,Z1375,Z1375⟩,⟨(R Z2214 u11 11),(R Z6962 u70 70),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3032,Z7595,Z3032,Z3032⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4873,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u32 Z1420 32),Z5828,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),(R Z7008 u70 70),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3093,Z7629,Z3093,Z3093⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5163,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),(R Z6141 u71 71),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),(R Z7134 u71 71),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7816 u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1017,Z5381,Z1017,Z1017⟩,⟨(R u68 Z1854 68),(R Z6418 u101 101),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7277,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3595⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5679,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z7485 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3830⟩⟩,⟨⟨⟨Z308,Z5007,Z308,Z308⟩,⟨Z1466,Z5861,Z1466,Z1466⟩,⟨Z2304,(R Z7052 u71 71),Z2304,Z2304⟩,⟨Z3134,(R Z7709 u101 101),Z3134,Z3134⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5224,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u96 Z1647 96),Z6194,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R Z7152 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3380⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5429,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u54 Z1930 54),Z6508,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 Z2750 54),(R (R Z7415 u77 77) u101 101),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3649⟩,⟨⟨Z1333,Z5723,Z1333,Z1333⟩,⟨Z2142,(R (R Z6890 u70 70) u71 71),Z2142,Z2142⟩,⟨Z2979,(R Z7531 u101 101),Z2979,Z2979⟩,Z3861⟩⟩,⟨⟨⟨Z475,Z5068,Z475,Z475⟩,⟨(R Z1515 u77 77),Z5942,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7086 u71 71),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u54 Z3175 54),(R Z7745 u101 101),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5256,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6310 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R Z7193 u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3445⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5505,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1989,Z6564,Z1989,Z1989⟩,⟨Z2815,(R Z7444 u77 77),Z2815,Z2815⟩,Z3706⟩,⟨⟨Z1354,Z5758,Z1354,Z1354⟩,⟨Z2177,(R (R Z6936 u70 70) u77 77),Z2177,Z2177⟩,⟨Z2997,Z7563,Z2997,Z2997⟩,Z3882⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5119,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1559 96),(R Z6092 u70 70),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z7105 u71 71),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3234,Z7778,Z3234,Z3234⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5289,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1796,(R Z6344 u77 77),Z1796,Z1796⟩,⟨(R (R Z2651 u50 50) u51 51),Z7239,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3496⟩,⟨⟨(R u32 Z1218 32),Z5599,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R Z6606 u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u54 Z2844 54),(R (R Z7462 u77 77) u101 101),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3773⟩,⟨⟨(R u75 Z1389 75),Z5803,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u75 Z2224 75),(R Z6967 u70 70),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3046 u115 115),Z7601,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4900,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1431 32),Z5833,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),(R Z7018 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3103,(R Z7689 u101 101),Z3103,Z3103⟩⟩,⟨⟨Z676,Z5178,Z676,Z676⟩,⟨(R u96 Z1606 96),(R Z6148 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z7138 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3322,Z7829,Z3322,Z3322⟩⟩,⟨⟨Z1022,Z5389,Z1022,Z1022⟩,⟨(R u68 Z1860 68),Z6428,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u49 Z2693 49),(R Z7401 u77 77),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3615⟩,⟨⟨(R Z1302 u81 81),Z5690,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6692,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2939 113),Z7491,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3847⟩⟩,⟨⟨⟨Z320,Z5053,Z320,Z320⟩,⟨Z1485,Z5866,Z1485,Z1485⟩,⟨Z2310,(R (R Z7072 u71 71) u77 77),Z2310,Z2310⟩,⟨Z3147,Z7717,Z3147,Z3147⟩⟩,⟨⟨Z739,Z5232,Z739,Z739⟩,⟨(R u96 Z1651 96),Z6212,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z7157 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3399⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5459,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R u54 Z1936 54),Z6524,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7420 u77 77),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3663⟩,⟨⟨Z1339,Z5731,Z1339,Z1339⟩,⟨Z2151,(R (R Z6894 u70 70) u71 71),Z2151,Z2151⟩,⟨Z2985,Z7536,Z2985,Z2985⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5072,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),(R (R Z6044 u70 70) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R Z7091 u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3191,Z7750,Z3191,Z3191⟩⟩,⟨⟨Z894,Z5261,Z894,Z894⟩,⟨Z1752,(R (R Z6318 u77 77) u101 101),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R Z7199 u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩,⟨⟨Z1173,Z5540,Z1173,Z1173⟩,⟨Z1996,Z6574,Z1996,Z1996⟩,⟨Z2822,(R Z7449 u77 77),Z2822,Z2822⟩,Z3756⟩,⟨⟨Z1358,Z5766,Z1358,Z1358⟩,⟨Z2183,(R (R Z6940 u70 70) u77 77),Z2183,Z2183⟩,⟨Z3006,Z7581,Z3006,Z3006⟩,Z3886⟩⟩,⟨⟨⟨Z565,Z5133,Z565,Z565⟩,⟨(R u32 Z1573 32),(R (R Z6110 u71 71) u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),(R (R Z7120 u71 71) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3252,Z7791,Z3252,Z3252⟩⟩,⟨⟨(R u3 Z944 3),Z5303,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6372 u101 101),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2669,(R Z7249 u101 101),Z2669,Z2669⟩,Z3514⟩,⟨⟨(R u96 Z1235 96),Z5621,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z6618 u101 101),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2872,(R (R Z7467 u77 77) u101 101),Z2872,Z2872⟩,Z3797⟩,⟨⟨(R u75 Z1396 75),Z5810,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2230 75),(R Z6983 u70 70),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3051 u115 115),(R Z7605 u101 101),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨Z262,Z4916,Z262,Z262⟩,⟨(R u96 Z1445 96),Z5848,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7040 u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,Z7699,Z3109,Z3109⟩⟩,⟨⟨Z680,Z5186,Z680,Z680⟩,⟨(R u32 Z1629 32),(R Z6162 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7143 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3331⟩,⟨⟨(R u68 Z1027 68),Z5407,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1892 u33 33),Z6446,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7405 u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3619⟩,⟨⟨Z1307,Z5703,Z1307,Z1307⟩,⟨(R (R Z2131 u73 73) u97 97),Z6704,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2962,Z7498,Z2962,Z2962⟩,Z3852⟩⟩,⟨⟨⟨Z377,Z5060,Z377,Z377⟩,⟨(R Z1491 u21 21),Z5870,(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨Z2314,(R (R Z7076 u71 71) u77 77),Z2314,Z2314⟩,⟨Z3155,Z7735,Z3155,Z3155⟩⟩,⟨⟨(R Z749 u11 11),Z5239,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),(R Z6293 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R Z7169 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3418⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5479,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6536,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2795,(R Z7435 u77 77),Z2795,Z2795⟩,Z3670⟩,⟨⟨Z1343,Z5742,Z1343,Z1343⟩,⟨Z2165,(R (R Z6900 u70 70) u71 71),Z2165,Z2165⟩,⟨Z2989,(R Z7540 u101 101),Z2989,Z2989⟩,Z3871⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5097,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),(R Z6064 u70 70),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z7096 u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z7765,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5265,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6324 u77 77),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2574 u118 118),Z7206,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3460⟩,⟨⟨(R u85 Z1185 85),Z5558,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2024 u101 101),Z6588,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2833,(R (R Z7453 u77 77) u101 101),Z2833,Z2833⟩,Z3761⟩,⟨⟨Z1364,Z5785,Z1364,Z1364⟩,⟨Z2187,(R Z6950 u70 70),Z2187,Z2187⟩,⟨(R (R Z3021 u51 51) u57 57),Z7590,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4757⟩⟩,⟨⟨⟨(R u75 (R u68 Z593 68) 75),Z5142,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1578 32),(R Z6126 u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R Z7125 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3262,(R Z7799 u101 101),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5307,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1844 u4 4),Z6398,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2673,Z7262,Z2673,Z2673⟩,Z3555⟩,⟨⟨(R u96 Z1242 96),Z5643,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6628 u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2890 u118 118),(R Z7472 u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3816⟩,⟨⟨(R u75 Z1400 75),Z5814,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2235 75),(R (R Z6993 u70 70) u101 101),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3056,(R Z7610 u101 101),Z3056,Z3056⟩,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4854,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u75 Z1406 75),Z5825,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2248 48),(R Z7005 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3080,Z7619,Z3080,Z3080⟩⟩,⟨⟨Z622,Z5147,Z622,Z622⟩,⟨(R u96 Z1599 96),(R Z6136 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R Z7130 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7812 u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1002,Z5364,Z1002,Z1002⟩,⟨(R u68 Z1851 68),Z6414,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2678 u115 115),(R Z7269 u101 101),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3564⟩,⟨⟨Z1255,Z5654,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6648,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2927 113),(R Z7478 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4933,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1456 96),Z5856,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z7046 u71 71),Z2295,Z2295⟩,⟨(R Z3131 u57 57),(R Z7705 u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z5211,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨(R u96 Z1644 96),(R Z6174 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R (R Z7149 u71 71) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3372⟩,⟨⟨(R u68 Z1035 68),Z5422,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1924,(R Z6502 u101 101),Z1924,Z1924⟩,⟨(R u54 Z2744 54),(R Z7412 u77 77),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3639⟩,⟨⟨Z1326,Z5712,Z1326,Z1326⟩,⟨Z2138,(R (R (R Z6886 u70 70) u71 71) u77 77),Z2138,Z2138⟩,⟨(R (R Z2971 u50 50) u57 57),Z7522,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3858⟩⟩,⟨⟨⟨Z459,Z5065,Z459,Z459⟩,⟨Z1505,(R Z5895 u77 77),Z1505,Z1505⟩,⟨(R Z2342 u101 101),(R Z7082 u71 71),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3165,(R Z7741 u101 101),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5245,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R Z6300 u77 77),Z1723,Z1723⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7189 u77 77),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3436⟩,⟨⟨(R Z1116 u21 21),Z5499,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1977,Z6556,Z1977,Z1977⟩,⟨(R Z2809 u51 51),(R Z7441 u77 77),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3701⟩,⟨⟨Z1351,Z5749,Z1351,Z1351⟩,⟨Z2170,(R (R Z6932 u70 70) u77 77),Z2170,Z2170⟩,⟨Z2994,Z7548,Z2994,Z2994⟩,Z3879⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5110,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1556 96),(R Z6080 u70 70),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),(R Z7101 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3228,(R Z7774 u101 101),Z3228,Z3228⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5280,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u3 Z1774 3),(R Z6338 u77 77),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2648,Z7220,Z2648,Z2648⟩,Z3491⟩,⟨⟨(R u32 Z1209 32),Z5582,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2029 u71 71) u101 101),Z6600,(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨Z2840,(R Z7459 u77 77),Z2840,Z2840⟩,Z3767⟩,⟨⟨Z1378,Z5798,Z1378,Z1378⟩,⟨Z2217,(R (R Z6963 u70 70) u101 101),Z2217,Z2217⟩,⟨Z3035,Z7596,Z3035,Z3035⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4874,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u32 Z1425 32),Z5830,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R (R Z7009 u70 70) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3099,Z7631,Z3099,Z3099⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5164,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6142 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),(R Z7135 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7817 u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u68 Z1018 68),Z5386,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1856,(R Z6420 u101 101),Z1856,Z1856⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7280,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3596⟩,⟨⟨Z1281,Z5681,Z1281,Z1281⟩,⟨Z2084,Z6668,Z2084,Z2084⟩,⟨(R u113 Z2934 113),(R Z7486 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3831⟩⟩,⟨⟨⟨Z309,Z5026,Z309,Z309⟩,⟨Z1476,Z5863,Z1476,Z1476⟩,⟨Z2305,(R (R Z7068 u71 71) u77 77),Z2305,Z2305⟩,⟨Z3144,(R Z7710 u101 101),Z3144,Z3144⟩⟩,⟨⟨(R Z723 u70 70),Z5227,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u96 Z1648 96),Z6198,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R Z7154 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3394⟩,⟨⟨(R u85 Z1072 85),Z5430,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1931,Z6512,Z1931,Z1931⟩,⟨(R u54 Z2754 54),(R Z7416 u77 77),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3654⟩,⟨⟨Z1335,Z5724,Z1335,Z1335⟩,⟨Z2144,(R (R Z6891 u70 70) u71 71),Z2144,Z2144⟩,⟨Z2982,Z7532,Z2982,Z2982⟩,Z3862⟩⟩,⟨⟨⟨Z478,Z5069,Z478,Z478⟩,⟨(R u32 Z1520 32),Z5951,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z7087 u71 71) u101 101),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u54 Z3176 54),(R Z7746 u101 101),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5258,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6314 u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7194 u77 77) u101 101),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3446⟩,⟨⟨Z1148,Z5508,Z1148,Z1148⟩,⟨Z1990,Z6568,Z1990,Z1990⟩,⟨Z2816,(R (R Z7445 u77 77) u101 101),Z2816,Z2816⟩,Z3708⟩,⟨⟨Z1355,Z5760,Z1355,Z1355⟩,⟨Z2180,(R (R Z6937 u70 70) u77 77),Z2180,Z2180⟩,⟨Z2998,Z7578,Z2998,Z2998⟩,Z3883⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5120,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1560 96),(R Z6098 u70 70),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R Z7106 u71 71),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3235,Z7779,Z3235,Z3235⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5290,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6346 u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7240 u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3506⟩,⟨⟨(R u32 Z1221 32),Z5603,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6608 u101 101),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u54 Z2852 54),(R (R Z7464 u77 77) u101 101),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3774⟩,⟨⟨Z1390,Z5807,Z1390,Z1390⟩,⟨Z2226,(R Z6968 u70 70),Z2226,Z2226⟩,⟨(R Z3047 u115 115),Z7602,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4903,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1432 32),Z5834,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R Z7021 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3104,Z7690,Z3104,Z3104⟩⟩,⟨⟨Z677,Z5183,Z677,Z677⟩,⟨(R u96 Z1607 96),(R Z6156 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R Z7139 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3324,Z7831,Z3324,Z3324⟩⟩,⟨⟨(R u68 Z1023 68),Z5391,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u68 Z1863 68),Z6436,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2698 49),(R Z7402 u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3616⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5692,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6696,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2946,Z7492,Z2946,Z2946⟩,Z3848⟩⟩,⟨⟨⟨Z353,Z5057,Z353,Z353⟩,⟨(R Z1487 u21 21),Z5867,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2311,(R (R Z7073 u71 71) u77 77),Z2311,Z2311⟩,⟨Z3152,Z7720,Z3152,Z3152⟩⟩,⟨⟨Z740,Z5233,Z740,Z740⟩,⟨(R u96 Z1652 96),Z6218,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),(R Z7159 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3412⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5473,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R u54 Z1941 54),Z6526,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7421 u77 77),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3665⟩,⟨⟨Z1340,Z5733,Z1340,Z1340⟩,⟨Z2156,(R (R Z6895 u70 70) u71 71),Z2156,Z2156⟩,⟨Z2986,Z7537,Z2986,Z2986⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5083,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6058 u70 70),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z7092 u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3206 u118 118),Z7752,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5262,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R Z1759 u97 97),(R (R Z6319 u77 77) u101 101),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2556 113),(R Z7200 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩,⟨⟨(R u85 Z1175 85),Z5541,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2002,Z6576,Z2002,Z2002⟩,⟨Z2823,(R Z7450 u77 77),Z2823,Z2823⟩,Z3758⟩,⟨⟨Z1359,Z5767,Z1359,Z1359⟩,⟨Z2184,(R (R Z6943 u70 70) u77 77),Z2184,Z2184⟩,⟨Z3009,Z7587,Z3009,Z3009⟩,Z4746⟩⟩,⟨⟨⟨(R Z588 u11 11),Z5139,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1574 32),(R Z6114 u71 71),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R Z7121 u71 71),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3258,Z7793,Z3258,Z3258⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5304,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z6374,Z1818,Z1818⟩,⟨Z2670,(R Z7257 u101 101),Z2670,Z2670⟩,Z3528⟩,⟨⟨(R u96 Z1236 96),Z5622,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6620 u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2873,(R Z7468 u77 77),Z2873,Z2873⟩,Z3799⟩,⟨⟨Z1397,Z5811,Z1397,Z1397⟩,⟨(R u75 Z2231 75),(R (R Z6984 u70 70) u101 101),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3052,(R Z7606 u101 101),Z3052,Z3052⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨Z263,Z4923,Z263,Z263⟩,⟨(R u96 Z1446 96),Z5849,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z7042 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7701,Z3115,Z3115⟩⟩,⟨⟨Z694,Z5189,Z694,Z694⟩,⟨(R u32 Z1631 32),(R Z6164 u71 71),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2458 48),(R Z7144 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3333⟩,⟨⟨Z1028,Z5408,Z1028,Z1028⟩,⟨(R (R Z1893 u5 5) u33 33),Z6448,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u54 Z2736 54),(R Z7407 u77 77),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3620⟩,⟨⟨Z1315,Z5704,Z1315,Z1315⟩,⟨(R (R Z2133 u73 73) u97 97),Z6708,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2965,Z7500,Z2965,Z2965⟩,Z3854⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5061,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u85 Z1497 85),Z5871,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2315,(R (R Z7078 u71 71) u77 77),Z2315,Z2315⟩,⟨Z3156,Z7737,Z3156,Z3156⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5240,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u96 Z1656 96),(R Z6294 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R Z7170 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3420⟩,⟨⟨Z1095,Z5480,Z1095,Z1095⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z6538 u101 101),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨Z2796,(R (R Z7436 u77 77) u101 101),Z2796,Z2796⟩,Z3684⟩,⟨⟨Z1347,Z5743,Z1347,Z1347⟩,⟨Z2166,(R Z6903 u70 70),Z2166,Z2166⟩,⟨Z2990,(R Z7542 u101 101),Z2990,Z2990⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5103,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z6070 u70 70) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z7097 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,(R Z7769 u101 101),Z3222,Z3222⟩⟩,⟨⟨Z920,Z5266,Z920,Z920⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6326 u77 77),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2628,(R Z7207 u101 101),Z2628,Z2628⟩,Z3462⟩,⟨⟨(R u85 Z1187 85),Z5560,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2025 u71 71) u101 101),Z6590,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z2834 u115 115),(R Z7454 u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3762⟩,⟨⟨Z1369,Z5786,Z1369,Z1369⟩,⟨Z2188,(R (R Z6951 u70 70) u101 101),Z2188,Z2188⟩,⟨(R (R Z3023 u51 51) u57 57),Z7591,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4759⟩⟩,⟨⟨⟨(R u75 (R u68 Z599 68) 75),Z5143,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u32 Z1579 32),(R Z6128 u71 71),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z7126 u71 71),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,(R Z7800 u101 101),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5308,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1845,Z6400,Z1845,Z1845⟩,⟨Z2674,Z7264,Z2674,Z2674⟩,Z3557⟩,⟨⟨(R u96 Z1244 96),Z5648,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6632,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R Z7473 u77 77),Z2891,Z2891⟩,Z3817⟩,⟨⟨Z1401,Z5815,Z1401,Z1401⟩,⟨Z2236,(R Z6994 u70 70),Z2236,Z2236⟩,⟨Z3066,(R Z7611 u101 101),Z3066,Z3066⟩,Z4821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 Z184 68),Z4868,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1408,Z5826,Z1408,Z1408⟩,⟨(R u48 Z2249 48),(R Z7006 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3081,Z7620,Z3081,Z3081⟩⟩,⟨⟨Z628,Z5152,Z628,Z628⟩,⟨(R u96 Z1600 96),(R (R Z6138 u71 71) u101 101),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R Z7131 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7814 u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1015 u4 4),Z5368,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1852,Z6415,Z1852,Z1852⟩,⟨(R Z2679 u115 115),(R Z7270 u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3572⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5656,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6652,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2928 113),(R Z7483 u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4934,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1457 96),Z5859,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2300,(R Z7050 u71 71),Z2300,Z2300⟩,⟨Z3132,(R Z7706 u101 101),Z3132,Z3132⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5217,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨(R u96 Z1645 96),(R Z6175 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R (R Z7150 u71 71) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3375⟩,⟨⟨Z1037,Z5423,Z1037,Z1037⟩,⟨(R u54 Z1927 54),(R Z6504 u101 101),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2748 54),(R Z7413 u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3641⟩,⟨⟨Z1327,Z5720,Z1327,Z1327⟩,⟨Z2139,(R (R Z6887 u70 70) u71 71),Z2139,Z2139⟩,⟨Z2973,(R Z7523 u101 101),Z2973,Z2973⟩,Z3859⟩⟩,⟨⟨⟨Z471,Z5066,Z471,Z471⟩,⟨(R u85 Z1507 85),(R Z5922 u101 101),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7084 u71 71),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨(R u54 Z3166 54),(R Z7742 u101 101),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5247,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6306 u77 77),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),(R Z7191 u77 77),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3437⟩,⟨⟨(R u85 Z1122 85),Z5500,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1980,Z6558,Z1980,Z1980⟩,⟨(R Z2810 u51 51),(R Z7442 u77 77),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3703⟩,⟨⟨Z1352,Z5752,Z1352,Z1352⟩,⟨Z2171,(R (R Z6933 u70 70) u77 77),Z2171,Z2171⟩,⟨Z2995,Z7550,Z2995,Z2995⟩,Z3880⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5116,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1557 96),(R Z6088 u70 70),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),(R Z7103 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3229,(R Z7775 u101 101),Z3229,Z3229⟩⟩,⟨⟨(R Z931 u81 81),Z5287,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u3 Z1783 3),(R Z6340 u77 77),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7224,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3493⟩,⟨⟨(R u32 Z1212 32),Z5583,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),(R Z6602 u101 101),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u54 Z2841 54),(R Z7460 u77 77),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3769⟩,⟨⟨(R Z1383 u11 11),Z5799,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u75 Z2219 75),(R Z6964 u70 70),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3038,(R Z7597 u101 101),Z3038,Z3038⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4875,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1426 32),Z5831,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),(R (R Z7010 u70 70) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3100,Z7632,Z3100,Z3100⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5167,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),(R Z6143 u71 71),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),(R Z7136 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3318,Z7827,Z3318,Z3318⟩⟩,⟨⟨Z1019,Z5387,Z1019,Z1019⟩,⟨(R u68 Z1857 68),Z6422,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7398 u77 77),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3613⟩,⟨⟨Z1284,Z5684,Z1284,Z1284⟩,⟨(R (R Z2105 u9 9) u33 33),Z6670,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2936 113),(R Z7487 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3832⟩⟩,⟨⟨⟨Z310,Z5028,Z310,Z310⟩,⟨Z1479,Z5864,Z1479,Z1479⟩,⟨Z2306,(R (R Z7069 u71 71) u77 77),Z2306,Z2306⟩,⟨Z3145,(R Z7711 u101 101),Z3145,Z3145⟩⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨(R u96 Z1649 96),(R Z6202 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R Z7155 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3395⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5453,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u54 Z1932 54),Z6518,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7417 u77 77),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3656⟩,⟨⟨Z1336,Z5727,Z1336,Z1336⟩,⟨Z2145,(R (R Z6892 u70 70) u71 71),Z2145,Z2145⟩,⟨Z2983,Z7533,Z2983,Z2983⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5070,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),(R (R Z6030 u70 70) u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7088 u71 71),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3181,(R Z7747 u101 101),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5259,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,(R Z6316 u77 77),Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7195 u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3447⟩,⟨⟨Z1167,Z5531,Z1167,Z1167⟩,⟨Z1991,(R Z6570 u101 101),Z1991,Z1991⟩,⟨Z2817,(R Z7446 u77 77),Z2817,Z2817⟩,Z3716⟩,⟨⟨Z1356,Z5764,Z1356,Z1356⟩,⟨Z2181,(R (R (R Z6938 u70 70) u77 77) u101 101),Z2181,Z2181⟩,⟨Z2999,Z7579,Z2999,Z2999⟩,Z3884⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),Z5122,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1561 96),(R Z6100 u70 70),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),(R Z7118 u71 71),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3236,Z7780,Z3236,Z3236⟩⟩,⟨⟨Z936,Z5293,Z936,Z936⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6348 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2665,Z7242,Z2665,Z2665⟩,Z3510⟩,⟨⟨(R u96 Z1229 96),Z5617,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R Z6614 u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u54 Z2853 54),(R (R Z7465 u77 77) u101 101),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3793⟩,⟨⟨(R u75 Z1394 75),Z5808,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2228 75),(R Z6970 u70 70),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3049 u115 115),Z7603,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4904,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u96 Z1440 96),Z5835,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R (R Z7038 u71 71) u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,(R Z7697 u101 101),Z3105,Z3105⟩⟩,⟨⟨Z678,Z5184,Z678,Z678⟩,⟨(R u96 Z1608 96),(R Z6158 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R Z7141 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3326,Z7832,Z3326,Z3326⟩⟩,⟨⟨Z1024,Z5393,Z1024,Z1024⟩,⟨Z1865,Z6440,Z1865,Z1865⟩,⟨(R u113 Z2718 113),(R (R Z7403 u77 77) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3617⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5696,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2110,Z6698,Z2110,Z2110⟩,⟨Z2958,(R Z7493 u101 101),Z2958,Z2958⟩,Z3849⟩⟩,⟨⟨⟨Z357,Z5058,Z357,Z357⟩,⟨(R Z1488 u21 21),Z5868,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2312,(R (R (R Z7074 u71 71) u77 77) u101 101),Z2312,Z2312⟩,⟨Z3153,(R Z7733 u101 101),Z3153,Z3153⟩⟩,⟨⟨(R Z746 u11 11),Z5236,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1653 96),Z6222,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),(R Z7160 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3415⟩,⟨⟨(R u85 Z1083 85),Z5476,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u54 Z1943 54),Z6528,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2787,(R Z7422 u77 77),Z2787,Z2787⟩,Z3666⟩,⟨⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2162,(R (R Z6898 u70 70) u71 71),Z2162,Z2162⟩,⟨Z2987,Z7538,Z2987,Z2987⟩,Z3869⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5085,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1532 32),(R Z6060 u70 70),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R Z7093 u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3208 u118 118),Z7753,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5263,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6320 u77 77) u101 101),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),(R Z7201 u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3455⟩,⟨⟨(R u85 Z1178 85),Z5543,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2009,Z6580,Z2009,Z2009⟩,⟨Z2827,(R Z7451 u77 77),Z2827,Z2827⟩,Z3759⟩,⟨⟨Z1360,Z5779,Z1360,Z1360⟩,⟨Z2185,(R (R Z6944 u70 70) u77 77),Z2185,Z2185⟩,⟨Z3018,Z7588,Z3018,Z3018⟩,Z4751⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u11 11),Z5140,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1575 32),(R Z6118 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),(R Z7122 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,Z7794,Z3260,Z3260⟩⟩,⟨⟨Z967,Z5305,Z967,Z967⟩,⟨Z1821,Z6388,Z1821,Z1821⟩,⟨Z2671,Z7258,Z2671,Z2671⟩,Z3536⟩,⟨⟨(R u96 Z1238 96),Z5624,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6624 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2885,(R Z7470 u77 77),Z2885,Z2885⟩,Z3810⟩,⟨⟨(R u75 Z1398 75),Z5812,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2232,(R Z6985 u70 70),Z2232,Z2232⟩,⟨Z3054,(R Z7608 u101 101),Z3054,Z3054⟩,Z4799⟩⟩⟩,⟨⟨⟨⟨Z267,Z4926,Z267,Z267⟩,⟨(R u96 Z1450 96),Z5853,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R Z7043 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z7702,Z3121,Z3121⟩⟩,⟨⟨Z695,Z5192,Z695,Z695⟩,⟨(R u32 Z1636 32),(R Z6166 u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2461 48),(R (R Z7145 u71 71) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3335⟩,⟨⟨(R u68 Z1029 68),Z5413,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6496,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u54 Z2738 54),(R Z7408 u77 77),(R u54 Z2738 54),(R u54 Z2738 54)⟩,Z3632⟩,⟨⟨Z1316,Z5705,Z1316,Z1316⟩,⟨(R (R Z2134 u73 73) u97 97),Z6710,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7513,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3855⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5062,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1499,Z5872,Z1499,Z1499⟩,⟨Z2319,(R (R Z7079 u71 71) u77 77),Z2319,Z2319⟩,⟨Z3157,Z7738,Z3157,Z3157⟩⟩,⟨⟨Z777,Z5242,Z777,Z777⟩,⟨(R u96 Z1657 96),(R Z6295 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R Z7171 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3432⟩,⟨⟨(R u54 Z1111 54),Z5482,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z6540 u101 101),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨Z2797,(R Z7437 u77 77),Z2797,Z2797⟩,Z3688⟩,⟨⟨Z1348,Z5744,Z1348,Z1348⟩,⟨Z2167,(R Z6906 u70 70),Z2167,Z2167⟩,⟨Z2991,(R Z7543 u101 101),Z2991,Z2991⟩,Z3875⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5104,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1547 96),(R (R Z6072 u70 70) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R Z7098 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3223,(R Z7770 u101 101),Z3223,Z3223⟩⟩,⟨⟨Z922,Z5267,Z922,Z922⟩,⟨Z1765,(R Z6328 u77 77),Z1765,Z1765⟩,⟨Z2645,Z7217,Z2645,Z2645⟩,Z3465⟩,⟨⟨(R u85 Z1189 85),Z5561,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2026 u71 71) u101 101),Z6592,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R Z2835 u115 115),(R Z7455 u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3763⟩,⟨⟨Z1371,Z5792,Z1371,Z1371⟩,⟨Z2189,(R Z6958 u70 70),Z2189,Z2189⟩,⟨(R (R Z3025 u51 51) u57 57),Z7593,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4760⟩⟩,⟨⟨⟨(R u75 (R u68 Z600 68) 75),Z5144,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1580 32),(R Z6130 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R Z7127 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7801 u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5309,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1846,Z6406,Z1846,Z1846⟩,⟨(R Z2675 u115 115),(R Z7265 u101 101),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3559⟩,⟨⟨(R u96 Z1245 96),Z5649,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6640,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),(R Z7475 u77 77),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3818⟩,⟨⟨(R u75 Z1402 75),Z5816,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2242,(R Z7000 u70 70),Z2242,Z2242⟩,⟨Z3075,Z7614,Z3075,Z3075⟩,Z4829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29625 ok29625)
