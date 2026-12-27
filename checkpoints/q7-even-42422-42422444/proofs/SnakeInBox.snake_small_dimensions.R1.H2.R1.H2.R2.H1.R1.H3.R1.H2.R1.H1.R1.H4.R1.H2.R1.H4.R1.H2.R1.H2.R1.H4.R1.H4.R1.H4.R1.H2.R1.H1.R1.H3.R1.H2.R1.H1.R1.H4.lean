import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31245 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3506491) (lf 2113540) (lf 2113540)) (node (lf 1400875) (lf 6863008537417445982238) (lf 1400875) (lf 1400875)) (node (lf 119860593524939) (lf 82472499068936) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621357445551554600) (lf 130855977467986) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1216014783430770703) (lf 3506545) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8781505959783715651750) (lf 9150539918246993887276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 1044912087149379596) (lf 14027448525) (lf 14027448525)) (lf 16175194343)) (node (node (lf 13745439023113) (lf 7379517363785671557136) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 1071945231396356108) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 93468555034646) (lf 8120901657) (lf 8120901657)) (lf 136904768684216)) (node (node (lf 122606218076311) (lf 9297870667660967264284) (lf 122606218076311) (lf 122606218076311)) (node (lf 1056831) (lf 11141390374) (lf 1056831) (lf 1056831)) (node (lf 6376087639) (lf 8781559996377811468324) (lf 6376087639) (lf 6376087639)) (lf 3211535))) (node (node (node (lf 1630375) (lf 3457353) (lf 1630375) (lf 1630375)) (node (lf 59926403964965) (lf 7896107270340352737310) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 9224137723566407106568) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855486620552901755048) (lf 16509747316) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361882121) (lf 3441021) (lf 44531361882121) (lf 44531361882121)) (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 115458251046926) (lf 119861130461395) (lf 119861130461395)) (lf 111225898279994892218925104)) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 1044923633766301710) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1062931983217033238) (lf 52232909905947) (lf 52232909905947)) (lf 68727732084797)) (node (node (lf 29140078370853) (lf 6862999529118679597084) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 1107978977626996778) (lf 1450145) (lf 1450145)) (node (lf 778333) (lf 7453376409769309945894) (lf 778333) (lf 778333)) (lf 3408153))) (node (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577741) (lf 7379472340983537303592) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 78074720927756) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 9076861049233799479378) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 6862891436130552741904) (lf 1220629) (lf 1220629)) (node (lf 103366241058964) (lf 88520082333708) (lf 103366241058964) (lf 103366241058964)) (node (lf 1761367) (lf 1107963581578510350) (lf 1761367) (lf 1761367)) (lf 8389566517)) (node (node (lf 33537051025429) (lf 6641602569237720039448) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 1107974028952256532) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 127553684439066) (lf 122610245066907) (lf 122610245066907)) (lf 16846348511)) (node (node (lf 161631296618535) (lf 7600977378459460927516) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167328839) (lf 108862456627270) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 137450362978346) (lf 1777873) (lf 1777873)) (lf 3473695))) (node (node (node (lf 9887797121270329483268) (lf 3309929) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026049810471) (lf 7822230229749414133804) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 9224110704167666089996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057627309)) (node (node (lf 30238650343447) (lf 7600815242275805528080) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 945844441561317384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 111060607123476) (lf 135804116164759) (lf 135804116164759)) (lf 16577650871)) (node (node (lf 8117288054694580748428) (lf 8043708241229526974488) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228341807) (lf 747686059164614682) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 91270471270436) (lf 8389369941) (lf 8389369941)) (lf 3260675)) (node (node (lf 89464347826477860678565896) (lf 6641602572536254922782) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638077641) (lf 129753177555052) (lf 15638077641) (lf 15638077641)) (node (lf 15638257863) (lf 115462009143366) (lf 15638257863) (lf 15638257863)) (lf 3506473)))) (node (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 8043600158137004769310) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 7748326140072920563720) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 129757942218856) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 9298276000423524368428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 8781316789903305113614) (lf 14027432137) (lf 14027432137)) (lf 132507191861423)) (node (node (lf 84628054252200188107210772) (lf 7527172381168909221904) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 725160913396727822) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 111060741341206) (lf 14564384921) (lf 14564384921)) (lf 8255135803)) (node (node (lf 8191210140627843104910) (lf 8043537106642709839900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056825) (lf 1062940782329954342) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 93469628776486) (lf 6376054815) (lf 6376054815)) (lf 3408145))) (node (node (node (lf 22541129293829) (lf 3195211) (lf 22541129293829) (lf 22541129293829)) (node (lf 59926403915789) (lf 8043699237328807100446) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 127552476479496) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1062958371496099910) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11879653521) (lf 7896134305132256542774) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 9530408974) (lf 1744981) (lf 1744981)) (lf 1085498367919390896)) (node (node (lf 1270046982769180699) (lf 6420178589958019465240) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 855787295844155546) (lf 1107974028549603342) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 50033349713947) (lf 7305649328194964455450) (lf 50033349713947) (lf 50033349713947)) (lf 114852675792889672658419772)) (node (node (lf 1315079681179164676) (lf 7379535384781250838556) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 15369674953) (lf 13557309514) (lf 15369674953) (lf 15369674953)) (node (lf 761937) (lf 945847188998209574) (lf 761937) (lf 761937)) (lf 3522841))) (node (node (node (lf 110512261177481) (lf 3539291) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884109) (lf 7379517376979811090472) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 81373255860236) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868396) (lf 1108015258625015916) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 29138736029701) (lf 8043483056850111528976) (lf 29138736029701) (lf 29138736029701)) (node (lf 65424767508503) (lf 93469293944874) (lf 65424767508503) (lf 65424767508503)) (node (lf 65427317907527) (lf 84672327663636) (lf 65427317907527) (lf 65427317907527)) (lf 66528305913909)) (node (node (lf 85835946946058649289785356) (lf 8043564126041450856472) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107741) (lf 765700457405693974) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 135250265948186) (lf 120410684874907) (lf 120410684874907)) (lf 16577847519)) (node (node (lf 11745435815) (lf 8043744272225569259548) (lf 11745435815) (lf 11745435815)) (node (lf 14430052551) (lf 1044946175029739594) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 8560235099588448108586) (lf 1892581) (lf 1892581)) (lf 3195173))) (node (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 9150395803058917769260) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 93467883945996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9298240007368016167116)) (node (node (lf 1252030385236410391) (lf 6862963493724590800912) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8120639543) (lf 1107974028146950152) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571222) (lf 130851816718356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528440393833)) (node (node (lf 1302559) (lf 6420178592157042720796) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 909815645750247450) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 7748398213060121411620) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 128105521160359) (lf 7895981169550786134046) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012041) (lf 137449758998644) (lf 15638012041) (lf 15638012041)) (node (lf 16040911015) (lf 13288505414) (lf 16040911015) (lf 16040911015)) (lf 3244331)))) (node (node (node (node (lf 1237129) (lf 3547567) (lf 1237129) (lf 1237129)) (node (lf 102266259734699) (lf 7600896314765679738910) (lf 102266259734699) (lf 102266259734699)) (node (lf 100344827939109294114947084) (lf 7453223270889304653832) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 137454523727976) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892837519) (lf 3449251) (lf 13892837519) (lf 13892837519)) (node (lf 3288702993) (lf 7600959373956556062766) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 90169483231246) (lf 14027399313) (lf 14027399313)) (lf 16040911023)) (node (node (lf 119307280507029) (lf 8043708236831480463376) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 747686058359308302) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 10067279894) (lf 16711885001) (lf 16711885001)) (lf 139105067032763)) (node (node (lf 270365) (lf 7600833263271384809500) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 11409825834) (lf 1564857) (lf 1564857)) (node (lf 1827035) (lf 111061815083046) (lf 1827035) (lf 1827035)) (lf 3522833))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 9150512888952648220702) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 135249057988616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 1044946172009840714) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015053) (lf 6420151563962208682000) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538661720085) (lf 8043699252721969889338) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368595) (lf 909805197839646734) (lf 14564368595) (lf 14564368595)) (lf 1007733)) (node (node (lf 120409073885339) (lf 7600770210677578252312) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126003273486385306) (lf 693635715132768276) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608357357961242) (lf 91269800181786) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 139105067180221)) (node (node (lf 125906229502117) (lf 7896044218846057807900) (lf 125906229502117) (lf 125906229502117)) (node (lf 15302492360) (lf 15839010924) (lf 15302492360) (lf 15302492360)) (node (lf 106390194915959185433296928) (lf 108863060230186) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391773))) (node (node (node (lf 15944059559941) (lf 3440993) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709976289488486540) (lf 6641611587432091074604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 9224038646573628030988) (lf 114912858267791) (lf 114912858267791)) (lf 132507057873069)) (node (node (lf 117108525703317) (lf 6862900443329807499280) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544570728470) (lf 725157614459142152) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 103367511432038939215052822) (lf 9224110708565712601108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986667575)) (node (node (lf 86322065875085) (lf 7379517368183718068248) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091067) (lf 945838393777602582) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 8707809043382299934746) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 137454927200446)) (node (node (lf 1384489) (lf 9298275991627431346204) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 1126010968322555978) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 9076743933653255077930) (lf 15906709733) (lf 15906709733)) (lf 3162407))) (node (node (node (lf 112161730035853) (lf 3285391) (lf 112161730035853) (lf 112161730035853)) (node (lf 131403519221931) (lf 8855274919476792344620) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436465225) (lf 115458116829196) (lf 5436465225) (lf 5436465225)) (lf 9298226494919463764140)) (node (node (lf 10671562903) (lf 8043555114444149587984) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 725162012774154252) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 8707809040083765051412) (lf 5973401673) (lf 5973401673)) (lf 113643749955258445950812216)) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292335) (lf 88521021751322) (lf 12819292335) (lf 12819292335)) (node (lf 14832853149) (lf 115459727441956) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 128105521160357) (lf 7379481342685233922078) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486237360290627659) (lf 78074452492296) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9076870068535266164902) (lf 127556905664586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457325)))) (node (node (node (node (lf 1368207) (lf 3293511) (lf 1368207) (lf 1368207)) (node (lf 128655344124075) (lf 8855274911780210950174) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912724082829) (lf 7748380183268449107976) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 137454792163436) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583703057) (lf 8855364992568851546158) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 8781415869095107444750) (lf 6107619411) (lf 6107619411)) (lf 62129856946281)) (node (node (lf 7969822190145161576596) (lf 6346382606463792283672) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751533025091610) (lf 9530515470) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1794139) (lf 8707773012386257649686) (lf 1794139) (lf 1794139)) (lf 1135045110511911098)) (node (node (lf 1319069) (lf 6862972507520915324956) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 945849391041364010) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 130853024677926) (lf 14967038111) (lf 14967038111)) (lf 3277079))) (node (node (node (lf 9740205152083657170948) (lf 3277139) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460059277) (lf 8855419026968287068190) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556295) (lf 8707809033486695284744) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 9224480033421971603530) (lf 16846250155) (lf 16846250155))) (node (node (lf 6493974569610265067656) (lf 8043465042451602014224) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915996881045) (lf 8855419042361449857082) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 945833994858676238) (lf 14295916693) (lf 14295916693)) (lf 1007699)) (node (node (lf 119859250954395) (lf 6715371531134182948888) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124077) (lf 10805739540) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 765696606833295386) (lf 138003542139083) (lf 138003542139083)) (lf 139104999932092)) (node (node (lf 125356406538405) (lf 9297996768450533867548) (lf 125356406538405) (lf 125356406538405)) (node (lf 47834058006599) (lf 16778535034) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 129753781469226) (lf 1826977) (lf 1826977)) (lf 3522845))) (node (node (node (lf 42333143932933) (lf 3539297) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189349391) (lf 6862999537914772619308) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439694991) (lf 6272586616372495335436) (lf 122609439694991) (lf 122609439694991)) (lf 139104396091621)) (node (node (lf 116560313385109) (lf 7895918111459421437968) (lf 116560313385109) (lf 116560313385109)) (node (lf 855785096552431766) (lf 747686057956655112) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 7748398204264028389396) (lf 122609976631495) (lf 122609976631495)) (lf 136905775440055)) (node (node (lf 103914386137229) (lf 8043618169236979400728) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 88520753315862) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 1044919783730774042) (lf 6241869909) (lf 6241869909)) (lf 1056881)) (node (node (lf 57727112241189) (lf 7600815249972386922526) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593320968) (lf 1126015366369067090) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15906676901) (lf 1071950177588068394) (lf 15906676901) (lf 15906676901)) (lf 3309863))) (node (node (node (lf 43432789811215) (lf 3408241) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105904783) (lf 8855337969871575646252) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448785) (lf 9396191244) (lf 5436448785) (lf 5436448785)) (lf 1648379043718479918)) (node (node (lf 12282224791) (lf 7379481334988652527632) (lf 12282224791) (lf 12282224791)) (node (lf 12416639145) (lf 10805673996) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 90170020102166) (lf 8120901717) (lf 8120901717)) (lf 136905775456441)) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564831) (lf 11007172644) (lf 1564831) (lf 1564831)) (node (lf 16980353229) (lf 11006804004) (lf 16980353229) (lf 16980353229)) (lf 3326217)) (node (node (lf 8560081976655523119240) (lf 6862999530218191224862) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 120410416455883) (lf 9076437670186895654920) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 135253487173706) (lf 62129453998121) (lf 62129453998121)) (lf 3457327))))) (node (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 163830319906859) (lf 7379517371482252951582) (lf 163830319906859) (lf 163830319906859)) (node (lf 128656686547147) (lf 7748308125674411048968) (lf 128656686547147) (lf 128656686547147)) (node (lf 1621361843598065704) (lf 14093811794) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10671497359) (lf 3539313) (lf 10671497359) (lf 10671497359)) (node (lf 8781442908838841073806) (lf 9298113870836938735660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 1107962482066882572) (lf 14027448521) (lf 14027448521)) (lf 132507192058031)) (node (node (lf 31337759301653) (lf 7527091316375616405520) (lf 31337759301653) (lf 31337759301653)) (node (lf 16711622837) (lf 88520082227212) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 7748398205363540017174) (lf 14564384981) (lf 14564384981)) (lf 2056315)) (node (node (lf 105014032031887) (lf 6641584557038233780252) (lf 105014032031887) (lf 105014032031887)) (node (lf 499769) (lf 891803996489564198) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 9076707901557701165092) (lf 6376087631) (lf 6376087631)) (lf 3244303))) (node (node (node (lf 891803995751956616) (lf 3490121) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 59926403964941) (lf 8043681222930297585694) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 108860778528776) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150634525732254580904) (lf 16778215540) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44533509398537) (lf 3473789) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686313) (lf 8855364995867386429492) (lf 11879686313) (lf 11879686313)) (node (lf 14363033811) (lf 127552879132686) (lf 14363033811) (lf 14363033811)) (lf 132507192107241)) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610987) (lf 1062938032275816462) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626341195851) (lf 1107967979625021462) (lf 67626341195851) (lf 67626341195851)) (lf 68727732019293)) (node (node (lf 24741763391493) (lf 6863008536317934354460) (lf 24741763391493) (lf 24741763391493)) (node (lf 855787295642878112) (lf 1125993376136511530) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 778321) (lf 8781541983078813581350) (lf 778321) (lf 778321)) (lf 3424537))) (node (node (node (lf 13490266249) (lf 3539287) (lf 13490266249) (lf 13490266249)) (node (lf 103915460010125) (lf 9297933724652820332584) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330831) (lf 7453124193896525578252) (lf 61029271330831) (lf 61029271330831)) (node (lf 68727060930605) (lf 1071972167820623954) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 15944596496389) (lf 7379400270195359711248) (lf 15944596496389) (lf 15944596496389)) (node (lf 846777897163456660) (lf 88520216551438) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65426781003847) (lf 82473304375316) (lf 65426781003847) (lf 65426781003847)) (lf 7852433461)) (node (node (lf 51129237069845) (lf 7527046284777389129752) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 1125988427461771284) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 129752707727386) (lf 138003676356811) (lf 138003676356811)) (lf 16846348479)) (node (node (lf 161631833489447) (lf 8043699236229295472668) (lf 161631833489447) (lf 161631833489447)) (node (lf 118211393167559) (lf 1107994370789785670) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 8781541985277836836906) (lf 1777825) (lf 1777825)) (lf 3490079))) (node (node (node (lf 9887797121271134789636) (lf 3342697) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34637770743823) (lf 7896017206044386557996) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 91268860657676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104127590605)) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220062870) (lf 1044923633363648520) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804653068439) (lf 115458653700116) (lf 135804653068439) (lf 135804653068439)) (lf 135805189939383)) (node (node (lf 8117414157133615939732) (lf 8043744270026546003992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341791) (lf 10805788698) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 7305658340891777351716) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 97318121824421) (lf 6862963501421172195358) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 1108015261510713452) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 127556637229126) (lf 15638257831) (lf 15638257831)) (lf 3522857)))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 129204361732267) (lf 9150404802561591132190) (lf 129204361732267) (lf 129204361732267)) (node (lf 59929625469003) (lf 693629117190586376) (lf 59929625469003) (lf 59929625469003)) (node (lf 128108608430249) (lf 130857453863016) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124972175) (lf 3375481) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288719401) (lf 7600869301964008489006) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 82472901722126) (lf 16174948557) (lf 16174948557)) (lf 16040943823)) (node (node (lf 84628054252200188107210760) (lf 7600959357463881646096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9150418326558640242840) (lf 725162012908371982) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 115458787917846) (lf 14564368585) (lf 14564368585)) (lf 16980599019)) (node (node (lf 8191210140627843072142) (lf 6641602571436743295004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1056817) (lf 1071947981584711718) (lf 1056817) (lf 1056817)) (node (lf 6375989279) (lf 8707628905994274553894) (lf 6375989279) (lf 6375989279)) (lf 3440913))) (node (node (node (lf 40133315338245) (lf 3244363) (lf 40133315338245) (lf 40133315338245)) (node (lf 90673421238059478307651596) (lf 7896134291938117009438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738445) (lf 129751499767816) (lf 14832738445) (lf 14832738445)) (node (lf 16846266603) (lf 945866980207509578) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429036952849072136) (lf 5756068777307456864272) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16174686377) (lf 8043744286519220420662) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 135249460641806) (lf 64327135158293) (lf 64327135158293)) (lf 1085498367650955440)) (node (node (lf 1270064574955225115) (lf 6641539518842936737816) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1126004373065261226) (lf 1125988427059118094) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626072694811) (lf 7748371185964799000602) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792889672658288700)) (node (node (lf 1315079681447600132) (lf 7527109337371195686940) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 15369674957) (lf 13557047370) (lf 15369674957) (lf 15369674957)) (node (lf 729169) (lf 9076743931454231822374) (lf 729169) (lf 729169)) (lf 3244315))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 6936768500368374268044) (lf 7896026211044618059816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967755) (lf 7453151215494289850380) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639371844329504812) (lf 1108016358136643694) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801187861) (lf 6346391609265000529936) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 10805583988) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 90169885884436) (lf 65426780905495) (lf 65426780905495)) (lf 68727329169461)) (node (node (lf 85837127663781805736280084) (lf 6715425574329711493144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 10805755926) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 137449289236506) (lf 138003407855771) (lf 138003407855771)) (lf 16577847487)) (node (node (lf 12282306727) (lf 8855419025868775440412) (lf 12282306727) (lf 12282306727)) (node (lf 15503794375) (lf 1071967772794011722) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 8707809052178392956970) (lf 1925349) (lf 1925349)) (lf 3227941))) (node (node (node (lf 94568470151309) (lf 3342701) (lf 94568470151309) (lf 94568470151309)) (node (lf 91277957943850287122137102) (lf 9297969755648862617644) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092016033906830) (lf 7748398199865981878284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9298240007368016167084)) (node (node (lf 1252047977422454807) (lf 7379472327789397770256) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3825639465) (lf 725157614727577612) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 9933062164) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528440393817)) (node (node (lf 17044242358287) (lf 6641539521041959993372) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 909811795781828634) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 8707628904894762926116) (lf 14832853205) (lf 14832853205)) (lf 3449251)) (node (node (lf 97318121808009) (lf 8043555122140730982430) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 1126035157578367094) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781959) (lf 135253218738246) (lf 16577781959) (lf 16577781959)) (lf 3309867)))) (node (node (node (node (lf 1368201) (lf 3162439) (lf 1368201) (lf 1368201)) (node (lf 1053944579064430763) (lf 7822257243650597011486) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12249124504285802504204) (lf 7748371176069194350600) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 128108474212521) (lf 130857722298476) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113811198828687) (lf 3473785) (lf 113811198828687) (lf 113811198828687)) (node (lf 7583703085) (lf 9150485876150976970798) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 91268994875406) (lf 16174948497) (lf 16174948497)) (lf 16040714415)) (node (node (lf 119307280490633) (lf 9150512881256066826256) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624193450011) (lf 765700456868823054) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564270233) (lf 135249997512726) (lf 14564270233) (lf 14564270233)) (lf 16846250203)) (node (node (lf 270361) (lf 8043555121041219354652) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 11409563690) (lf 1564849) (lf 1564849)) (node (lf 14967070879) (lf 115459861659686) (lf 14967070879) (lf 14967070879)) (lf 3178773))) (node (node (node (lf 40134926016521) (lf 3490125) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059301) (lf 9298086841542593069086) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 137448081276936) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 9076861044835752968266) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 7526956208386795044880) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299813) (lf 8043708259921224646714) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311307530389) (lf 9076707889463073259534) (lf 119311307530389) (lf 119311307530389)) (lf 958547)) (node (node (lf 102265185861787) (lf 7895918115857467949080) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126004372998013082) (lf 738678859507204116) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 121510733439179) (lf 93468823470106) (lf 121510733439179) (lf 121510733439179)) (lf 139105067049149)) (node (node (lf 98967590600869) (lf 8043618171436002656284) (lf 98967590600869) (lf 98967590600869)) (node (lf 15302557896) (lf 15973228654) (lf 15302557896) (lf 15302557896)) (node (lf 1827037) (lf 111062083518506) (lf 1827037) (lf 1827037)) (lf 3440925))) (node (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 7527055302971760164908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 82472767504396) (lf 122609439695047) (lf 122609439695047)) (lf 139104127639757)) (node (node (lf 117110136316053) (lf 7379409277394614468624) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 725160912994074632) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 6272640663966070390804) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791)) (node (node (lf 121506572230805) (lf 7600878297068635340824) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 1044923634303172630) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 8781596019677272358938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 135255903944894)) (node (node (lf 26940786663461) (lf 6715371534432717832222) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 1062964971585765458) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 9224317886243199926314) (lf 1908965) (lf 1908965)) (lf 3211559))) (node (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 131403519221927) (lf 7527172396562072010796) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965263) (lf 127552744914956) (lf 7583965263) (lf 7583965263)) (lf 9298240007367613317292)) (node (node (lf 100615985504407) (lf 8855211853688846254096) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639529) (lf 738678858970333196) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 945837293393559572) (lf 8120901719) (lf 8120901719)) (lf 113643749955258445145505848)) (node (node (lf 52228882915343) (lf 7526983236581629083676) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564855) (lf 1107974029354909722) (lf 1564855) (lf 1564855)) (node (lf 14832804045) (lf 127554355527716) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 128104447385737) (lf 7600842271570151194654) (lf 128104447385737) (lf 128104447385737)) (node (lf 181424653697099) (lf 7453124191697502322696) (lf 181424653697099) (lf 181424653697099)) (node (lf 1908841) (lf 129755928952906) (lf 1908841) (lf 1908841)) (lf 3506477)))) (node (node (node (node (lf 1630351) (lf 3342663) (lf 1630351) (lf 1630351)) (node (lf 1417261) (lf 9150422816960100646942) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 93467615510536) (lf 14832738507) (lf 14832738507)) (node (lf 136904835670185) (lf 15972860014) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 3219847) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879702701) (lf 9150512897748741242926) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157846528083) (lf 9224137726864941989902) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 111225898279995991999184976)) (node (node (lf 7969822190145161576584) (lf 6715317487938654404632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916399583387) (lf 891801246435426318) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398212635) (lf 8560235088593331830806) (lf 51133398212635) (lf 51133398212635)) (lf 2072701)) (node (node (lf 1319065) (lf 7527055294175667142684) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 1044928582843695146) (lf 1548449) (lf 1548449)) (node (lf 1827023) (lf 11141021734) (lf 1827023) (lf 1827023)) (lf 3293463))) (node (node (node (lf 10268844169) (lf 3342675) (lf 10268844169) (lf 10268844169)) (node (lf 130303739125901) (lf 9150566932148176764958) (lf 130303739125901) (lf 130303739125901)) (node (lf 43435743043599) (lf 945830696323792904) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 8707908153360427843666) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850316) (lf 5829873768000938803216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103366442524836) (lf 9150566947541339553850) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564368533) (lf 9076743918260092289038) (lf 14564368533) (lf 14564368533)) (lf 1666398940256174162)) (node (node (lf 119859250970779) (lf 7379454317788934766616) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124061) (lf 891801246838079508) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 108861986488346) (lf 138003542139035) (lf 138003542139035)) (lf 1139548160517701820)) (node (node (lf 125356406571173) (lf 7527172387765978988572) (lf 125356406571173) (lf 125356406571173)) (node (lf 1468220762757857351) (lf 909835987185123398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810649) (lf 130853293113386) (lf 1810649) (lf 1810649)) (lf 3359007))) (node (node (node (lf 42334217805837) (lf 3178857) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 7379508371979579588652) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717199) (lf 84671790792716) (lf 131405532717199) (lf 131405532717199)) (lf 132507057823917)) (node (node (lf 116560313417877) (lf 8043492064049366286352) (lf 116560313417877) (lf 116560313417877)) (node (lf 1107989974287311014) (lf 765700456466169864) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804653068499) (lf 8560054943508725055508) (lf 135804653068499) (lf 135804653068499)) (lf 136905775308983)) (node (node (lf 121506572181645) (lf 7896107267041817853976) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091053) (lf 1107974029086474262) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 1062934182240288794) (lf 6241869901) (lf 6241869901)) (lf 3162371)) (node (node (lf 57727112241161) (lf 7895963155152276619294) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399367) (lf 1071984265468428392) (lf 14027399367) (lf 14027399367)) (node (lf 1876133) (lf 9224443987032766529578) (lf 1876133) (lf 1876133)) (lf 3326247))) (node (node (node (lf 43433863553039) (lf 3441009) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971407) (lf 9150485875051465343020) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 135249326424076) (lf 7583965257) (lf 7583965257)) (lf 201218077605934)) (node (node (lf 14429708439) (lf 7527055287578597376016) (lf 14429708439) (lf 14429708439)) (node (lf 12416639129) (lf 891801246301208588) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 7748371183765775745046) (lf 5973385241) (lf 5973385241)) (lf 136905708339384)) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516157) (lf 1044925284308811812) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 135250937036836) (lf 14832738461) (lf 14832738461)) (lf 3178765)) (node (node (lf 8560118005452542083208) (lf 7600869293167915466782) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 129207314784459) (lf 6124985639985762959368) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500509225) (lf 137452510462026) (lf 66527500509225) (lf 66527500509225)) (lf 3506479))))) (node (node (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 163831125213227) (lf 7600878300367170224158) (lf 163831125213227) (lf 163831125213227)) (node (lf 128657491853515) (lf 8559964864919107715080) (lf 128657491853515) (lf 128657491853515)) (node (lf 136905372803303) (lf 135254024044626) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745239183) (lf 3391859) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651726) (lf 8855419034664868462636) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948559) (lf 81373390077966) (lf 16174948559) (lf 16174948559)) (lf 16175194319)) (node (node (lf 48929945346069) (lf 7896026197850478526480) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416524441) (lf 1107974028415385612) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 9224137731262988501014) (lf 14564384969) (lf 14564384969)) (lf 8389615675)) (node (node (lf 122606218076303) (lf 6862945485923151052828) (lf 122606218076303) (lf 122606218076303)) (node (lf 499761) (lf 909818394999078950) (lf 499761) (lf 499761)) (node (lf 6376087583) (lf 945846089486581796) (lf 6376087583) (lf 6376087583)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3539273) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 7600977379558972555294) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513101) (lf 111059801817096) (lf 15906513101) (lf 15906513101)) (node (lf 9150666052579047833768) (lf 137455463252086) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11879686289) (lf 8043618185729653817398) (lf 11879686289) (lf 11879686289)) (node (lf 14631469267) (lf 129751902421006) (lf 14631469267) (lf 14631469267)) (lf 132507192107217)) (node (node (lf 50031738724379) (lf 8855139800492854706200) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610971) (lf 1071945231530573838) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909840411) (lf 6272631660065350516762) (lf 52232909840411) (lf 52232909840411)) (lf 68727732019261)) (node (node (lf 1315079681447624741) (lf 7896026204447548293148) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14295867593) (lf 13288874054) (lf 14295867593) (lf 14295867593)) (node (lf 1056863) (lf 8781559997477323096102) (lf 1056863) (lf 1056863)) (lf 3473689))) (node (node (node (lf 92919001391241) (lf 3359067) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812884133) (lf 7600842277067709333544) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 8781289767206029213708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722466349) (lf 9076870056433054236754) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 7600761199080276983824) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 88520753422358) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 7748308132271480815636) (lf 47834326425623) (lf 47834326425623)) (lf 68727597867093)) (node (node (lf 33537051025421) (lf 7822194189957278826520) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094009373) (lf 738678859641421846) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 130852219371546) (lf 138003676356763) (lf 138003676356763)) (lf 16846282975)) (node (node (lf 161631833538599) (lf 8043708243428550230044) (lf 161631833538599) (lf 161631833538599)) (node (lf 127007486189767) (lf 1126008769299300422) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 891806192492920874) (lf 1712289) (lf 1712289)) (lf 3522847))) (node (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049810447) (lf 8043591158634331406380) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781587041621250719886) (lf 747674511742386188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 139104127590573)) (node (node (lf 47832447000599) (lf 6641602564839673528336) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655849) (lf 1071945231127920648) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 127553281785876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1117028512710705334)) (node (node (lf 8117414157133615939724) (lf 6198817663272125448220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309039) (lf 891801247240732698) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 7748380198661611896868) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 101716168335525) (lf 7527046288075924013086) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143177) (lf 1126029660020228204) (lf 15638143177) (lf 15638143177)) (node (lf 16577847527) (lf 129755660517446) (lf 16577847527) (lf 16577847527)) (lf 3162411)))) (node (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 7379535385880762466334) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551710733) (lf 9076491713382424199176) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 15570206824) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719377) (lf 7600878309163263246382) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 7748308128972945932302) (lf 14027432081) (lf 14027432081)) (lf 16040943791)) (node (node (lf 84628054252200188107194376) (lf 7600977371862391160848) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 725164211931660302) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 127553416003606) (lf 16711885013) (lf 16711885013)) (lf 16980599003)) (node (node (lf 1318945) (lf 6862963500321660567580) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 91270270582822) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070935) (lf 8781415882289246978086) (lf 14967070935) (lf 14967070935)) (lf 3457297))) (node (node (node (lf 40133852209157) (lf 3293515) (lf 40133852209157) (lf 40133852209157)) (node (lf 90673421238059478307602444) (lf 8043708244528061857822) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906480269) (lf 130851011411976) (lf 15906480269) (lf 15906480269)) (node (lf 15906726091) (lf 9224317903835385970762) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907429036952849055752) (lf 5829855753602429288464) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16174686353) (lf 9150548930943806783542) (lf 16174686353) (lf 16174686353)) (node (lf 12544200349672429731860) (lf 137448483930126) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1085497268139327664)) (node (node (lf 1270064576834273307) (lf 6862900447727854010392) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1126004373065261210) (lf 725162013311025172) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626072629275) (lf 8707601877799440515098) (lf 67626072629275) (lf 67626072629275)) (lf 114852675792889672121417788)) (node (node (lf 99517413531813) (lf 7600896313666168111132) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358554317000) (lf 14094180434) (lf 125358554317000) (lf 125358554317000)) (node (lf 1056857) (lf 1107976775718043686) (lf 1056857) (lf 1056857)) (lf 3277083))) (node (node (node (lf 900812294652559497) (lf 3375457) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8707709976289488486564) (lf 8043618178033072422952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858300559) (lf 7748299120674179547148) (lf 114912858300559) (lf 114912858300559)) (lf 1639378441399271468)) (node (node (lf 10182981059645284720644) (lf 6420178585559972954128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65425170161687) (lf 137449759055994) (lf 65425170161687) (lf 65425170161687)) (node (lf 103367511432038939215151174) (lf 7453223277486374420500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023543)) (node (node (lf 85837127663781805736280076) (lf 7600869289869380583448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 909815645481811990) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 7748524308352129875994) (lf 138003407790235) (lf 138003407790235)) (lf 16577716415)) (node (node (lf 15503581351) (lf 9150566931048665137180) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575865450695) (lf 111061479882826) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925351) (lf 8781596028473365381162) (lf 1925351) (lf 1925351)) (lf 3309861))) (node (node (node (lf 112160656195725) (lf 3211631) (lf 112160656195725) (lf 112160656195725)) (node (lf 97318524510375) (lf 7379535393577343860780) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 108861046964236) (lf 1712209) (lf 1712209)) (lf 8855504637150434525356)) (node (node (lf 1252047979033067543) (lf 7600833256674315042832) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825639449) (lf 725160913262510092) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 135249863294996) (lf 1777753) (lf 1777753)) (lf 66528440393785)) (node (node (lf 34636696870935) (lf 6715326497336932417564) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325087) (lf 945844442769276954) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 108862657576996) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 128104984289445) (lf 6715398556030482104350) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 137452242026566) (lf 16577781927) (lf 16577781927)) (lf 3326251)))) (node (node (node (node (lf 1630345) (lf 3211591) (lf 1630345) (lf 1630345)) (node (lf 128654538801323) (lf 7896044219945569435678) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027432139) (lf 6272640657369000624136) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803273) (lf 15838642284) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837191354318991) (lf 3506553) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288670225) (lf 7600977388355065577518) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 93468018163726) (lf 1728595) (lf 1728595)) (lf 8855513644349823500462)) (node (node (lf 6789122479188201341064) (lf 9298086833846011674640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67623924883483) (lf 9529729038) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711884953) (lf 137449020801046) (lf 16711884953) (lf 16711884953)) (lf 16846119099)) (node (node (lf 270353) (lf 9297933718055750565916) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 891806195512819754) (lf 1564833) (lf 1564833)) (node (lf 14967038159) (lf 127554489745446) (lf 14967038159) (lf 14967038159)) (lf 3277077))) (node (node (node (lf 40134926082057) (lf 3539277) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 8043735266125826129950) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523139599) (lf 8560199052099731406856) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 1107996566927343690) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316510998665) (lf 7600743184681767469072) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 8043735281518988918842) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804051) (lf 8560235084195285319694) (lf 14832804051) (lf 14832804051)) (lf 1007735)) (node (node (lf 119857371906203) (lf 8043492068447412797464) (lf 119857371906203) (lf 119857371906203)) (node (lf 1548349) (lf 747686058761961492) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 7748398207562563272730) (lf 138003542139091) (lf 138003542139091)) (lf 139105000063196)) (node (node (lf 1026919682631073957) (lf 8855274910680699322396) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15302557900) (lf 1319028) (lf 15302557900) (lf 15302557900)) (node (lf 1827033) (lf 115460130095146) (lf 1827033) (lf 1827033)) (lf 3473693))) (node (node (node (lf 42333143965709) (lf 3490145) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488437388) (lf 7600842279266732589100) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405532717255) (lf 7748308127873434304524) (lf 131405532717255) (lf 131405532717255)) (lf 139104127639725)) (node (node (lf 98966516727957) (lf 7526983229984559317008) (lf 98966516727957) (lf 98966516727957)) (node (lf 135802505322663) (lf 666607520298729480) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 91269397528596) (lf 135804250415315) (lf 135804250415315)) (lf 16712130775)) (node (node (lf 103914386186381) (lf 7896026202248525037592) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 1062938032812687382) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 945840591928442906) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056893)) (node (node (lf 31338833174565) (lf 6862945487022662680606) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101460473106039095304) (lf 115459526393938) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15638241445) (lf 1044928579823796266) (lf 15638241445) (lf 15638241445)) (lf 3227943))) (node (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (node (lf 105015105904807) (lf 7896107278036934131756) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465169) (lf 129751768203276) (lf 5436465169) (lf 5436465169)) (lf 1957999)) (node (node (lf 118208171548823) (lf 9150359758868735950864) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639513) (lf 747686058225090572) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 9076743921558627172372) (lf 5973401625) (lf 5973401625)) (lf 113643749955257345633878072)) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819226783) (lf 1125988427864424474) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 129753378816036) (lf 16980353237) (lf 16980353237)) (lf 3211529)) (node (node (lf 6789194545579406164104) (lf 8043564129339985739806) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181425459003467) (lf 7748272096877392019464) (lf 181425459003467) (lf 181425459003467)) (node (lf 66528037642313) (lf 130855440597066) (lf 66528037642313) (lf 66528037642313)) (lf 3522861)))) (node (node (node (node (lf 1368215) (lf 3408201) (lf 1368215) (lf 1368215)) (node (lf 33538124898341) (lf 9297996769550045495326) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906480331) (lf 7748398197666958622728) (lf 15906480331) (lf 15906480331)) (node (lf 9150666052579048063176) (lf 135255903092846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175854089) (lf 3391869) (lf 26939175854089) (lf 26939175854089)) (node (lf 11879702697) (lf 9298086850338686091310) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 108861181181966) (lf 120410953392339) (lf 120410953392339)) (lf 111225898279995991998988336)) (node (node (lf 7969822190145161560200) (lf 6862891440528599253016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138001394393259) (lf 909815644944941070) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978075) (lf 8707809041183276679190) (lf 67626206978075) (lf 67626206978075)) (lf 68727732084845)) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 1071950180607967274) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 135251071254566) (lf 14966972575) (lf 14966972575)) (lf 3326231))) (node (node (node (lf 11342585993) (lf 3424597) (lf 11342585993) (lf 11342585993)) (node (lf 97318390243469) (lf 9298140884738121613342) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534031) (lf 9076743914961557405704) (lf 52232104534031) (lf 52232104534031)) (node (lf 9224444023324234301610) (lf 9076843034835289964626) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252850312) (lf 6420169578360718196752) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103366442524820) (lf 9298140900131284402234) (lf 103366442524820) (lf 103366442524820)) (node (lf 14832803989) (lf 1071934784425279502) (lf 14832803989) (lf 14832803989)) (lf 8389599349)) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 909815645347594260) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 111061009776666) (lf 122610245066955) (lf 122610245066955)) (lf 139104060407996)) (node (node (lf 1368103) (lf 7600959364060951412764) (lf 1368103) (lf 1368103)) (node (lf 179225630408775) (lf 945864784204152902) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 11409457194) (lf 1810641) (lf 1810641)) (lf 3408159))) (node (node (node (lf 9887652997286160605188) (lf 3211625) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34637770743847) (lf 7527082324569524437036) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491847) (lf 8707556834106585333772) (lf 131406606491847) (lf 131406606491847)) (lf 139104396091597)) (node (node (lf 954862087519273109) (lf 6715371526736136437776) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1107989974287310998) (lf 10805641224) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976631447) (lf 9224137730163476873236) (lf 122609976631447) (lf 122609976631447)) (lf 16577781975)) (node (node (lf 121508719730837) (lf 7896125281440327368728) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091037) (lf 1125988427595989014) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 1071941381495046170) (lf 8389369947) (lf 8389369947)) (lf 3195139)) (node (node (lf 57727112224777) (lf 8043537107742221467678) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270279) (lf 1126027460996972648) (lf 14564270279) (lf 14564270279)) (node (lf 16040927463) (lf 1107978974741299242) (lf 16040927463) (lf 16040927463)) (lf 3424553))) (node (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 7600977387255553949740) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 137448349712396) (lf 5436416017) (lf 5436416017)) (lf 16175194347)) (node (node (lf 963870386419859607) (lf 7600842263873569800208) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622839) (lf 909815644810723340) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 8707601875600417259542) (lf 8120901705) (lf 8120901705)) (lf 136905708208312)) (node (node (lf 87421577519247) (lf 8855148809891132719132) (lf 87421577519247) (lf 87421577519247)) (node (lf 516153) (lf 1107975679092113444) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 137449960325156) (lf 16980353181) (lf 16980353181)) (lf 3244301)) (node (node (lf 8560118009301034123400) (lf 7896017198347805163550) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 129207314800843) (lf 81372987424776) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098120) (lf 127557442535506) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3359031))))) (node (node (node (node (node (lf 2483101701) (lf 3408193) (lf 2483101701) (lf 2483101701)) (node (lf 163831125229611) (lf 7896026205547059920926) (lf 163831125229611) (lf 163831125229611)) (node (lf 128657491869899) (lf 84671522357256) (lf 128657491869899) (lf 128657491869899)) (node (lf 132506789404873) (lf 137453047332946) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892722831) (lf 3473779) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959783715618958) (lf 9150666019036560490540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 7748299121773691174926) (lf 14027448465) (lf 14027448465)) (lf 16175194287)) (node (node (lf 84626873552489231146975240) (lf 8043618164838932889616) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711622825) (lf 1125988426924900364) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 108861718052886) (lf 16711885015) (lf 16711885015)) (lf 68727731871803)) (node (node (lf 8191210140627843104918) (lf 7379454319987958022172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 1044926383820439590) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 9076743930354720194596) (lf 6376054863) (lf 6376054863)) (lf 3375377))) (node (node (node (lf 13745036271621) (lf 3162443) (lf 13745036271621) (lf 13745036271621)) (node (lf 59927477723173) (lf 7896125284738862252062) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432077) (lf 115457848393736) (lf 14027432077) (lf 14027432077)) (node (lf 9150666052578913616040) (lf 8781713137456840015942) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16174686381) (lf 7896107283534492270646) (lf 16174686381) (lf 16174686381)) (node (lf 14631485651) (lf 130851414065166) (lf 14631485651) (lf 14631485651)) (lf 1085498367919587504)) (node (node (lf 50031738740763) (lf 6198817661073102192664) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001260044443) (lf 88520216444942) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626341195803) (lf 90170288537626) (lf 67626341195803) (lf 67626341195803)) (lf 68727329366077)) (node (node (lf 1315075283132653572) (lf 8043600157037493141532) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 15369609417) (lf 13556596769) (lf 15369609417) (lf 15369609417)) (node (lf 761945) (lf 8707809049979369701414) (lf 761945) (lf 761945)) (lf 3490073))) (node (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 7822230227550390878248) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 5682263784414951669772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792233005) (lf 1108013059601760360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190542357) (lf 7895909104260166680592) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 91270270689318) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 675621315750838292) (lf 65426781003799) (lf 65426781003799)) (lf 68727597867061)) (node (node (lf 51129237069837) (lf 7600842268271616311320) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107757) (lf 747686058896179222) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 10335715354) (lf 138003407855819) (lf 138003407855819)) (lf 16846282943)) (node (node (lf 100617059377319) (lf 8043735265026314502172) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893181639) (lf 945866983227408458) (lf 13893181639) (lf 13893181639)) (node (lf 999920078052524192) (lf 8707773023381373927466) (lf 999920078052524192) (lf 999920078052524192)) (lf 3178789))) (node (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637770711055) (lf 8855247897879028072492) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 9076545758776975998988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104127393965)) (node (node (lf 47832447049751) (lf 6715389541134645952528) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 88519813791752) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 129752305074196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2039929)) (node (node (lf 8117414157133615890572) (lf 6346391615862070296604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309023) (lf 891797397272313882) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 93469494558756) (lf 6241755165) (lf 6241755165)) (lf 3326211)) (node (node (lf 128104447402149) (lf 7600833264370896437278) (lf 128104447402149) (lf 128104447402149)) (node (lf 14564270217) (lf 135250735710324) (lf 14564270217) (lf 14564270217)) (node (lf 16040911047) (lf 130855172161606) (lf 16040911047) (lf 16040911047)) (lf 3195179)))) (node (node (node (node (lf 1171593) (lf 3522881) (lf 1171593) (lf 1171593)) (node (lf 129205167055019) (lf 7527109338470707314718) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249052440094493458444) (lf 90169080578056) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789388489) (lf 135255500439656) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 3424633) (lf 11745353871) (lf 11745353871)) (node (lf 7583703087) (lf 8043618181331607306286) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 84671925010446) (lf 16174948553) (lf 16174948553)) (lf 16040911055)) (node (node (lf 84122774184073) (lf 7896125277042280857616) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624059232283) (lf 738678859104550926) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 130851950936086) (lf 14564368537) (lf 14564368537)) (lf 139105067163867)) (node (node (lf 270367) (lf 7379472334386467536924) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 1125991177113255974) (lf 1564861) (lf 1564861)) (node (lf 14967070927) (lf 108862791794726) (lf 14967070927) (lf 14967070927)) (lf 3490065))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 8855364983772758523934) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 9127755784) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726059) (lf 8707908148962381332554) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 6346364587667236257808) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 8043681238323460374586) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230484) (lf 891790799330131982) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 974965)) (node (node (lf 1270064576834289691) (lf 7379409281792660979736) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9224227824150619963546) (lf 725164212334313492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104575551798932480008470554) (lf 8781388854094412939290) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 114852675792886373586534460)) (node (node (lf 125905692598437) (lf 7822257242551085383708) (lf 125905692598437) (lf 125905692598437)) (node (lf 14228750536) (lf 15570575464) (lf 14228750536) (lf 14228750536)) (node (lf 1056849) (lf 1125991174495961126) (lf 1056849) (lf 1056849)) (lf 3375389))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 8855337967672552390696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 666609718449569804) (lf 131405666967751) (lf 131405666967751)) (lf 132507057873101)) (node (node (lf 10182981059645553156100) (lf 6715326490739862650896) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65424633159703) (lf 725156514947497992) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 8781388850795878055956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66528440148023)) (node (node (lf 85837127663781805736230924) (lf 7896017195049270280216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 945844442500841494) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 8560235090792355086362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 137455464071358)) (node (node (lf 1035927981531660455) (lf 9298140883638609985564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1646665) (lf 1107996569813041226) (lf 1646665) (lf 1646665)) (node (lf 15705358564) (lf 945849388021465130) (lf 15705358564) (lf 15705358564)) (lf 3326245))) (node (node (node (lf 112161729937549) (lf 3244399) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318524510351) (lf 8043618180232095678508) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465229) (lf 111060070252556) (lf 5436465229) (lf 5436465229)) (lf 9298240007368015970476)) (node (node (lf 1252047979033116695) (lf 7895981161854204739600) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8120639541) (lf 666609719321985036) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 137448886583316) (lf 5973401685) (lf 5973401685)) (lf 66528440295481)) (node (node (lf 52228882915351) (lf 6862900449926877265948) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564859) (lf 1071945232335880218) (lf 1564859) (lf 1564859)) (node (lf 16980353243) (lf 111061680865316) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 101716168319113) (lf 6862972508620426952734) (lf 101716168319113) (lf 101716168319113)) (node (lf 50033081294923) (lf 9076428662987640897544) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 115462277578826) (lf 15503777959) (lf 15503777959)) (lf 3391789)))) (node (node (node (node (lf 1237135) (lf 3227975) (lf 1237135) (lf 1237135)) (node (lf 128655344107691) (lf 8043618172535514284062) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306155323595) (lf 91268592222216) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 135255768875116) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 7583703081) (lf 7822347324439237607470) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 7748398200965493506062) (lf 50033618231379) (lf 50033618231379)) (lf 1974385)) (node (node (lf 7969714099905612644488) (lf 5829873772398985314328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11585104751533025091626) (lf 10805690382) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9150562459341049888920) (lf 8560199059796312801302) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 138004481663163)) (node (node (lf 1319071) (lf 6715398554930970476572) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 909820594022334506) (lf 1548473) (lf 1548473)) (node (lf 1827031) (lf 129753513033766) (lf 1827031) (lf 1827031)) (lf 3211543))) (node (node (node (lf 9740205152083120300036) (lf 3359055) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130303739125925) (lf 8043744273325080887326) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232104534087) (lf 8560235080896750436360) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846250187) (lf 1126010965705261130) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697043081) (lf 7895891089861657165840) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973625493) (lf 8043744288718243676218) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 8707809036785230168078) (lf 121510330785941) (lf 121510330785941)) (lf 974931)) (node (node (lf 981886983952629915) (lf 6641584554839210524696) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124085) (lf 765700457271476244) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 8707628899397204787226) (lf 121510733439131) (lf 121510733439131)) (lf 139105000063164)) (node (node (lf 125355869667493) (lf 9150422815860589019164) (lf 125355869667493) (lf 125355869667493)) (node (lf 1630279) (lf 16510099574) (lf 1630279) (lf 1630279)) (node (lf 1827025) (lf 127554758180906) (lf 1827025) (lf 1827025)) (lf 3490077))) (node (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 6715425585324827770924) (lf 1433647) (lf 1433647)) (node (lf 131406606491851) (lf 8707538819708075819020) (lf 131406606491851) (lf 131406606491851)) (lf 130307900154029)) (node (node (lf 116558702772373) (lf 7600770206279531741200) (lf 116558702772373) (lf 116558702772373)) (node (lf 135801968320663) (lf 738678858701897736) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 93468420816916) (lf 135804250415303) (lf 135804250415303)) (lf 16712130743)) (node (node (lf 121506572230797) (lf 9150404799263056248856) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 1071945232067444758) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 9076743924857162055706) (lf 1810525) (lf 1810525)) (lf 1056889)) (node (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 1108000967859552338) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941733) (lf 9224434979833511772202) (lf 1941733) (lf 1941733)) (lf 3260711))) (node (node (node (lf 25840603766799) (lf 3375473) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 8043681230626878980140) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 130851279847436) (lf 5436448841) (lf 5436448841)) (lf 62129856700463)) (node (node (lf 14429659287) (lf 6715398548333900709904) (lf 14429659287) (lf 14429659287)) (node (lf 12416639157) (lf 765700456734605324) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 8707556839604143472662) (lf 5973385289) (lf 5973385289)) (lf 136905775456473)) (node (node (lf 86441664369572614550798358) (lf 7822131141761518780444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564847) (lf 747687708901818404) (lf 1564847) (lf 1564847)) (node (lf 14832803997) (lf 130852890460196) (lf 14832803997) (lf 14832803997)) (lf 3293449)) (node (node (lf 8560118009301034123428) (lf 6715425577628246376478) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 181425459019851) (lf 8781289765007005958152) (lf 181425459019851) (lf 181425459019851)) (node (lf 66528037642281) (lf 13556940874) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)))) (node (node (node (node (lf 1630359) (lf 3424585) (lf 1630359) (lf 1630359)) (node (lf 24741897609229) (lf 7600959365160463040542) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 8560054936911655288840) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052579048063144) (lf 137454926381166) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175837705) (lf 3416479) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702673) (lf 7896026217641687826484) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 111060204470286) (lf 119861130461395) (lf 119861130461395)) (lf 111225898279995991730552880)) (node (node (lf 1269787) (lf 7526974227183351070744) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 945844441963970574) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195859) (lf 9076743922658138800150) (lf 67626341195859) (lf 67626341195859)) (lf 68727732084829)) (node (node (lf 1351717) (lf 8043564128240474112028) (lf 1351717) (lf 1351717)) (node (lf 1515681) (lf 93469293838378) (lf 1515681) (lf 1515681)) (node (lf 1826975) (lf 137450094542886) (lf 1826975) (lf 1826975)) (lf 3375385))) (node (node (node (lf 13490069641) (lf 3359063) (lf 13490069641) (lf 13490069641)) (node (lf 130304007577765) (lf 6641602578033813061672) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197556239) (lf 1044909888126124040) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1062964968565866578) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 6715317483540607893520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101167217803412) (lf 8855365006862502707272) (lf 101167217803412) (lf 101167217803412)) (node (lf 990910679573217428) (lf 9076870019049658892302) (lf 990910679573217428) (lf 990910679573217428)) (lf 8121131061)) (node (node (lf 15944730714125) (lf 8855193843688383250456) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 1071945231933227028) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 115459056353306) (lf 138003676356819) (lf 138003676356819)) (lf 16846348527)) (node (node (lf 1324087980348211239) (lf 8043681221830785957916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179226167279687) (lf 1071965573770756166) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 135251339690026) (lf 1810593) (lf 1810593)) (lf 3440927))) (node (node (node (lf 9887797112474236461060) (lf 3228009) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 25841409253391) (lf 7600869300864496861228) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439662223) (lf 90169349013516) (lf 122609439662223) (lf 122609439662223)) (lf 139104396091565)) (node (node (lf 1237015) (lf 7379454313390888255504) (lf 1237015) (lf 1237015)) (node (lf 1107986675685179542) (lf 909815644542287880) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 108861583835156) (lf 135804116164807) (lf 135804116164807)) (lf 16577781943)) (node (node (lf 6936696433977169445004) (lf 7896134288639582126104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341815) (lf 738678859909857306) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 1107970178648277018) (lf 6241869853) (lf 6241869853)) (lf 3227907)) (node (node (lf 89464347826477860678582280) (lf 6420241643651337650206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15638012103) (lf 1071986464491683948) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 111063962566726) (lf 16577798375) (lf 16577798375)) (lf 3457321))) (node (node (node (lf 1216014783430656015) (lf 3482023) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7010555477762724118670) (lf 8043708252224643252268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 945832895347048460) (lf 7583965201) (lf 7583965201)) (lf 132507192090799)) (node (node (lf 1253401) (lf 9297969740255699828752) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 945844441829752844) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 8781388851895389683734) (lf 5973286937) (lf 5973286937)) (lf 1121531562716496056)) (node (node (lf 105014032031895) (lf 9150296715071022415900) (lf 105014032031895) (lf 105014032031895)) (node (lf 516145) (lf 765703206922960934) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 8560199067492894195748) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 8560118009301034107016) (lf 8043591150937750011934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1053962173398221003) (lf 7748299118475156291592) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1621361844068098088) (lf 129756465823826) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p31245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fde45487f69f6b394c3e44fb38c5e08ec10b47618ec200020d2c1d903493ec619382188f0b212c3c24faf89960f02518c01503f9281e50380791209244e518807712253eb607d813a9f57076c0e14fa98a92101a7d3c54706593e9672987e69f470f0433c8fa190de205a7cdcf9b102d21be444886e9f3f14b41fb405d827e01723b1c0010ec61f627cec00b034d1fb609f87ec9f372224437867a9f3313147c84a938bee17e45494f97820224ea7cac549094d3e4e2658f9187822056000881511361d72436c89b10d93e3e74481c49f1b17241d84ea19d42081247dc8fb121a01f446a4f8b80f201ec4fa4f8993e2242a737c16b0f0702040008e6f0f053d5e0c880c705e204323d4c10d07ae3d5c3d44f8780620a440298f3c9f0b0a9405d4f838cf20fcc7c0c82d10e53dfe24982ad01793c2e2408f0a9efb12242b685c68d3f1d6434f4f7b833603d40c54f79892202ea7bbc28f0d393dd62ba873882cf06640b34f7386921cb243ec5d310f93dc62eb83b09edf16cc2db84309edb14142ca8f6b8906171a79ac5b11e6a05ea7b4c191067604940a54f6789ea038c0844f65832a01542b3814e9ec706441a28053029d3d8615a8cde8fdb00043f681288f1b0bd428085b10f1a04227afc50902311f6e3ed81c28087010c1f54f5d875e0ecc2eb84309e7f0f7c79f4f5b85e607827acc41f00d93d5e40888248f1f215c3c74f55853211fc054440f8ab6103a3dbc8570f6d1f1631d85ce8ee31dc43e24eab9d561a827a9c31504093d3e0c88f4e9ea313e40c882f5018e3d3e086867302953c9e1a485690e563c9c3784f4d893a12fa7a5c5d51e93177c2e74f478bb60ed27a2c5db07653d0e0c98569018a3cda3efc87f0fbd3a9e0c98ea690130e3408588090f4722443d14f4190120e3279fc5d30c393cf60c9810d015a3cee3d188910f151ff645487fc9dff064409185851dfe05323d3c8570f4d3ce600c82809e6f0d240a74f2b8d8e3caa79ac7bb10993cce2d8878d8f462244428476d8eda1e323ddc8a90f75010602080f11d953a3674683f29e63175c1da4ea7821a19cc0a7487d87d20ec23c8c7710f211fbe0ff801303ed1ec61498643068e08b43508ea70fdd19ce3d8889f0f4119be3b6887c8c4f19cc2e5866e8c4b189c2e48624904321fc41047e38ee21f8a797c5d303e606da796c29908fe1a82795c3430e5d3ca61a485690dea1cbc793c88d113b227c44e4f259d2a070a743c7710f5120e6000883910e21d823b9c8990ee51f6e3ed8e87077d395615a8e549e47166c2e34f218c2e1c0278fc55f0b023c724cacf1f067a0ce44ca4f1f931a0d1c4dc436589e61d5c17483650d9e0e34379876b10113c7677f814e9e37198c2e7488f8ba60ed21b8c371111d3c6625185509e2f176c0dc4f158baa06e2789c07b00f224a2788c29b04a1287e241858f1e1a287c2e383f91e1f142c1da46138b720e8a305c60b0c26173a786c56b0ada0ed2785c3f908c53c264988077128d201e403838c9e0f1a6433c4a91848606ea50fc4831e0e171a4f8ca1f00f601e44f84a1f943e01dc5484f0787ba118a782c62f08613c0e2798efe9e031dc442c488f838e0b623b5c76b111d3bfe2d887b1113e213a77ecedd02913bee44f87ee90ab18cc2e7476f8ede21542d84647868e1594323822d08261fcc419c85710651e5e44d87969df300841f547ab91121eaa77bc5d307653bd631c83230431186e30d87009de718ac3364ef18bb606ea777caf307453bb6216824c9dd718e42e74ee9835a3b8a773c5e30b9d3b962e885ce9dc70d4c15d411583360452770c62b0b9d3b7e21d83bc9dbb1edc1c6876f10193b6e59a83a29db3065c0cd89269daf2dfc1d14ed5856e07940dc4ecf81aa3b3c06d4ec38c623b0a769c5790e793b461d385ce9d9f143c7654e6987e639a41024ecd8c6217a42e7411b8336144c08d4ecb8336046a3c0c781113620a2764cebb102d3b1e3188ebe9d8b1f4c4144ec38bce173a758c3491d613b0631a8ebf8bca173a75ec0810faa3aee44487829d73176c2e74eb78c76101a75ac4b909451ffe45487fe9d6718c42e7440f87de103a758c7550ad20e340a788071d5f227c3d84ead8eb21a7c755c38d10fa21fc4054ea989721292753c89f10f13a9611a806a907f22a441f4837915220da751c7e510cb22644324ea19cd20fd274fc25f1cda1f9c1014e9d8bd61b923ebc7d70f3321c43cc4e839d060ef240cc84b10313a6e73883f68ebf1d7c0004e9984be081a74bc1c103523a563e387d09d27002409680010fdb39bc3d547698ed21fb2748c7eb0ecb00043b1c7650ec53a3e73482069d1b39841de4e8b8ed21f6a744c7db07823a1e3b4881a9d0b226c3c04e839032212c3ec482b911220aa3e7c7690f9d3a0620f83b49cff08840d58e7d8f8e1f9273dc13f0012018a72cc0011cb206aa3c9c8990f2504b609f812c9cf309841014e7784d20712067c13f0012033a3e3c8990f8d1dee44c877a9ceb12e406d4e7387ea39c6000882b1cdf22243af4e6d8fa60702735c82d07ed39a63f5882d909620b2733c4391ccb0fdc731c3c11cc3394c4144e5f859e070a72ec1a91cb7000472cc7c711321d6a72bc13f00c5395600681aa9ca7226c40a47e991121fa2728c1c51c9f1f9c3e9c89b0fa5393621c83c0852f11ec14b85f90d3d) (ReplayFast.packedGroup 6 0x42de21683b0a16b08541b58216a16717743518694a16316f42dd85b30032008427390af215a15c42bb84a4a15f15b42b984a4a15b01c403682a50179056e2dd815b096f12dc772c0db01ae0c0476543338d4619b2198c62b1dc90b06198838f06650afe1608397057d3e967d283bca15741fc51e50a9824626e2853c7c7034d42963008fc30c95428e20f887c81d31e6407450a18e2e04ca84fc97901c2248248dc96d01c6246a84ec9c314520484558509b8a9604d24f1c96713d604944f15099893a154284bc07900ee3f6a84ac639064e085a849c569029d42460a6908f9eaa1db43da508d85ea1404379869f0cde224a845c4cb059e1f6a844c9d31496038c49c5087879e0ef2842cf512107001c72d50818c723ec283fcabd0242273a83ec4bf075d21964328826a0f7088c7ed505f801a417a83cc76b109941de0a88070a0eb054406d50738f0a0202838c549080941be1038fdf010141b650a8a0101ca24b2835c41f08051c9e393880ea0d310ec7464abf8d3210e455f5067846a06da832c1ad04993a3e74783f2a0c707640e0506180063a4282fc2b5035141767458862a0b70c9c7d950598c52173a7edcfdb07e5415e0b58080a0ab07640e1505384d20702828c62f0bae173a827c62f04760852735ce6b0fd541363b181c2a09710e474647798ef2206a824c0030ec9411e3168423080541162ec85cea08718b420150418d261d4a81fc195109e21343b687a301560e1c086503d82c205941aa80d8a07715ac2aa503980420a0a81bc04b060a047281ac50b0a060f32819c54b094940c640a83bca05f0f3c310502d88720fca815c59b08c12d4e5a983a2a0532274403502790de20ac3f4843f04ca402c1014823827e018c400c77d0ebd0c6618c853110462002812c5dd0b9d408e2a584a69f87086c7e150218ec21eb4095501f86a60a6c1d1501d95fe0e8a80dc6e90c0540667488202a02f122c35650158a1e0462809c2a70d514046393855d101d403e26183be9eff12347bf500d844601827edcfdb105d402e1f986450cf140263b48874a00f0fa477b50058a32129a801c4a90949400612b82069fff129425184d31fd53ff672d81a69ff70bf437e4fed9ff601b2793c4a509460ebc29f8fec85c710ec79342df85c60e4416f4f279e4e0ef27fdc35904993fe609380809fef174c1ef83b09feb12dc2524ff38972128c25283af09a60f6c7f54ff18a3213042534fef860e1bf27f6c50509d53fae29a853f0b8d3fa638c873d071e1d4a7f3c7c71ea13f9600287609fc71a643004fe1826a06640ab85c69fbf1e143f54fdd859e07127edc76904053f6617a880e9ea3075c7a84fd784ca080a7eac48107613f4e00387648f871f0c1c64fd184be0712728ce5104053f3e2e98ef70762140c2b985c69f9b141c37e4fcb8ba6173a7e4c0090ec93f1e12f82029da70d5c7694fc587a60efa7e0c5db04363f047e1c1d1036d3f06204864507620f3c3004e638876398c1f94fbf8202001407687990ec13eee0028766863f0c7c7dd4fbd891a02f27ddc32507453ee615c81ba9f6f0c341024f87911a22743954f8588560ed27bbc0050ec93dce04c80609ecf08847abc1dd1ea3001c0d34f3786b61cf2795c09900061d7c3be80608ff309ac3fc875a9e53088c206864c9e4f0fcc78fc3cf08120ec278ec75d1ca60efa789c15102713c2620683f29dff10ec1e04efd8d3a3ac6337884e8f5313fc3d448a983223c7244fc1911df9226e0c88f1e913311f47c348918eaa3c9a3c6c1930f1922263aa8f28910f157c77f437185f20dc2442c5631ea11ec63aa87b090ff3c4c784487183223ac2433c4fb1ead21763ac8f7690af064c7b3484b8eaa3dca423c7571e5520460c88f368deb1d5c37a46f38eae1bca0a6c1910299052e0c8814a829306440a4414f8322053a052c1950149029e0ca80a68de31d5c37847298eaa1ca2056c195015902a60ca80a88d371d6434d46a18eb21a82086c193021904260c98108820f064c083410b8326042a395c7550e551cbe3aa872e8e5b1d54396469d8eb21a723fac8110fe91ee640887b89047215c423480390ae208a3e1c8570f851d9e40187668f3b200c3ce477f90061dfa3bcc8030ef11e6e425879a8eef212c3bb483190fe20c23fcc87f0ff11fc643f87f090832244420483d912220f240fc891103d214644f8850908b22a442247ad90e21eb23cac8710f29216e44488668efb22243be4859913621723bac89b0ee9214e44c885a8d77221c35d4851910a1aea2d8c8590b61213e42985b0909b21442d8480d909e16c2405c84d0b610e36406838c8eb7202c1c640018eb600023b3c76700011d763ae800082ef063c0bb4179831e05e2055c195015505ee0c7817a9ef716647bd4f0b8b1e3c2a7bfc19d1f093de60ce8f789ebf066c7af4f55832a3d527b4c55f1ed13cb63ac8f2c9dd30bfc77440bf833a02fa05cc19d017102f60ce80bc82c706640b140bb833a02ea0b0c19902c1057e0cc815e82cb06640b2418b832e062a0c3c197030d0a5e3ac8296823b066c08e41178336045a08cc19b023106260cb81889e0306747bf47dd91221f72407c38d0b623c044074805900a0e32235c38d1022203a057c0af00dd11962328e250d723812232c6b70d6a381a144c46b0b6e1192141c28307260a22324c21b0c91)) (q (ReplayFast.packedGroup 6 0x11fc23a8a190d0a284238fc1970332066c48e812312590e061bf837d0702149c28e8197031a06642e283a10a0241e43b785f3112a220435686f10e3a1a7450c812313690c3e38185b9072a1d4433a874f0d9a16fc1cd873b033a065c0c685c50742066c38f86ad17c20c3c50b8907157a256455d8ab90eaa0d2417a8501053211fc39187911d0e11ac0b8816d132f3d5409f8108861f06740cb818d061e0c4c8d38121147628f446d899714712f860ce818d0332066c4d989cf139a232449189cb061e0c4c4cbc75505ea140414c847f08d61c8e44b88830de21c7434e471f8e0616e41ca874f0d9a1d442df839b0e76065c0cc85f3234a0c3c189871f0e46222e4e6812114751c8e8d386cd033a06340cc875705ea1404379888b1126225c3fe866f08d61c8c83c8be10242162c2c4816f119227144e482d1051a1a4c370899697c319d40ce819711b644e41468a390d0e27d2391c675033a065c391812111b644e423a8a390d0a28b2391c675033a0664464913908ea272c34289c48e3f16fc1cd87030e76065c0cc91a9139e1c7c3918be0a35304842b48a3ca34f065c0cc819b126a048449150798eae0bd428090790de5469633a819d032e06340cc819b142e241c55e89b312b22aec3aa856905ea14043798893112a19bc89c8ab90d0a2acc2c584750edd468e2e283a12343185c356519f81561f0e3b6875a82f7038417387c302f542a68548a1ca33b0ddc34882870bda1d4a8cdc29b04a946662b8816286b315c41ac5197843e069a8cac30101a6143c08e519384ca19e28c8c57102c9463e27885870b61463631d8402a3170c0c3805189854a02fa8c3c41d0809461631a827b04311e0621f82690f01460e2028481080d46067bd850901ea0e4408c517f8ada10c28bec8590f91434612385d9227a10b433690d10ce145ee2ed84b9076945e621f8e9aa2ef167c3a751758ada3d142449114a2e709e413783a2a2e3107c200516f84360c3410b516d8c5e1764885516b87ba0eca863c481215e129c86384a4a2d312c477b51678c66101a8b2c98f0b1e10128b1c5df1f9545862f083df0ba618828afc1e70c413e761148f9ca2bb1acc581515b8d662c9a583c6b9160d3ce60ce819707420e5479c8094a2b3065c0cd893101ca28aa8abc4c3098a2d6a8aac6b31769454e40c83bca2a320648434b758fde01325b8cb750d622dc28a7c6b115cd3a5674a81a6a29b06740cc806aa297426c8694bd989be128a5e8cbd10d622f325eacbd90d622f528a4c14b02ee1eec3d747ef873e0e843f751478f463d02339c37b06fa19cc0a7514586921caa8a1c773000145061b0838ca27f06740cd81d1005e01345674a49832e066c4eb80e1127524060ce819b149225440178900853f121c14f513d848e06ea84cc56b0b1a42620b3c1330ae2059a129c8d901c222da127c24f0732094a812c5d1204944ee21d8f90a2730a6423f869e9e770bd4280810b1e7602aa17cc07706d205ea14ec2f9053a071c0fe51378b3e062a89ac41f1f1944ce2b88552a26308f412183a2a25f0d5c7ba512d8bda173a895c40d07e944a6319845b080541ce8398872a247448c893d127087e11046ef51279bea10ec6f35125842e0864119822f04ea0e8a891cca7193a10e464f512183ce175418181b8a1f7175487d5067846a419a88fc5d50bbe3baa833c215042e42d4833429f853e023405d511d8c76446e1bb836f043141061bb9040a21b176c31d9105037606dc10b834b221944661a88216a22f18ec7b5cf6b080544562c685c70a0a140c7a245959eda16547a285030b8d3dae2ed8f47080a0ec4285858f0ad63daa874c58d21d1442634c864aa0cf08d48339103221206ea889c2570429442e10b8215036e06ec882834b221544261a59108a22318d410a510f864e04e2886c63b21be0854885c36b22130a741d151078af6059a882c1bb05fe06da3bfc77f10d507be0f781b8a20708d483382ff0375440600b84a7094a140c27550ff891e1aaa87ec1b706a606e287dc1e7036d43e63178233042d43de2408466a1eb08cc7528355037543ce2cd8750a083166c82050f1820200e2877c595094d43b62a384a6a1d709b41538214a1d314147be50e7887e0fda7d8c63904ee3ec217ec2fd0e01439618e8216a1c7106c1ee85c6a1c316640c5478187ee1e0404050cb8b3e432c1b6801d0315432e31a90caa1bf18ec10b50dd85460d341d150db83ce178c31150d996c204fc59a50d797721ae45d650d5833a066403650d3865604ca7f3c1d703823f9c3e8495f833a065c0cd895f116e01e449950d186ae19747ba8f46a19f121434482a10d55433640c8860a19709dc10c50c98bae12e41da83b3094612941f3858d1ef91e7607783c10f3a206a863c503218b16542e346cf8fa6394c1df86cf03850d661ac81628db30bf47fd87010db20cc2861c6db1ff542ee32190baa183140c24e84e8a17f1384251461b860e186a85ec569113a3abc77d872d029a0c5411542ef85de1b1c37850bb85261a72821c59706e61b843a7498f883a410a461c5150612047233fc67f00aa016c475467f931e015c461460f8a2a0462303c60f0cfe173c30386830d5519fe328867f0d51183e32d860f0d59291e43e811c8ce719cc08449838a2a1c0249bc937148e031c4c141b58baa06d285cc5470809) (ReplayFast.packedGroup 6 0x1b344d891ab0fba0c3c38f850105ea06740cc8123118211fc14c8759037e16140c6839b0b7e0e8483c880f0bee261439e90a90e3226541a1863920ca26824d8c19d0332048c460847f05321d642c2871f032e06341cd85bf033622443fe89a301fa26c407082e716aa13d439e8b59202242a2394c19d0332048c460847f0eb2161438f818d0cea1a4c4d68079132e1ca48d588910ffa268c4d880e109ea3cd2394c5010e51265e0cc839b0b7e1f762ae873d13711ca60ce8199118211fc14c87590b8606342e2876f101616c444088370f221a7c22380ab0be617d41db802507d626a20dfc19d03320c3c09188c10e3e028c1bf817102da0da41b3899913462adc44889b5235611fc79d802f004e1d944c287d9235a071c0df9147171e1a3439f91ae861f065c1878a17132e2ae43948369156e2a3a394c199061e26cc0cb8a17132e2ae48d6907f069215a40cd89590e522aec28082f50fba17141d086a9033a241c0cb8a17031a2adc3428a8f15660a342c58475101d2b0e7c386f4932f066c18789590e522aec3ee8199136606744838197142e06341cd85bf14762b0a0a1c99708fe0a64407838d0286051c3c787a71eaa05ac08449978532265a51dc2990a020bd41a48a3b132f05d40b9816f071a1e3c3d3899694770d242b4847f0532140417a880f0b6205c40b687911eaa04fc3c647298fba0c3c0cd89590e520b9c8cf47dd861e065c50b8199073616fc3aa8ac28e530c3c8d88ffb0e52066c4ac8199136606744838197142e028c2e1839f031a0e6c2df83a1071a201c7a0878f13fe22743ee8aaf14762934017873d0e0241fc2f986150ad2212c0f08ab9033e11fc32180ad14de013c12a4a3b861e46c47fd8729147546c60cb8a1706ce467e4488aa49ff7066418789b3032e285c1cd85bf06922b0e39e907e9477066c4ac81991366067448385c3031a0e344ff861b155d27fe3d3878f09fe2732394c19d120e0a5414c8a4d23462ae2187c197234e0c3c090872909ea140451b8a3b0ffb170c1cf86d50df91f7e0cb835f11222822394c197061e04840ce88db0676469c1cf818d07361ca44ee802f052a0bc45618a390eb211fc38d835f1412224451d85f70fbe3cf405680c1018a1e2c4ff87dd1eb6067c16147df85e20a54017819703320e6c1d0804f00a604fc4f1810d04aa1e940cf87df1eb51c6e1788295005e0e3438d878f0ff92b0e0ce819711b606342e283a10d521a1455b8a2d012a27d423a8f8b06c22b0c8cf4729832e0c3c09091a70e520b9c17a8a09147622462e186d71ff51ca61878121032e028c394836106be27d450481c7235a28f48a3868d112246be2dc83950e321d3a448c1970d9a1b5c51d86bd1121451e2dc83a1072a451a8d6c39b0b7e1cf28a3c751050241b631c8718956f17141d08ab68e530c3c090819d032e236c2e283a10e520a3414c89f514722ade34386a88e530c3c0908729033a065c46d833b234e170c0c68f41071a1e8c3c789cd14462adc30d8a3a956f0c3c0908197234e067446d818d0e520cec7a087a3071a1e3c4e68a23139e28e423588a7073616fc39e830f067604840518197033246a451e884b0e561b1c32189ff1dd2278a18bc201062d273e2e283a10c321ab24e6c03108fa210e08687fd827e02b2394c1970eb21d5c51c91a314751c9631b85ce895f12bc35984ac861f06641cd85bf061e1cf44e7471b805e0a548a3810c8a3b00941f5430f832e06644bd8363033a23248d385c5067a0c3c4e6871b0be6147428082f50eaa063423588970d7a1bd238dc2f50a021d540cc819d119216e40c685c507420e5435689cb053211fc23588970e361bcc75686cd0e4319d43a9471b914e06641d085c50d5a272c05181970bea26fc38d87290e5a1b142b289c7074a427238dc1990742171435689cb0bea26fc45381970146190484e871b0d7a1caa38dc1990ac20e944e3451d85220a3414c8993133e272c3439012861f1c6c2dc8395061e1d4c3a786310e310c3e19e8755032e06644bd8363033a23248d380a3031a17141d0819b0d9a1b5c36a89a701fa03841738b5d0e7e1aa44e58299100a0b463fe82d0814716e40cb8199073616fc1ca819b0e061cec3a7830f0dae1b5407e80a30e4a469c28e812120fe272439089a68a3b065c0cd80fd0b7e0e6c381873b147a282451b80e50a391c960cb819b01fa16fc1cd87030e76285c55e8ab7154a1c86073851d96aa1c745ac40a38e0616e41ca874f0d9a1d442df839b0e76065c0c6819b0a3a14ac29383810e3e42a43aa80a302461c8c8368a1509ea133e4268841099d028e3aa8197033603f40ce818d033225bc46089a313620384173836709ea133c5aa8843107e1c9474388051016028c0854381832e0664390430f8b7e0e6c381873b032e066418783810e43049c092870713010e0638185b9072a1d3c3668751033a06648d583810e421c8c09188c108fe11d44da868513591c8638f850105ea16fc1cd87030e7642a43aa85270a3a06740c681990b8a0e8483c876f0be6225435686f10e42203c8d2812311820a644da51a5833a065c468829914310e062df839b0e061cec854871f0b720e543a886750e9e1b348d28380a357065c0cc8a1b024626da854c197033242a28d2c19d03321c8c09183691182266423f868713691c8e0ce819711a2))) (q (q (ReplayFast.packedGroup 6 0x28e18781af024e049429086bd008606640ce8197117606fc4be847f0eb2028c2e1839f031a0e6c2df85f30c821b3439f873b17ca26042ae8643109a278c3b5870112fe17dc17789651dd225aa320c5f30dda06640cb819b122e170c2dc839f073616fc1ca874f0dfe18c44bf82f50bee2594394864105f3157417c46418a4219d40cc819d032e22ec23f82990eb2066c48b818d073616fc426884f0f461db4337810d015a1a74004875f0efa0be485d864100c51ca61cf83a110851c9e44e872c8ddb06640ce8197117611fc14c819b122e170c1cf85dd0bce17a42f286910d1e1bfc4b4809512ea25fc03d8b2916362c8458885f50bee1b3c845875d004e3cea375c3a512e11af60cc830f035e049c0cb81250d7a25ac2df839b0e7a260419e855d0086067445d81bf12fa11fc14c87590336245c05185b9031a17141d083950ea2148438c880d109e18dc31c889d0eda1cb4320864312e6278c218824d009e06b4056802f12c91af60d78197061e049c09281990b7e0e6c39e8981067a1574021819d117606fc4be847f05321d640cd89170b7206341ca82ed0ea61b34290884d101e1dac1af82ef12da22444bf45218332065c0cd891709ea14044bc87fd12fd010e18781af024e06640cb81250b720e6c2df83950b021494290858312f225d44088199061e06bc0928127032e0e6c2df8043067a0be639e8980808706bc1878127024a065c0cc858312ea1a4c4b483610cea066c48b858112f21ff44bf82f5033a22ec0df897d08fe0a642e1818d0b8a3ab42f985f50bee25c44b283c3008506fe18781af024a049c0cb81990b8a0e8435481bf0b061a144ba41bf861e06bc093812505f206fc0cb81990b8a0e8435691ad13020cf42ae87550be6067445d819b122e028c0c6876f0b62213445287e11d0e207c39586bd12e200c41ec46bd85f2065c0cc85c507421ab48d689810be6067445d819b122e0e7c1cd86ed139e25fc4b282f50d8e00bc14a8f5b12d604340cf80c105850be60cb819b0332245c27f850112e21bb44bf41bf835e065c1878127024a06640ce88bb08ea1ca44ba41af833a065c0df88d1035e11fc23a8a190e5228420d7c30f0e3e1bac8d5850105ea0be40cb8199037e25bc2af85b9031a0e6c2df8395035e1dbc44a87270ea61b34378873d0d7a42a2393c2f9061e1c7c37591ab0a02065c0cc81bf12de157c0c681af0b623a1c3c8876f112a0bd40ce88d10b8a0e844cb8a110e4e1ab455b85f3235a27bc37a90a9051a01ec36289cd0152284c3ee8a0c8e4f065c0df8997142219d417c830f0e3e1bac8d58501033225bc2af818d035e16c47438791101620dc3b7888105ea067446885c3073e17141d08a19234a1c9c34f89cd0ff617dc506802513aa07fc1f585db076e179c223807b13de1a342e749978cea0be4187871f0dd646ac2808197033206fc4b7855f031a06bc2d8876f11020bd40ce88d1073e0e84394868b0d1e28648d287270d3e17dc4ea87fb1087009475c81fe8ff73a1c3c88842835f0c3c37591ab032e06640df80a3073616fc1d085810a4a14842c18a1514221ca450c899713621a2c349868f0ff61cec5f28bdd2152190c10c85f713c6173c4ea81af049926e60cb83c308aa28342fa8bc88ff70e6c2df87fa936316e41cd85bf072a20463a98751102216e42e2846109be2f1a4cbc1bf032e0c3c2c18a110e5246942c08a150e3e1bac8d5850105ea0674468819912de16e41cd85c50b7e0e542f987270ea61d4436686f3112a27fc50683c32056204631b87fb8e7a1c62393c5f3037e46940cb8a19061e1c7c37591ab0a020bd40cc896f0abe067446880a30cea17748d691392152220443c83490f1e1edc44e8ac310961b1436386410c86284c4fc8a0f0e4e278a394c5c507421a1435446eb85f2065c0df830f0e52204437585810ff50be60cb81bf073616fc3aa82f89023065c0df830f0e3e13d43fdc7fd14291f760cb819d11a206644b78055074a283a376c5c507421bb2394c197033a23442e283a108fe11f450c8a0d0ddb185435646eb861e065c0cc81bf12de157c0ce88d10e3e06342e283a10ede20342d888a50fc23abc3c88e870dd6286435691a30c2a2754506829505e22732375c30f032e06640df896f0abe0674468871f0146170c1cf839b0b7e1a5c14c86eb0e7a1c0437e90a90be6177c42586410c86283c4f186ed14261c9c4fc82ed139a0e945064727832e06644b78349033a23441cf839b0e4e013c84980ad018200bc16181ad13a91c9e1cd83a104aa17540d683a50c411bb60cb819d11a206644b7839b0742031c365881113f2013c12a819f035a275401782f103c11bae0cb819912de0e6c2df914505f31cf450e41bf837e06740cc830f024623042c280a30b860e7c0cb818d0b8a0e8417c89b50d522adc34291ad133226b404a899721520a3403b847516462cac3aa873f16521bf459391ab0dd61bb439342f9837e066418781230e3e028c2e1839f032e066c39487dd05f246ac44887fd134603f40708b5d0e7e1bf217cc675033a066409188c1133201dc23f82990eb2161438f818d0a02265c3b7880b0b621fec44087bb0f2209ac34f82f9015617dc07081c3004e1d8a3eec30f024606640df85b9073616fc1ca87dc8e5306fc18781230b7206641cd85bf072a1ca43eec7530ea2) (ReplayFast.packedGroup 6 0x191e0ce819711b611fc2dc83a1072a1a8439485f70cea277427ac7510ea6071c36f8eeb0501110e23f805304561fcc77d878f10f202b43508025005e17cc14e89dc878b065c0ce88db0b7206642e283a1072a197432c86870cbe28a403986ab0ea21d4c02a85df1dd62bda0bac19d032e19040a0812111b6010c0cc87590eaa272c51e865d0cbe28a40398055158105be0ce81970c82050409088db008616e40cc839505220a3414c89e313ea272c328865f028f1a1c38c87508287065c32081410242469c0a184f50a0228dc3fe888a8287065c32081410242469c0a182e705ea28240a2c8911115050e0ce81970c82050409088db0676469c0c681990eb6201c1c688310cde27fc51181450e36050c0a3880f0ace158c84e83a51469051e32081410242065c4ee8a23033a236c021863f0b8a0e840a3869d1396186435586850d0e3e2c51641478b4201d40cb8641028204840ce88db008618fc2dc85c5072a19d42218a2d08ce11a41f6862d078a1d4438c8997145201542084143831a050419d8807028a11ac453875b0cde1db40ce81970c82048446d80430c7e16e40cc8395028602a42d0805300aa278c84e86670cc228044e5872d0e521c0c33a8750828b06740cb86410282048446d833b008618fc0cc847908fe42744e5865d0cc228044f180532179050e3ad880f0eda051c0544141833625640ba888b0a021d5c0b78141033a241c0cb8a170c82010c0c6839b0b7e051455c8a3b053211fc0a18abd02e205b41b483670e723cec54789a30c5600940178031149a2abc305829c828b065c50b80430b7217141d08395028a0da454786870d561d441c1c753045b177c1984145833625640ba888b0a021d5c0b781450282067448380430c7e06340cc85c5074208b42f986ab070611ac34488a714de014c58180730cba28042b4872e87070674483828d0d0e2a3a116c7570c7e222437a8abd112e197c235829114dd05d60b7814502820674483819b12b2010c31f85c3073e06348d88acb0e0217cc5368ab91e421854526804d005e2b9a0b7c19b12b20bd444582e713460bc452683870086170c1cf839b0b7e3c8436c8ab90e720e0c50041458336256402185c3073616fc0b78abd0e72051417382f513461b6444541458736066c4ac839f028a03040628aa4828b0674483814514de0a440a0819b12b206340ba85ad0b4e14047b1888b0f6e46c41c64175833a241c0a28a6f0336256432081970332226455781750ace158c84e83a5156905d60ce8907033625640a28a6f11322abc02982910282065c50b86410b8606347b18ea70f661edc01787a3149a042430d816d11161d5c1c6416f833a241c0a28a6f00a60a440cd8959032e285c320856902ea222c28082f502de0304438816d0ce505be0ba888b0d8a2ad43638aa10336256417a816f033a241c0a28a6f00a60a440a08641008618fc1cf839b0586067c1d2822d155e27fc3f94175833a241c0a28a6f05220e0c55c87550282066c4ac86410b860e7c0c6870123623c8430a8a4d155e0bc44ff838c82df0674483814514de0a441c18ab900a6066c4ac85c3073e0664558807302de222c3808f210c2a44fc526416f833a241c23c814514de014c1488141033625640cb8a170c820e7c1cd86c70a020bd4550816f01820b0c0cf864682df15a43aa887102ea22a20a2c141033a241c0cd8959032e285c32080430b860e7c1cd814514021d542b48689070e0a5414c8a4d15723c84330888b15621b1c280847900aa2a840d682c30182053c45487b302de1e8c0844689828a28042b4819d120e065c50b80430c7e16e42e2838315721984558847900aa2adc3b688310152104403a807700f20fb45478ab30d12119a55bc19d120e010c0a28a0107062ae43308ab100aa05040cd8959073e0e6c3da8f651e860304552c2bd15410e0e3aa8141033a241c0cd8959032e285c32080430c7e170c1cf818d1476222c38091b10be63cb4441846b06830b9c44889a2828b05040ce890703362564021865f0cce2ae455880550ace05143da814f01820d040628aa086830e7c1cd82bc828b0674483847f0532010c31f85b90b8a1db4418866f1eaa104434e8075087e0fb433a846715650506320804307060e141a28145068205041a48a6f15422af432f8ab9154a0674483847f03362564021863f0b8602b479e878f0a02220444586a10be6462a552ca6f00861954550819d120e066c4ac839f074200940178031149a2abc0d6860b03fd29b614c847f1d5528e60cc819d119226cc320804305220a644c9865f1395287623f8eb11e59272e0cb81991396048451c4a138c523afa445c64111162aea500c641032e066485549f9846e084a4e7c0cf0f260002445c1970332222a4d1c641032e06645528a010246268a4d8c0430c561c642dc8395132e17b42f48752932f18ac78d48498c564092421c5dd1f95204626f84a68fbb4094380473b8c524092395c3a1072a09fc2f482848e530a6434e46ed853211fc77e46bd8a023f62321c62d08461012320c197033204dc5b14043832e066409b804316c50c3e070914885f31e4442442ef806229b20dfce7107e506be35b8b72814710fc1328fda80871af433a804303320c3c0d78127033a065c09288bb037e25f423f8759031a0e6c2df8521014644e444082f90edd)) (q (ReplayFast.packedGroup 6 0xe8434286aa8187065c2d1863f0b720e542f980c30d422864083c6a30c120cc43a840c38be6065c293819912de157c38f82f50a0218fc2dc839b0b7e0e5443c887b113a1dac42586f321521b3439c88490ea5029604e8641008618fc2e1839f033a065c0cd80a502460494468892d1436030c30d87011e4228342f98a19234a3cb4440834113fd030e04e8641014a048c0cb812513aa190404e80a5024a066c0cb8123125a0674468802f052a286c021863f0b860e7c0cc86fd0e02177c0618107015a014c02a89e3141e195c7e54107832e0674468839f0b861c0406185f3033624b401782950f161e3c40f88810d42286430a81731419030e23f847d1432185450640a5813a1904021863f0b860e7c0ce819901861c0405281410e3e230408381a108fe11f44da8615135106860ce8199118226140178295034202aa083c19d033223044c2802f052a0bc40cb896f073e170c38085f30c7e06341cd807502d601dc03c8171133226b40ef89b50eb23cb4536888111061e9c3f1810703c203040cf82b1058626820efc5b90b8a0e841ca86a3050e008423441a1833a06644608985005e0a541cf85c30e0217cc3c5878f103e220435089b50c2a26a40b9c4ff07b105061cf85c3013a1c042f98641008606740cb81990736066c09388bb122e05044b282f1052a00bc0b9897d0c2a1a8c026897115ca2b9c27f847d03421f840f081df033e0c4c055878b0f46043406082b5058625aa189c1bd032e06641d0839500ea09a41438968834306640ce8197117611f40cd891709fe16e42e2878f100602ac1eb8075076e1104234897482e7065c0cd81990c8202740938917033a22ec017829505e2010c31f818d0eb211fc796888111061e3c3f180ad03c2002c3b0875f0f2a1df4290800b0f4e0bc43b7810d0ab6156406781a100c50296320809d01860e7c2e187010be6010c31f80a50c360c4c0ce81990e3e23044da817313510c4e1cf85c3013a1c042f98641008618fc0ce81970332066c09388bb122e25f44b8817388fe3cb427f80311102200c1ec4141813a065c0cc85810ffa25e2061c197033246ac093897e814b170c1cf8199014a3c844db40a5813a19042e1839f032e06640938f2112fd027632085c3073e06740cc80a5136623240a08295053226244e5809d1e42222a04ec043014a050432081991366067446482991396027414889930cb6194414a8989051a267c1c3819712f6066c491839f072a1404061810b01be038407189a71392071c17086e30b9d030e0528141147228040cc819d11920a444c980430c8226cc14c89cb0cc2270c2b28479070a0e2c0cb897b0c7e06343d087a3113a2134396858b018627120a1c16b02e63ccc085409d83320674464829513120a344cf82911326066c491839f0b8a0e840128031013e02744df861903fe07f4355824704fa2baa0a0c043033202940a1814100ea065c4bd819d119201dc4cf807902ea271217ec50105ea20220bac5b90b8a0e841ca8693233a1d4423389970c5610120a0c143073616fc0a087030e7105060cd8199014a248c0a1819d119205040178989006226fc01280430b860e7c2e283a1028a18ac305816f87d607f40ff85ef208905161cd85bf0e7105062e1839f02de05140cc819d014a23240a0819712f6066c491839f072a3cec06f80e105ba269a0b7c199033a0294464814101561e3c0cb897b0336248c0b7888b1e76038407189a70dc227220b7c143033202944d9819712f60d8c021818d02de0bf41c6833913261954332817485fb066405289b30c82010c3ac8acd139618ac32c81758da6173a0b7c19b0332029449182e71122269a0a2c6fd1115050e0cc81970c8228040a18565213a02944bd819d119216e41ca816f138a051403b899f0d26451c4d88750828b02940cc8a01028615844e381970c82159484e85a113660cf43aa814112f60d8c0cd8923033a23240c6814482df06640528a01028615844e381970c82159484e85a113660cf43aa814112f60d8c0cd8923033a23240c68079028b05ec4d3889111160bd43ad876d015600c41d289be8287066405289b314020cf43aa8141032e25ec1b1819b12460674464818d028a030c4e280790b1605ec35e814281871c0c2dc83950c8202943a786cd0ea219d402185c3073e030c34587dd17c105160cc80a513660cf43aa819712f60d8c0cd8923008618fc0c6872d114e11ac17382f5028705144d34141833202944d9819712f60d8c0cd8923033a232432080430c7e170c0c685af0b5211e423f8475213a272c4e286610cba28044ca80c30e5a229c23582f105ce0bd44c489a71116185c17e40c38b720e54054c7030d0a1d42052c641008618fc0ce81970282469c09088db02de05d40a1837d06260d843ef888b0a0202a450091a91096228445188a70f461db41e2810d0ff6042c09f80c308ea39bc05243c58c8205040908197033a236c8d3816f02ea050c1be80430c7e0c4c05491a91402212c45289ff1446228c337836113ea0d7c5048025005e277414e85f30c323cb44e540a98c8205048d3812102de05d40a187df111614040cb819906c227d41af8a090622067446d833b008618fc2dc818d0b8a0f144e5847f0886278c3338665145201542b3864711021e3c419876f0152104421e807507da28b4339c69308cd) (ReplayFast.packedGroup 6 0x18ac38c4141833206740cb88bb0cea1a14394897c814b065c0cc8641013a02a409381250086041c061858312ea16044bc81410a4a168c2d080a50336245c17a819d11761d5c31f818d028a18ac4cb85cf12e619944f1807300ae2bf420890df106a2bdc188816c828316e41ca868f0dba1d4a083c39b0b7e1c0c39c83808187065c0cc8641014a027405481250336049c48b8501033a22ec3ab80430c7e16e40c6839502820dec1af836112da25a40b780c313021cb4452876f08f211fc4b9897d0c9e051a061c043014a1d5c320809d0152049409381970336066448b850102820dec1af896d06c225a40b781730fea0c441bf819d117618fc2dc818d07420e54061884f0cde050c4b9817513c6197c332897d0dda041c33a84f512c905d602b822a8287030c31f8197033219743298667028625f20b7c19703320e6c2df855d0ab626044b9816f0d22265c39c416f8b720e543a887530dbe265a0a1c199033a065c45d83a1072a041c34e89650cea071c10b82808283065c0cc8641014a027405481250336049c48b82f50a02067445d8757008618fc0c6814302de278c19c81730aba156c2ac898112e625dc32e814112f905ce453863f032e06340cc85b10e5a030c4c0416f833206740cb88bb031a05bc2d8847908fe25cc330897c82df065c0cc816e82870294320809d015204940cb819b0332049c48b82f5033a22ec3ab8043031a05b44f1814302df15742ad89810cce25ca0a1c6410332065c04e80a9024e06340528757024a067445d819b122e0bd40b689e30a02010c31f85b9073e0e841ca81431302030c427866f0caa197c332897d05321bb450e8107101e19d42f98965066e1d4c4b581ad0b9e17b40fb416d86720a442354143814a190404e80a9024a065c0cd8199024e245c17a8501033a22ec3ab80430c7e063419e872d08d6229414c82910ede25f44f184790cc225ca0a0ca6d0bea1baa061c199033a065c45d847908fe25cc32e897c81530294320809d0e3e0bd42808757008606740c681990186161409188c1015226d414c847f028226340a181a10aba156c85486671355050e0cc809d0c82030c0918141131a067446080a9136a1614052871f0a021d5c021863f0b860e7c0c685c5074200940178031130a26a40a190a90caa199c4d5855b143a17cc0b74143813a1904061812303321c7c0ce88c1005e26140128141131a02a44da847f0532161405282f50a021d5c021863f073e06341d0855d143a16c40b685f308d607fc1a181ad134105060cc809d0c82030c091871f0282156c2ac89af02e6010c320809d0282157485480c3024606642ad89ab0ab226bc0ce88c1015226d4052863f028601d403b8079133205d44d64173833205cc4d54143833a0664460847f053202ac3c788811e5a17d40a14173833a0664460803102870e944d44141833a066404e86410186048c46080a9136a11fc14c8585014a1c7c17a85010eae010c31f85c3073e06341cd85c50b7e0e840ef86ed143a16c44c286750be617d43c889a9028242a439c862b028600940b74143828602aa0b6c0a50c82027438f8501033a06640618123118202a44da847f0eae16140c685b10f22010c31f8a1d0be60bd40ef8985053205c41b48367015626644d18025053905060528501031a02742c287570ede2294021863f0b720e541a3872d0e061d42054c19d0332027432080c3024623042c280a50e3e0bd42808757008618fc2dc818d072a07840548985028216c4427876f1d0e20c445282b1131a0a440b989ab0cba05b44ca8703101e0da43a8868713310ac60f0819d0332230438f82f50a0218fc1cf839b0742197c8548847134206b416180c1021a009401881ff0c3226a20b9c19d0332230402b841282db078431f81990cc219744ca872d2151050604e86410186048c0cc80a9130a0674460847508fa26b44d48619028102a60218641013a048c0f0819d033223042c280a50e3e0bd428087570b7206341ca81df08ea26b4054812303320674460818d0e3e16140f081df08f226ac32e90a90cc2265401782950c7e05cc396816d11421e8c08541e1833215742ad90a90cba26aa0efc02f052a06860a185b10f2202aa0b9c19d0332230431f818d0b5211e44d586610cba2654854846b114e1cb2061c197018627540ce88d1014a027432080430b720e540b9847908fe1c8c5078a190ea2193c32e871882e71c7c0cb819d11a200bc14a819912de157c17a85010eae18fc2dc818d073616fc1ca87fb114e220c2d885270b06212c50890a90e72041c50c81410d0a0e0a083c5f71e59030e0cb819d11a2010c2e283a10186469414689ef020e1a1c35540c3813a065c0cc896f0abe067446880a50c821c7c17a85010eae010c31f818d018605cc2f98107143a2862083c5b9072a041a0b9c197033225bc0ce88d10b8606342e283a102e6286435581410cea1c8c3438a11101616c44f788370f223a1c3fd807b088e273401283b707d628320b9c63f0b720e7c0c683a1072a11fc37685b10cea1fec3a98751004a18ac0fe81ff0bda4112061c1970c82027438f80a5008618fc2dc83950b4614942c18581142228540618141143205cc3a987510dba18ac82287ee82e7065c0cc896f033a234417a85010b86171433a89b90e52220444189ff0ff6147450641418b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x26fa483c637120d3d061678fd09e7b1acc6ea4f3b8bda3baa799c1b9037607948984f2d8c460aac3544efb8d723bea792c62d0c661aa2790c6331d7d22763e687d911393c6e745889c9a471acc6914efd83ae39b6736875c9df71acc7114ee99dd218ac3168dfa9dd3386431b8df29dbb14a41fb4eb1855202f2755c51902593a8e0e8902e9d2b1a5c33c4e658ec639da721c7631fa138fe5f08ed5074538c608080ec9c5b1544021412f82d604ba715c71b057918561ca85bf07360cb430a4dd3857a08dc0dd4dcf9e4a069a67ac21b04ae25ea44ec1d9113933ce13089ca998f05ac6638760936305ac4d88760998f1e640774a0d8a322832640c637080d2f861198fb897bb0cb40214b5d8d324292581c6b91c3d2b9e35c8dc0958709843b287d90fd62b0a566c15721592b2e1308ac384063f0c0e04abd846a06ea55dc63904312ae60dc90fd05792ade6a586b11a8d2ad670786af1c192ace65686b119512ac61b78752955f419c11a914c884318dc2104aa59ba21abc6e74aa19ba61ac46e74a9f953e1abc35a8e22953f38943588e20951f38143578e0294db33d43578cf2949b3914523c6af1c8528f665586b5195928ee70e8a398d5e386a51ace2d0d6238aa516cdf90d5e37da514cdfb0d6237da4e4c43f1391288e2f58eea943b1adc6f54a1b9366378250cc6b7142f1acc7104a158d6e32aa508c6b31b35283e0ec845e941b10241bd4a0984d20202500c34b057926d60b5843f136927fe1348f0693fb1abc67649f9859e33b24fbc25f1cdd27d66cd89dd8d5e36724eac6af1955273e3588dec939b0af40d9442f9d46192a214c429085d272e11082029393099473749c7a2fa3f8a4e2c265040d117e3b1905288a3117c22885c69387097c83149bf8a9a10124dcc6b31b7926d613489b48f1b10fc7c144218f1a150c29c8420936f099480c497783b209844bb49b5a0e63c1a4d9c6b31bd126c63d6812e8f1b101c3c68404935f3b747b243738dca0dcc87949ad84523caa4d5c3d30202076c01c49a983b607024d3c6b31c29268e4198d70934310ec74d499f8d6637da4ccc6b31c61265e0ec8ffc932b10ec73241478d32051a4c9c5b5031526362e590eb0d4d205640a87de931320bc81649858446018a4c1c223040924b60b5892c9133003444c49819c2a1744706497f8bae38fa293c1d90a4d25f62ed883292f707644bbce9520c525c610f8e5492df0ad44e7496d8d6631e24b5c6b3190125963588cee92b31abc702494f83fa06ca4a5c441127f09a4737492d899603ba495c69903b6180482e81c09247380c3588e06920f153420348db800e1fd2468c22111931d943f58fc6918311047c848a784ca11047d148a584423f1a451c4331f2122863738602913b069c327906291330ad472c48978d663832448c6b31a21222e3598d46911303ac07782e70219220e3598c2e90f735cc0ed8d6090e31ac46be485b83b2417a425c6b11865211e35b8d7a90730ef48668fe2901312ec40448338d6635e2418c807194120261f383ae900f1acc65447fd8d66331a3f9c1dd0e5f1fcc397905e828f19e40a390628ff7040449f47f59cb63d9a3f9c00d07a6077487847ef898a0f023f1c5290fc320e424d47df898a0efa3eec4c307811f2e11882168c270e8c30985c309cd10be21785c68f53163c81d47a182a2035a210c4210b8e1124201478d88a610823c5c06b1f7a01c23bbc35304990d5615d835501ad1d6e1108e588eab0c042848eca8e370d541a9871b07320d541a980bd00d51cbe3bb87cc8e530d2c15d47238356193442d87ca8e3f3ed41de471b80e21234035442188321082376c40723064312375ca9f13ee038c4a546e38dc627f4070894e8dc7039c072892a89eb004c27a46df86ea062a36ec19b0332035234ec69d19511b6610d806e8d9f15bc39a46bd84360c3486f469d856a3212348c52907e91a262e486e50a12165c2734665860e1c0232fc26120c5196e14d82868caf15ac2b984048cab112c20c84028ca3152c789464f8436444a323c54706fa190686384068c3714a47394617847205d2210c4210b8d18562a980428c1f088465b460b9d96046c304c509079909c611882710429181e0c986bc82f7064c0bd42fd83260bf20cac19514d917de00d910085430a8430345ef8a1e291a2d7c1930f51168e0c990788b4311c48c7456587b6438a2b0c4ff113115663ab878c82e712040b945278016465a290c41d22c914760018f7289eb0074858440f88de103a221c62f13f1041e1838106882711fc39441fb8c5a461a0fcc1fb073a07e2208c3e522d10f1611b916c870b18a485943838b1a43021c0c22304050dfe2ea90da86fb18dc85c437b8c761012061c5d9018502761b7809c86d314348c543478bb244f21a1c37922ed0d061bc91368673144430d43378612260a189c50721850bc62eb90b685630c2430741e18c7608620efc513206d071e2ed83b083431b3c30141758c7243920b9c5bd0b82120c83e416f888209a47c7416d89960efa0a3c86f0fa9051627e85f50de5050e2b7873882830a6c13f41078a1a3c82061c247036d02a6147869e814b17342e484150762120c201409d8e2a16443a840438b72065c0cc8395008618fc320809d015204940938107018616842d1858312ea02944c0833d0e5a228c33781410ea2) (ReplayFast.packedGroup 6 0x2bec7e3825f0fce394c3e99086870b065c0cc899d00ee25d21a4c21b033a065c0cc839b074223f446b88c504be2e0c1a4840921aa094457a85d907090d260cb81991cd20c34090813316c1096e39085b90b8a118c1ca814113da3bbc1cf819d032e06641cd83a103362e5c76b8b95162610ec393841311ae22d412d806d081241a473183f3079e1304071882916921f4c07e82c50386074401a804d15b5096e5ca843b03320674462819704b6099c1cd83a104a22bdc2ec834911f60e1602c83b1079e40c21a4c385173618a431f8199033a231456485c30b720e7c0cb818d072a199c33089150d2a0d242b485e50e9e1bfc5d0870312261cb4377902888271c9c21d86750b72065c0cc839b07420e540cd887f00ee25d443c825115ee18fc3148055144a199c3308a330d2a104c5174879887606740cc819b00da10248348e6307e60f3c018882915b61f4c026801103a22d2407281c28e4f10ec0ce81970332066c4a388fd13e61c9c036840920d2398c01880e315b600445a44727833a23f40cc899d0cea16e41cd83a1072a094457b863f0c52015454a86670cc22a7434a8a9908270d242b485e508261d3c43c87030e4d27b63908eef043616e41cf819d03320e6c2e283a1072a11841408f391ca2091c4f68b97173a3b5c5898af7220209a44ce88fd00aa436a4f6ceef1ca2091c2dc85c50e42118479c83a1072a0a0410d819d033227b486e90df177e2e2c5928b010876097c89b50dfa1ba0e841ca8281033a066488090df16222bac1309137933a015447e50df87420e54140819d0332066c89b8203133a251c47e87e700aa394c3e98af515f6421e0e09087227d27b62dc85c508c227b45e54e518b72171439084611e720e841ca8281043606740cc839b04a201b42048e5121b5437686e8b1b01462efa86dc3a1072a0a042dc85c508c20e7c0ce839b03362e5c5ce8ed7172a2c4c88090df04d241a4008894711fa00c456d4e519ca22efc5e590db164939462dc85c508c227b405190dd163527b60ce819703362eec5c28b1d088209a4464894711fa27cc728802701c22b7c0088b4c8e4327b487991590e412a363188eb88e431c845d949ed8e42456c5d948f7951a23dc03c89eca2b745148ad50458c5241128add14722b318c42f38eb8a297456c58f47218e42006c58b4b5f8b720e6c2df839516bd451e2dc85bf0a9e43a28a2c19703320e6c1ca914a8e4316e433a83950e421d4289ec62b20891c862dc85c50cea01d423387210bd6007c1cf839505b244f426f90a09d733ae477750a19dde3ae42dc819703320e6c2df83a10c5609447f090a10aa144f62f585c3073e0f3437283df0e011c861ca85b90e4144de1cf839b07420e5413282691dad2d6e0ce819b128e23f40178a4496b32d643578b5aa22705ac502c19722b22812880c439087e2c6a735ce6b04053bbe77783a1073643541254e5b9cb63d5a87ec25f12f543ce2dc85bf0aaa43a249bc2b503ba24da777c3a107360934216824a9c5b16e40cb81990b7e04d409983270a9d2d7e1948e2c8fdb0e7c1cd83a1072a2c3c5af8b4516663bbc0b587eca1e32ccc875c2bb0db9395e57c8b391cae2d8a5bbc69d161d2d0e0ee81db16ed2cbe021839b072a0ca247cc19d032e23e2596c25f038127be1cf819707360e841ca8b091db62d0c5968b2f04be0c540b589eea1d3010c872c39b072a0caa7c4cbc313e31abc5e048f993e23e2447c807d11a53e260ce81971f11438e28c830d00853f862e185b9032e0e6c2e2839500863f8419450dfa1be2efc58d80a31729437e1cf819707360e841ca819b21ba2e7476b8b13169210fc1348e63128e038c4f950dda1b62c94588826108723f6a86dc43b01463f6c12f8b8aa18b12ec25e85c69d47175475150c3854607f208bc50f022d43062e986228527175486041eb8bb607ac149804ca1833c5486e81baa17b142428784a2a0e7143c83950bb83ce3c5285cc2a9017d42de0e785cd043142ce28185750b8d111e1dc8446a16317640db42ad801e0ab2855c4970a6142a62ed81b6a14b00440c5457d8afa1cf284ec52902550ab624982aca12708d4108485d845e1fc60f581b685270a940db422b85261fc4337822b04c22172845c1db07a6422a83fc261038110be2178202a0fb035406c857702c938de3598e368dd717842e746e38dc61baa83cc56b0b22171a74bc00703ae3a5a839c0d302311bb632b86eca0cf15b41fc855484db078c13650658afa0592136c22f04da172c0db42ad855a02ea136c22f04da085282ec06d090e021c85650378202001406646a38ba21a8a7bac66d0cd20d6c7ba46418b9a190420246ed8a061bb2817c3d3206140962b585030b1a171a7fecffd07654046195836d02693ff61da90e909491a9610d86a50cd93fee20f83b09f430a6c7d04fe384be09a46dd464f83ae3d4432781c09fb3087c4644fbd82a21e2a0bdc36702f526ae00289aa832b1d640ca42a1891e0a827dcc00521e1191e31b86469f4745d47a345218c5a148232ac6330ca93e8609d8375050d182628986089f1f05440994f8b86020aea7c3c16902753e0e12b8aba9b9f07646e74f73891e404a7b1cecb0b760592751c1f303713a5674a8ea28d471a8c30e4f5b9e0e3e841de4aaf8c722aba751ce530fa60ef475181c09e87086c03149bf8c6e)) (q (ReplayFast.packedGroup 6 0x24a45a744e58812071a16dd143006d0b5e0d78b6c84b306740cc8aed1d4a2cca091c635108503f600f8ba500222b7412c81230c7603f41e984e5175e458c16d40fd80222b744888b39000a1d743e98259024618ec0cb819b1466130407e82db058a0b5c5c08fab155128ce0088add003e2e944888b39000a3c72272c5c3003e16e451984e5174a004456e8259024618ec55fc3d31553458c5d74a338982004456e89111672001400f8ba504b2048c31d84e11f2210cc519840685b70e7c0cb839503360b6a488ca93158d048e55f825902462be40ce8199003e2e9403684091752005c58b843b229a0fcc41387c71d4a2de410d8f511221048e56481230a322ea42dc819d032e17140cd8075003e2e94231843b15a20fdc07e8829058a00740088e530fa62e0456e81c301322b941de4a53887e3b72488c01d1701048e54a8b63175216e42e2801f174a005c58b84630876048c04c8abe824706740cb8199118a235c091891091c706745c88b7915ba2e0412f88e294072d9459d813f15f527662ee8eb2921f243c5a18b8693372e0c5018ad891c306740cb8b5b11c201dc4ec490f83ae076c5bd425995520962471c099043e238a47bc19d032e23da463c8c711de016c48748fb8d6e2c7a1c2c19d032e06641c288fb1622294c029899a962301dc03d8a24961714641fa83f708660e12580cbc70d6e2f3a572c0351169096e12d8e98959f0efc5c14aa9959e2aa2395c3a50e552b6e2a4854d12152b46260801f132a2e92567d145158d2aa65548ac7a2aa2eb2554cb910a32007c5d28aa915f22b1c5d48a93167200244d08ac9802e2c5a563cb630a8e2ee418a8b630a322a4c7498b38957f004456e4aa9833a06647ac8a7380b245324ddc39b072a151c0219145065124262e1839f0b8a0e841f581fd12011c863908b848cff06740cc867f137624240298a72954f19f43a84a95832e066409a49fb841e08344fd4a2f945e2b4a38bc39b072a1c5c19542db85b603f2549c199033612e406b4a8d883a3dc2519c5b9072a151c3a74a2f80062bb2510c5e31f95280e1e98b8693f706740cc85c50b7e01ac782821493e70e7c0ce8199073617142df85db038e3d1475284b91ba610c24f6c00703ae39724dec6151dd61c945af499d95a20f4c5904969873e0e840fe8ae315b22b941348a4515262a6216dc01d05b5256e1ef8ef6921718540cb819907360e5486946158b72185247ec1d1009923b625184c11e3922f60028009159d1e3e206825f20f51cae06b82bc870b06740cb83850e561e3c02d88cb00fa238a3c7c19d032e066445e807d11751cae0cb819900ae01e402a8966870b028c02a8384814706740cc88ed00b6231202cc0a30e561b6c02c872b0bda172c75c46db9d8e104a051c0590e5617b4777819d03320e6c2e283a1072a25a414280a30baa079c466841321420cc412886a900da187c8af86db074a128a051c3a1072a17144ad8969050a3bbc02c80130436170c1f5890b13da176c1d8840911fa028c3c748fd95be23f45dd490b8b863bbc02c80130b8a256c1f585b908c225a40ce8199163a2b445908b251636267488083d3048e3a3448589bd00aa2baa3c7cbbf15ca1e3c5ed49ed87420e544ad8969050a01640098adb172a1e3c5cd499d8b8a0e8435585c307d616e42308b1d15a22c845928b2316360f4c55f4969803201624adc02100b125460cb819b12d2254449780e712b525a64b48aa701c6280a4b4c0e501c22882395c05900321caa494c4c509962f5a48acadf02022cf2489c5b90b8a118c0cb86ff12be2aa40708a2a90f32c2c5688fbf16111cae02c801d00b200841ca8413074221e4142872b151921e61ca839f05ba3bbc02c8013119a2e9443c8b1691fb1e3c5e448cd83ce178c0e7487995ba2ebc3c7c5c30b7217141db83d308c60fac47c472d859e2eda393c5c30b8a0fac0cd8ba515ba2ebc59c83d303b63e5a390c43b16211bfe37f8bbb22022efa37fc43b08822f2a377c0e31f2115a67e3825b9c9e3f4202cc059002e096c5c04413a1e645148a3425b8e422e9402c8ba913da096412d8b91032e0664099830d0a323bbc10d819d07360e84750820508121fac86a882d04a20fdc2ec86290866025420986690d063ae2209c39b0b7e1c4439c425b80b2003c39089ed0b8616e41cf85c507420e5487986311d7217742f281fd07d61bfc17084eb176e2d2c0cd84cb059e25545258aa7155a00d42fd8ae280b3016458e825b170a097c10d820300b22c7412d8b8504be1c845dd8395028206740cb819b0fce394c3e98fd103820b140e8841315be008c07e84c1077e00d401988b0882706740cb819b009a0f3c00883bf169a0394073892880b33bbc3908395028216e42e2846304b6016458b4349832e06640994259832e066409a8b2e80b3086c0ce81970332096421d8b831f8e097c3f5882d0692233445e805907ea1464091813516c9016610d840921aa2bec02c88c886933f1c3f5882d04be10ec0cb819900f225a41a483f50812015486a8afa8693146446480511fc22bea12cc21b06920e142098e691fb60fcc84b833b06c2097c12c882910562e0c729856900a21d7a2b4c197033621fc1de8ac7033a065c0c6819b079e00c423e8ad9015a01343c781ad071a0bb44fd4413870a066c0cb887f0436102486a805515ea) (ReplayFast.packedGroup 6 0x102454980270ebe1df410a821b1cad0fc6013875f0f561d9c41783a1072a16e42df855502f60a1c31c8519122243542048219061a2c5c37f812f07e22da2233c385033a06641cd839500860cb40bd86391dd6458c2f584671d4a129486a80fd074a2ab40114467872a0e6c021832d1dd617ac76085c5074218e48b186ab070a05ec14385b908ce0c3407e8a93004e170c1cf88bd094a0e944f98aad0e0207dc3f68b170dfe23e44b4899b03ae238245ec043070a0e541cd832d1d8205ec77585eb004e1d9c40d891107620f3c25384c1162e2b3c1df86ff177e24fc5b243858b720e6c2df83950bda0e143e28f3b11790e162f685cf033a06641cd83a1072a0ca402188cb1eb218b41fd863307fa094452482850709232e2f6839b072a0ca402185cf0e2643ca1c2caf9070a2c5a45ec55517b9014637f85b90b8a119c488819b140a244c07380e312a5009e028802716f2003459c4051804e0e7c1cd90ea805b2a4c716402b887e0fca013c199033a009c7ac8ea500b201aa013c027073e0e6c015802d0012002c878402d80560e7c1cd83a1072a2b14579402b872a0e7c015802d15260e6c1d088cb000600ac56e402d917a28ba015c19d03360fa40f9804c804f244407e85c30b722b1c0138af90012000c0158ad3002a004c59d8b3500a21304275802d167e003c58489a501c205ba028c00900062b4c00980151676244455f805101c6132c5a0802d001e269659f8b3b0b7206740cb85c507420e540cd8b09050e11a4220887f11690146004800315a6004c07e839f072a0b64028402b800600ac07e839f072a0b64482c01315b900ae549800301fa170c2dc8add002a139c55f802b00a306740cc89a500a2241255fc911033a065c0cc819b01ce427c0288252925f20b4816402d8bb6179476085cf0c661b6a013cad1004e002457c4027804e2be456e8ac9002a03f42e185b909ce2afc015c01515c9009e0cb819b005a009c015892e95a32b4456d8af89217242c1e3918d1c592b6e004800315b62b845648ae592222e942628bac95c3130448885c3073e00545698a9315c2131c3808e9d15d12b6e07e85c3073e17141ca82d900263be2568caf9157e00241e480fd0b8616e42738ac995262ce2563cb7900160e541cf839b07422b160068aed1526232a55fc19d032e066446c805112f12ab60ce819b16e925ce204861a9287087c795491980a622ac02a88af80b622ba455c19d0332066c029891900ae22aa094c9110ec21eb4094491f861a3e0a465d15d203922ee0cb8199213638b2459c8bb1195014e0cc819b123e06740cd894300a622ca46ac911167a2c7409f812982d604a48718a0a917706740cb8199117625cc02988d4917706740cb819900b6015c45d4aa98bd644f253ecb2b0d722c7a527c52d136129268c68f3893cb2f143588bc092cf06740cb8767146220bc12b83f708660252465c19d032e06644f2896700aa232a4e0c07d146124360ce8199121a29f402989c0948306640cd891900aa250a519c26514633a4410349098b8a0e844844a0b82d640824ebcb7f16c20c545c749878ebe20ac4bdc3f5032e066428c813492af074412b8e6c927709dc88849098ce2189c2e886aa9203065c0cc8adb026923de0058e5891bb152454a46e9879e3d121e5c5c3073e1c041e586e912210f2e07e839f072a0b641e588d307921b92374c8d307922e0439680fd073e0e5416c85c30e02065c0cd8baf176a2edc3748a0b12ae038c5564255833a06641cd83a10bae3d6412a43cb8796234a467c72d119e23dc1348b6e919f06740cb872d222605ac47b807b119d234e46985e10ba63baa469c02111b900b60ce81970336234c01688ac91bb06740cd8909009a2b7407e839f072a24ec31c839b074223745a38b53168a001c12c48dd9212243c07e85c3073e0e5416c88dd17021cb42f58701176a1b9426f86b3175923760ce819b120223740188938927724240bd819d03323a9449d81c70812176c0db821b162e3cac57c4951846e42c249dc19d0336013456e4909873e0e84518417b801e05ea46fc0fd073e065c1cd819b05862d2c5da8b7916720ad43714677864e1534021417b803605ea12cc765113905ee56e819d003218e407e839f03320e6c2e283a1072a2e9412c82e112a22d1c51981fd16a61cfc1e981db16ae1aac46f8987149e1a645aa817b168a3a9411b8af100a629020bdcadd174a0e841ca839f01fa0e6c4a88a3316a60f4c0ce863904b20b840cb801903fa2d1c0ed88df0b8a1cfc3558a4f0532066c49d802713ae2d5c5628075113a206416c83bf077a24242c4867702f63a5c19f897a92a309645d28add12a218e455f49518c7209641708ba515ba006407e839f072a28cc52482d912a1292631c82e101fa0e7c1ca84c105b20e7c1d081fd033a06644848a49121e3a9455481db175d2aa657a80031e3928ce12c89558c72458a170c5c30b8a458c1f5425995ba2e9400c80fd0b8616e427582590fb228cc170872d17010b865198019073e0e5407e82e1176e06740cd84cb120a25545c0802f038528ce07e8b5884b32b7440c825914660efc488819d032e066c129802b0ec928ce48884cb176d244607e8b4a84b3206400c839f072a03f41708259033a066c482895500620efa12cc9110eca000c003800515260962488c0fd22ae))) (q (q (ReplayFast.packedGroup 6 0x394c028817b05860b760138b0516522d0409f8128858705b41e789f307962444265805102f6009c0ff80fd035e2a4c3ae8e5304aa170c2dc84eb073e065c1cd839503360b0c16e86e317523bfc5bb4051835e2a4c01383cb0ec21e543ae825500a212a402c83fb070a006424f4385960a0e145f3449f9ca60ff6357891109962f3477f8b2687f7009c0ff891107961d7472987650fb209541fe83fb17ce2e7c5c682811e822c9a1fec1ff04aa244457b8af5160a3d041408aea87f709541e5805903fe03f40d78a93004e24443b087950eba394c3af87ab0eca1f6402884a9033a066c1c284cb02da3ebc14083cf0e4223541678e5f1dfe23f443c4385804e2d044b780cf16fa0abc7784281922206740cb83a1072a05b47d78433012a095c1408fdd0c62210c007899a835f014425481ff04aa009c48881af17862ef45b28bbb098e1f8a0d7c255122224a42dc85bf0aa2010c18680270eca1d743f58e53160206bc013819d032e3e442198eff163e05ec04a9001173106be12a80270fc606ba028c2550b8603f42dc81ff09d60e1424f805107f616fc2e285d7086209544888929004e3c741e783ae87f707fc12a83fa80a30e14021839b072a014419443fb97860fc635b8bbc80a3244412a85c301fa16e40ff84eb070a127c013839f033a065c1ca817b1dd60b741e589291f221d748a58a071ca6014477f872d0bd22e121e5c1ff04aa3e221c2c1ff04aa170c07e85b909d616fc78c438383fe009c5b28a0302522c6a0ffc39b072a07fc0218329065a0e0c1ef88d2870707fc1cd839500860ca41968021079507fe1ca80fd04aa0e7c16e80150b7216fc1d0838507f61544549861307fa179c2e785db03fe008439386dd07060fc236ec6dd0dfd0ff61ca85b904aa1d4a1fdc38504aa03f42e185b907f6151c274867f0bce11541e68ed108050fee1ca82550b721d3a13fc02104fd0e161ca80fd04aa0e7c16e819d002a24440cc85cd0b961fb47ac801b07fa18dc3e2863307f640e430a83b500422a4c1c18b17119e0e123f6c5cb0b9a0e5407e8255073e0b742dc839b0b8a16fc2aa85511dd618ac54980590fda45fc1da8383057a06ec46f47ed8b9a172c7758a728dbb1b744884727921e2b8c56b81d915b11bfe48881970336422236ec6dd01ce039476c46dd9222065c0cd893d01c2276a33fc3950b721d4a334c5e10661184e2f08fca88c30e7c0ce819907360e841ca8bc71eb240721dfc0270ec90e161ca839b065e24441cf81990742066c57a8edb15b243644eb810112390b8620e862d0cd109561df82e1070a004c12a43bf877e1cfc30a42e1877e0e6c1ca80430e7e0cb212ac385077e0b842e9839f0bb600641cd82bb0dba24442dc819d033216fc230873f094615541d583a91eb209540108ba515f222cc33f899d02d62dc2230c2e10ba6176c24e83f1873e0e840ff839b057606640cd8add16f22ebc5da893716710efe1c282e1073e176c1cd82bb0dba004c2eb85d30bb60e7c1d081ff0b8a1ab4488819b15ba2de45d78bb117662ce40ee86990ff50e161df839507361cfc1c28bdc877f0e7c17083f10b92174c2e1870101fa0e5416c86e50b721d4430982e10ba60fc41ca85b90b860e7c38085c901fa0b643a8817b162e1b94260802709be11841df461387420e5407e839f07360f2c30943f187420e541cd832900860e1414082e10bb6175c12685c90ba6170c1cf870101fa0b6437285b9033a06642df83f10aa2184c7ac801500362be44718b1687e30e841ca839b0652010c1c282810b720b842e985c3073e1c042e480fd05b21d4437284c1004e06740cb85c509be26ec8158095162e0efe5d286ff1f210e1617085c90ba6170c1cf870101fa0e5416c86e50982176c1d081f70b7216fc39f85531526137c5d28027122206740cd8f1d079e0134393899a85c30efc79083f115260efc1ca838507360e843f68461174a04ac19482811e72010c1fe82e0825706640ce8f5907360e5431d817b065a010c10b851904362be45b180fd073e0e5416c812b027e2ce2095c0270ebe1eac3be8911032e06640cd812b00c610248c684331f22039c48d446188c22e923f6c5b9072a17ac3e289bb0ea111861d08395050e16e41cd85c5076e11a423081e11f4e3ada230c199033a3d641d08395050e03f4549802707360ca44dd8b1715f22d8c094813f13de2cda1f8c3bf01fa0e7c1ca838505b224442e185b9073617141d086150c6e0fc419480431d8e0a0423083b709ce0b8458b846916c6444c2208bb285c306740cb8095001e0fe417083b088cf006c5d24461974a17ac4de43f1877e18541ca83850b7217141d087c51d8205ec2f58469050e3adc38a8aba877f03f41cf8395070a0b642e185b9077e18545af817b1dd63b042f584e700a2452a1dfc395070a0e6c1f8832921e6010c45e83b5076610241e7846707360e5419480430a32009c3b3881b105e118426083bf07ea2eea230d0f301fa0e7c1ca82d90b7206740cb85c507421cfc1408461012a1fb245ec39b072a0fc4194804321e60e142dc819d032e17141d0873f0502119c23080951179119e2f587130b9d0fc61c285b90b7e3b04233855502f63bac2f583f1117b03f41cf839505b242643f6c051162d0fc61c28ec108ce16e42df85550c723bac2f583f107420e540bd8287076a) (ReplayFast.packedGroup 6 0x2be4029802d00ae01441f68e2c80af014486b89bf175100b6028802711ba2a5428c876700ae20bc58b802d175210ec1fb4057832e01440cc909b11ba2f440288a950a3204ac41581970332426c2df839b0e72009c4c3840d07ee014454a8519005a065c0cc8133033a10cc21c8095041e082413d890917bd014e02880270b721714094828100a62bac589914b11ba2a4c02c8463163a2c240519101164a1d943e68b2712e22c3c2ed86af0db62ca2029c2810252009c488805315f603f402d8aff098a015c89d8afc80b72bec57b8ac100a2009c48885b9033a065c0cc85c503362374549846315fa2bb421d81af0eca1d9c28c87eb105e04dc1f9830d1462081403b88b5118a016c082834508ee221a07ec28100a62bec57b8ac10252014408f8027122216e40ce8197031a06642e2819b01fa2374549805908c62bf4576843b144a279c0d788d712ea1d7c14883450ab63aec0a6808112621edc1318103071903f6140805315f604a448880fd0b8616e40cb85c515fe139c262805708c62bf421d8a2a80af01444df8b0680a70a04094805101fa170c2dc819d032e06641cd83a100a623744df827d09ce1464016805704a2092c4c7843305860b24513897900aa2362161c1c7079e06740cd805b05920b0c45b42c9922213145ea42c38332066c490805512b9016e013891101c61d9c40d83ba80af00b4013891111660b0c03c86ef00ad014e48880fd0b8616e40ce85c500b2118c45980a300f2014c07082c309d6016c37088e680b70b0c459891100a603840ce805b0dc2240a02dc19d0332016c37088be85872444459805301c606740cc88c684ff00b428c8197033209fa029c19d0336014c45788aa8503065c0cc83b7005a146413fc13500a109f602889bf21d104a60288197033204d4094851904aa0c3413e9155004e2f1c4b38b9884fb04a428c82551526003c1868027033a065c13e8433012a095c13f8afd12ce2bda13fc255061a01640ce819b1166246448880270eca1f6400c891501c207144b38b7e84fb01640ce819b035e22cc13e891880af014c02b8a4084fb009c01686ef1221028e0cc890d0146015c02a899084ab0d24028412980a2065c0cc813300a226fc872402d825200b45d241af804e39c40d7402d805a09540cb819900a21304099813507420e540108059002a03f41cf871705b2184c0fe86dd21521c9a12ac255005b00b40288677033213040cb813504fa17ac2f3867e84fb03f41cf839500420b640cd801507420a040fe86dd0e4e176c13e805111ba06641cd827f0e56242a140c5d30bc20f7c13fc3cd07f20ec2016c051002a130407e839f032e06641cd8395005a008409982d9057a09f42e985e107be0ec44fd85ce84fb0e7c1d081fd0dba3c5c39341af87ee2bf2094c1af025209564808050835f0144094816d91ba19dc86b412980a205b445d812882db119c0d78ac9167206640cd80d7095205b45d641af82522e940d78b1683ff137c81141af9722005402c81ff061a45340d741ff804e24443ae879715ba04040758ba90ece20bc4e083f6835f009c3b3882f00b201441d083950086152c8aa8bc715fe09fc585412988ce27940948a9316722f44095882b177200541fb8433229e24440808fbf00422c5c5c0895f09be1cb20bdc5d720b104ae013875e825303f42e185b90252139c00d812b0b7216fc2a78a7d033a066c45c8197126a16e42e2807900ee2584339894882db009c3f0412b81fa16e42e1812909ce00542df854f00860144488839b072a0cac0168b3902022b72094c5b90b7e153c0218051122203f41cf819707360e540cd8963146e0384555832b05b200b459c8101120901462dc85bf00a204a42aa839507362f72094c05104aa009c0ce819907360e547ac812917d62dcc582875f0f5605b45498b4102560cbc5d08043062a3aaa095c255033206747ac812916e605b454981ff17860b7400c812a82db014430a412980a21ad43578be880a309542e180fd0b7207fc275805121da095416b805104aa07fc0138911025205ec4dd816d17ae2f0c5d084c5077e1fac4518199033a3d645828197012a263c12b838117c505b612a8051025205ec4dd8911033206747ac8027073e065c1cd83a1072a05b449483bf1f221f643f58433012a263c12b80191fba3b5c57a8381171105b60ff8051025205ec4dd83f0825309542e180fd0b7207fc2758051033206747ac816d035e04a41c18a9307e104a6488816b0c6e06640ce8f5907da1c0c01384cb02521d747c88f1d198e1e5c21982c9059a43b4203898f0a3226c413e813f0d6e118213ec33b032e067446c819b126600c427f891107360e842b0888913d21e7c12887ff062d06be12a8bb682db014412a85c301fa16e40ff84eb165243b447d405184aa07fc013805121aa10240d7816d16362ca43b3881b07f905b60ff8255004e1d9c417816d179e2f0c129c43b07e505b601381ff04fa1d743cb8767103616e42e2846304aa170c07e84eb13e22444013819d032e066c49684cb02da3ebc16782532276257c390803100262b7a13ec1ff04aa24445b98b6516d22c342658e62835f05ec539405183fe09540138911033a065c0288b7316ca2da42658f910eca1d74219843b08721f647298b0d16de05ec140827d012901460d78a9304aa009c48883cb0eba)) (q (ReplayFast.packedGroup 6 0x29641b1835d131604843ab8191072e0cd41cc84f302921ef43dd87711d5e0c240a685a11016013c52d847508e611bc4728a6714ba02fc1d282f286130e6419a839706ae0d6c1ae898b06a22964090836302921efc42084f3071e158c2af8a6114ca0ab42da850f0a16250452d80e307721344366870d0e9d0ab61ad835706ba262c2af8a650aae164407e414989e61d5c0c8817902ee01d403c80df01c623944a080bb017a01140278025008e28fc52d85fb08e20ee41eb881d10423abc42781490ac6030480a8a60853f037c1ad835106ae29641b181770f7a3abc3b887bb0b8211b42de835d1316064419a856722920534060805511ca124c248848714ce296c52f87590b42202c53184fd09fe29a44a0830909c212fa0c4c121024a278453285930311032e19a87bd1d5e053402787710f760d6c1ab80cb09520314060839707320a7c08e804714b613dc1b885b10eb20ab4533437186b60d5c1cc847708f6297453382f38cba401c80b429f8b8214542898509017e29a452d8a63008a1d5c51f85a105e6297c402829f0516294203bca5906c604840c78397066a0e640bb817901be01d408c811505623d7c2e084ed0a2629a45318a5b0eae039c52b807711ca011405d8a3f009e0bcc2fd814d0f661edc3dc876b071a1684379828b14be1b348208a5080ef1d5c52c83630242063c19a807708fa29444068eaf029a026c40782f306e228fa063c477101a3abc0a6804f00aa02ec47240c5818a25040638a60818b032c06289448e4301dc14680aa8e2f063c23a80790b163cd2383c36d03151bfe07883408deb15cc24480fc80a3123402843098a2a0c2437e40e18dea038449e80e71271038607080e314951bd64ed892701ca274a223c587088d064e0c985010edd1bbe1c2856b093a122c201854e8dab1b547e6449f88fe127a085c0e302151bb626d84a683eb0e641ab835b037607d2373c26904c2326a371c34b06d6028a36ec98f0bae07ec0948a8c8db718ec2a683270e3119fe1118f290e0e081233bc1dd138e3d9a339c48307d519863198647883e083a076c2cf099603b2320c399071e085c1088635050d185624180fc8b8f35ec3578d788b8b30bc3578c308b87341c2618d0a8b7f21ec0eb81dd1b2916e60ec8c0e8b5f30c435b8c268b2b08847ed456587460eca227c44f01f915860eb80071cd9156e10f800b2031139e29c840489931acc67144678d5e1bd2230cce5056a3832228c6b31b250e266ad82211a710bbe1778229043e34da177cc5d04423162046c0bd05de022c04689de85df279c0448a5485db0a3c8a040ff89da16d42e08193098203fc06280c714ca29645308a5b14ce1604092850d0eb216c44268a690f723a1c3b5881f05ea17d40a68145009e114408584cb07ad03fe27685c108c20bb401280ff150a119c3ac80bd017e013c45485890b0e27ac0458a7e81ff009427685c10326160407f889b0b62013c3dc80bf1ed20bbc47440ff81fe1d645388a87024a143406e813916610bb627681930992160417685b10eb20e2453881251e9d0bb63dc8e871ed204341768a58899313b42da819314de299453b8a8505da1d647a7810d023e04843d28e8713c61db42d0818914fe01d404588f1093f0a64055446189da064c3ab82f508c204343d387a3112a21342c08a77150a17d40a284c90b5d11863ab86e7098213b42da85c1004a114402788a9113616242c389eb08ce29fc04580bc88a3064c01280bf08a21184233855f0b02127c3ab880d1d5e139c0628a5b00622392273c55901be038c0a5811f030e278a24fca7b006223d2233ca77006223c2230c46114f211fc4754461806211ec479445194ea00c4477442987320e7415e442186020452209c4b9004d101e7ee83fd82d63af219dc58f0ad612c419d80fd02523f521fdc009027e282a1fcc135069e0caa1f8cc0f079730bc15a8bfc878f0f841d843c589461ea4253419b8ba60ec4213819a804f009c25143bf9d1207021ddc6550a7203f2013c0271ff90e8e01390c48743009c859439f804e1bb21cdc0270c810e560139078870b009c8124293804e0a4a1c1c0271e650d260138e3e868b009c214433b804e1142197c02708410c7e0138646862f009c8984307804e449216ec02707890b5e0139172859b009c7d142c9804e431a161c02721910a06013911484ff009c885427d804e1652131c0272219095601391168497009c2b2420f804e3daa0d7c027203d06760138ff28337009c7e74199804e3ffa0cbc0271fd50636013831e82db009c7be412b804e3db2094c027143d04160138f2281fb009c2e340a3804e0e8a04ac3070a1a1c0202dc02700b2100c20383a5204a0f3202cc4150805014e20e85d7131e0f1c1d8405180ce4622021d0a91e2e17540e383b30cc2188431285df0a1a0c0c37e402d847e0aac8544027805a06740cc806d08123d640138767105e014c028402da2aa00b4204804300b201440cb819900b6426c5d6405b8086104a02cc0270ece20bc0288255064e2f444bd80508087014446e8059061a010c2a690d680b300b420e805111ba009c3b287eb15f2016c02c867717a9016e57c827f005a107401389110ece206c3b287eb00a2016c04a890708661fba04ac6b91746260c5f2405b82da014202ccbd313062e6202bc62b2259014e4bd8ba8805b) (ReplayFast.packedGroup 6 0x1cc35586ad0c521a042e740738c1a1964356404b872e0e3c07e87330ea21c042ee867d0c1a173a023c35b06ae00bc52d835d13160d4452c8335073216cc2da8103008e2974039804b0eb2299c2cf81050b22297c532813707de2dac79283fe80e716d41ad8357072e13f427884ff14d2298c4a086fd0e02138c43e8eca809711dc081857f0322031c2d880750ee20282023c35706b60d4452c835d1316040c2da857f0b6600bc52d8191008e23942cf89e1009601cc03c85b108e2042a03cc35706b60d4452c835d1316040c2da85b314b60e643ac875714ce29a432e81050b22165c3568a5f026e298c30283b9079a2d9a039c35b06ae13c42cb8a6280970cd41cc87b90ee20534039804f00ea02ea023c35706b60d4452c835d1316040c0178a5b03220e5c19a847d008e012c4a084ff013e16d42bf85b306c601e40bc87c10f761db4405838b0155012e19a835d06b60d5c4c5835114b2040c0178a5b0096052c0608397008e11f42bf83990b3e278403b80bf0f82032c3b68a69093e02ac53382950cba468451f40bf8b6a16cc03c404b8b6a16cc05f404794b2262c08185b50afe009401889411d96047406f80c102961ebc3dd859f13c20d8c0bb402f86ba0d6c1ab898b06a229641cb83350096011c472802f01fa040c0a4814b029a030402a8a5d021a009408e83a50189043619a835706b60d4452c835d1316012c02388e5005e03f40818149029a015452e810d0afe0e642cf810513c2297c1b1817908ea1f043b6849f0e42299c528868705e5043608680fc829303f405fc0bf021b167c4f0807980f2042e0828a5e817f1ebc3dd8a591316040c2bf80a180e6027e2cf89e0805f0d5c1ad804711ca0d744c5835114b20cd41cc838f0b6a13b428885050a26042c5348a6312820bd40458075005e3a9c08680550f4a29743b6849f14ce19741f286ac811701c40a587b30f46042442b80df03162782038c11f031100be1ab835b0a2625042888a6905ea1d5c2828a6306ba262c08584ed0b6a06441a88a59072e0cd41cc838f00ea00bc02a809f01422974038814b1ed2047c0908a6513c2061c06f85590b0e297c386906680e31ecc3db8eaf0f460e34406885706c2161c4f08a510126297a017c513128200bc51f80250a2229a417a850514c6042c276814f0f5e1ecc3da87f70f461db40848f5501ca299c52b8619053a07f487f8a51037a19d41b0828d04d5011e1ae835b06ae262c0c8835114b20cd41cc838f008e250403885b509da1444282810b14d2298c3ab82f50292009405f80bd009e053c3d987b70f721e8c42b89e10112022c5288a5f06c20bb42c3838d14ce16c4145846f147e297430c865d202d052617a87571e9e3a9c08f8121009e06244f080bf0112061c0248a5101be28fc1b0828b05f9040e090812513c2164c5324071873201c405f800f1ef1038e422853080e300fc02580fd0afe0d5c1ad804712820d744c5835114b20e5c19a8399071e02f400b8019010601c416c89e1074a295c0908363018a0c3a039c36302f1011e1cb8399008e046c00b80bc80970d741ad835713160d4452c8397066a0e641c785b30b7615e439985750ade2974532812501c61ecc3da8eaf0f461db40258073008e0522039c98b14c225040398071017d01ce012804910ce28fa025c98b14ba040c52c8a65024a29840c8807311ca015423c804b01ba25046238c5115de13ec406851f0a461d446268c4b0c6641c2025c04b0293036c08e404b804a012c0568295147d040e06080c5023a077c0128047147e239402a8479052a02b2071c14d0296015406080c511ca011c08e40cb81c60d6c1ab809b0292297c1a88a5906c60d744c5812103220cd43de8eaf029a052c2cd810314b6042c07e85790aea2974530805501962392085c50b0a260312081c33501c60d6c1a8835714b20d744c581210f7a3abc0a6804f0ee2026c0a48a5f0eae06441cc84fd0b6211f423b847b11ca297453380bb0af21974354845b0861038e1ad83570136052452f835114b20d8c1ae898b02420e642ab85a70ac6157c5308a650b1e0e1407e8a630a1e142c4a08a5b01c60bd40bb87bf0f46042c012803111ca021c05e409b86b60d441ab8a5906c60d744c58121071e16dc2e0809b0ace157c52e8a6502da1234245848114b623945338a5f0bea01e40bc87c10cde44e433a870d0ea1026e236835b06a20d5c52c835d131604843ab8191072e0cd4156809b0f7a1eec757880b029613f427985010182296c531894109123d7c14f8a5c813711b42de8a5906c604843ab819102f2026c757880d09fa13cc52d8a630256124452f807911c9026e52c8363024205e40bb846d0eae0cd40a6814b018201dc4a086070a02040c0c9809b112a2394249849114ce296c2fa846702890ab652c81210eae064419a8a6109f220342d88eaf0ee2052c0608077018905261ad835106ae29641b1835d131604843ab8191066a0e640a48a63055a0dc43d78eaf0f7605e403a807911ca02f4012830914c213e4442880d128211c40238a5a855b0d5c1ad814914c60d744c58563055a140c530437186ae0d6c0a48a6306a229641b1835d131604843ab8191072e0cd40a580c106e2298406284f91ebe01dc06f80cb0e2e23921b8c35706b6052453183098b2e0e82179c65d0d5105261ad835106ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c533848b14ba159c24988e500aa121452f848f14b6170423685bd06a229641cb8335071e022c03c8835104a0f5420783b914ca3d3453140798f721e440a680a700e701d4038404b805e1704236835d06b60d5c4c5819106a229641cb8759009629942af8079091a122424088e514b6297c2c1807314c6168427883b90f7221347b4881f01820f54045c025006204744a0407386b60d5c0258a65005e01e42408a5f0b06122452d848d11ca0d4452c835d131604942af87590b8216dc23685bd03220e3c0458f690182023453484fd0bea1dbc4058881108a44e433a87510e0601cc298408d872e1b52045c35b06ae012c532802f00f2120452f85830912296c1ae898b0abe1d642368191072e3abc40684fd0daa29a203cc35b06a20d5c52c835d1316012c53281250abe00bc2368335071e297403c85810b0616145318a5f13c2121c24188e514b6015414c814d21221ed403a876d1ef602b4018894080f30d6c1ab8a5d06a229641ae898b00962994092855f0eb200bc2e0846d03220e5c19a807914d2026c4f0808b013e239402a808d029a3c0c531409f872e0d5c1ad835114b20d744c5802f08da17043ac804b14ca026c4f0808b024a157c2de81910922121c52d8a5f09fa0fbc405884500e614ba046c759032201540a690911d5e01d440691810a022502045c55f032203047b48eaf101a13f42808a5b0082250203cc35b06ae0d4452c835d1316012c532855f0eb200bc2e0846d03220e5c36a870114c601e40608f691d5e203427883e114b501e62e085bd094e12fa039c495097d012e386835b06ae012c534802f0b6e11b42de838f00e61234244848111ca296c52f829909fa17d439a863f082e1a842a78877092a127441f8a630772161c26686cd0e9d01ce01785bd071e1cd434b80730bae3dd2039c5b700f1012e34b802f0b8216dc2de835b072e0e3c37e87010bbe012c39a85d100e619b403cc6290ea101ce32985ce80970e5c01785c10dfa1c043879162808f120452f402f86b60d5c1ae898b005e157c532856714ba158c53083950a1614342878a5b14d225040238a670cba02ea023c2f5071e0d6c1ab835d1316157c53285910e1a1d443a786cd0cea16a42fa8145112619bc34d863f0d9d00be1ae835b06ae262c1a88a59072e0cd41c7802f14b6011c03c804b14ce023404580fd0e6615d42b787510e02299433a8a690bea02a40398a5e81170d6c1ab808d005e296c0258a6708f6011c1ae898b06a229641cb833507320e3c2dd84ed013e0284283851514c6250406280ff0e1a1d443a786750da61b5c52b873501ca0b9c822810901161e9400c866f03ee0a5c51f40a186b60d5c04f8a6109da02340178a5b0096299c23d804700f20d744c58191071e29a42fa80a10ede202c44a8881108a02ac53180bf0ea21d3c33a86cd0d3e0e1c37940bf86ba0d6c1ab898b06a22964381870d14ca049485540ab86ba0d6c1ab80ab131502861ad8357005e296c0258a6714d217d404f808d008e0d744c580a114c602ae28480c501ba3392050c35b06ae296c53485f50b760d744c58191066a0e3c26085810b0e162428b8a6514be278438683430ea21794345869314a20a3c1b28a5701e6173c0c587350946198c894854e813f0d6c1ab802f14b6012c533847b008e0e3c1d0850d013e143c5318a690e1a25042fa87510e9e19d4366908d0b460a3c2c38a510d26297a046c08d008e0e3c3a887530e16458a046c02f008e02342b780fd017617741c787310d461bdc3a7408d814210cc2ee86750be6012c0238079005e0d6c1ab835106ba0cd41cc838f14ca02a404f80ab011a145435140a98cea0d6c1ab802f14b6012c533847b008e0d744c5835114b20e5c07e857514c213dc3498a51015222043db88031ed20f6406080c5004a0472055c35b06a20d5c52c835d1316299409280a1086619d42f9802f14b6012c533847b008e01e40c8833507320e3c2dd84ed013e2984046850914c6125c2c0873510161c0c071408d94c213b452c898b14ca049452d8a6708f606444a080c501fe3da453187b51d5e141c337880d14d244e40548585110a2394012808c813f0d6c1ab802f14b6012c533847b008e0d744c58351066a0e641c783a1013d028633a85f306b60d5c0178a5b0096299c23d804700f20d744c5835114b20cd41cc838f14be1cec05d8a6500e615d41d080fd013f298c28780ff128101ce53084f708f6064409285830ede16c444087b9052e44e47b4814d147e2394062804f008a42e2025c04700f20d6c1ab802f14b60d744c5819106a229641cb8399009629a427e80a10cea19f434086870d0a294452f8471013e02ac35685f300e6298c05d8a650b060ab42d889e10f723da406080c501ea3d7a05dc56f0e1a1cd2039c4710772161c426880b103e20dc1eb8447004a01d403d8072813f0d6c1ab802f14b6011c05086810cfa012c5348079073215d41d080fd14c6143c4a082f5013e1ab4055c6590b9d02861cc838f0ea21cc4354409f86ba0d6c1ab898b03220d4452c83350cfa1a04343868514a2297c1b085a108d6173c1458611147d01ce78088e480970e5c1cc807300961aac3568a130df5012e0238605073201cc1c7809f009501e61ab835b07320e3c3ac875714ce29a4025807300f2181404fc6f70e9e1c2c2e740798732) (ReplayFast.packedGroup 6 0x40c219fc21f067d03460689199072e40521ebc2cf0b850f560cb84a6877310ec81743a18b2e2ac21c6c5910e31039e2b6858d01f901f643f88b5115a01f445840e59236039c0728916871717ac26f83cc85030b042a080fc83e70fa48038ea303e6034c026427d84aa105420d828104fa3ada1c3c2d505a6028a05fc0bf09450e16134840686e318dc2a383fe86d710742eb8f0f15190d9621f8ff921cd0d8e2eb841d131e14841af436188a6112407e850d02390d7e1da83b109060e8a1acc87d200e0fa47978ea303e6019c026830120e50c8e19180a286ab3c24001840d0132209c3bd900c808707cc1f4804286a30544035433fa0fe0b2e7278e78852317841ef85d30c3a14344ad416f89960b3c0b74037800e076c1e984c50fbe1f6c40982cb058e1dcc3e38853006e3d5c0d4860105223d5419f87c286870014817433b8d322a6219ac3cf09c90cb635c8c7086271f9c187c86d0cf50c261328fd720123c1a17ec327210204ec047837521c10bd60ee846085e7075c0ec8c1e85db1acc70042e7882a03f2172c0bb08250166224805885b3174c20940d582a20352160c4a7094a0ab626c82ab896a03f214fc06d06b201ba14ec6330bce0f3437a840285333d142448430852f0e441cb832a852b14a44d0428f889a100a075c79901d50a362a086ec832306440c7909c84d7228437241f788ba113a0efc71b0575064e19b8688831317b489e4187863e212a0bcc5ed03ca0b4c0e7417788823d6a0b6c819105a0b8a0a7c22f2236028a0a6c5110df9052e1ef85e10ba6137c1e6895b0676129a0a4c5d51dcd0516216887c8243176c0dd81b7055e074481b8fb909521ba208ec4a5094614cc26a80fc8233152420f8415083612e425880fd021604362cc8f94821704ec09a834f220d04267eb84411f49041e32190470b1e108c54685d702e63cc42858f0d01f9041616982d5062d040e1e9871f1ead03fe84a8cf5210103d63c2807e80731de401c40f386aa0362074c1350e0e04e202ac0550d29038e1cc839d057503762a6910e8177152405d84a681af02cc03640cb884e41da063c4b917b1031625c9032818340f406b40bf8eaa035a05dc5cb0a920e7c25240ab8a12035a054c2a50171029e0a8905c8143151c252409f8b1e3c2c1d7848308c6128c299812a813703a43b0408d8c6e139a045c491007e02f2044c505078619ca03cc38f07320a1203bcf1105360e3c1424073865a0b041b5821480e31cdc1ad911880ab0ddc3a7404b896a1292023c6b91a9501161a680a306460942018c2ab0c3243fa017c35b06ae0d741cb898b032200bc23685c1009629842b1808d006223942498491090e299c52d8a5f0eb2011c06080c50232047404d8025008a213c51f88210bf20f62023c35b06ae00bc01888e500962984246849314ce1d642438335072e0d4452c835d131602342b185b708da16f40c880470b6221343dc883d02963da4256811f14ca12542a885530e1e100a023c35b06ae00bc01888e5090e297c2488a5b0926299c1ae898b009629842b185b708da06441a88a59072e0cd41c785870b06162c5318a6513c21c3436a90430ea21d3c5348a570cea1b3417485f506be0514756888d051e3abc528814b011201c2018c04b005e0d5c1ad835d13160d4452c8397066a0e3c03b80310b4a011c52d84890906123c52e8a5f14ce01547b285870b060a643da8a6314ca1db438686d51eaa410c534807514ae0ba4038835f113d011e1c78335072e0d741ab835b06a22964017804b00ee262c0468a610ac6011c038814b0f6620f42574047871e0cd41cb835d06ae0d6c1a88a59005e012c03b80310b4a16dc23685bd1316064403a804714be161c2c18a6314ca1c3436a90430ea229a452b867505d20d7c0398a6709161a1c52e912914a201542aa828d023e227a039c2990bea3ab2023c481090a29745338055211e3d92018c98b011a29842b185b708da16f40c8803101ba01e453387591152202c2d88055106e1ee452e814b1ed2122408f812100e2299452d89e100ea061c07a8f1914c60fb402383b9088900c64c5808d14c2158c2e08073023a2504045875915aa299c018848f14b5022e2e0846d032222a42d880550f7229740a5848900e2296c03a808b207d01ce4c58a610ac611b40c8802500f2299c3ac884f0b621db43dc849f00e6052a03bc98b00ee299c03cc48f09160eba03bc0c5072e1704060811d004a04641c7833514b20234530856308da06443ac807900aa2974244848114b6297c04d880b109e1eec410807713c203d453183b907a9026e2c3858b14c603d44f0407985321d6453085630b6e11b42de819100f202b42d887891d5e053408f8121024a01c44f08a6501ea298c78c8587089a297a046ca6109f213bc53486d514c5012e017835d06b60d5c4c5819106a229641cb83350096299c24784930916296c4728a5d011a16b427e84f109fe29a453189410626041c19b85ef14ae28fc060835f052a0b944d7408d86ba0d6c1ab898b005e012c533848b14ba159c2428a5f092623942478a5b0b6e11b40c88335071e02340608f650f6a1ee43b6809b0b6216842c18a6314ca1c3455386ee81370d741ad8357131600bc0258a670916297424988e500aa123c52d846d0eae0e2c53480ad020e00cc51f408d86ba0d6c1ab898b005e)) (q (ReplayFast.packedGroup 6 0xe4c1cc832a8b5327e466145a79d12070a2cdc221043e31d2299c6b119d5144628c8e9a89f73bec703439f894a0e7c253449b87a63a0c4d444859b72386418a8d4288a733640068d688667091c199444d872a129a1aec35d20c901661ed85a700b1112e60c8c3703b2304a170c67105c2189a08ec11d0a7a12921ffc63307fe112c27d4403890a263a170c5d1219d04ae75a84b902560eba0a1c5d70c5a0b840fd81430cd90d6e226851082870d6c0a143dd87ba114a1e6c53300950f168c6812906f50ab63198403080a112c04d4281896a0ab41ea8281078a0f321eec4b107ba0eba229c5a900b2166c04d8453093516a61e184a30b4e0f6c2d084a68b4f172c1d845a58d5e32c22d1cdfb0e3a37ca2d0c4b1013510be34c8261085d140e6d88d3b062a37b2128c42906a609421b0c5eb06c20dca224cef1220a2802200c16920dd042e20f82e502150aae28182aa8787134c26c82e70786166c2e584008787136426982e708920f0c15683ae8803136426982e708020f6c1d8440189b2134c173809b0801166e02c809b07fd16660958ffa8b1b08a415a8722899b03f429c84cd0ba60faa266c4b5099914e625a8f8489d3088474f44dd87b60eca1d0c3a11fd1135e1f180fc89570b9c25a83710c2a0ec203ec10100f90b9e20d82e68937012c07e4489884a0f8c7b84473846e3bc222ac3e307610fee25a853509490e6e2eb8411065e10941e3432f81fa065c26e84a6853b40b47308e4c849711048a940eb898a265202ac5490735014e02a80531df5016e114822118d5015602a80531245015602a84550bce40d48b3853d093a0a7202ac05308aa179c319805b0b6e03ac1c58055080503ae22a86330912100a02dc05b0949026e29e847280b714f429980fd09a6128a02ac48b00a9014e22a86330036241c1978021003e005418f84030496014c04d841d19e230e4002805a8137107468e405b8e7e354465b8e4119e2369c0b582cf0202026a029c4550c66100c64085390a86007c18f84e901fa1cfc26b80530bce146400d805b002a45ac1d383cd09821adc0754053865e007c3fe8455120e007c12586330806014c20e8cf680a7115418f801f0496320429c85430c66100c27480fd00b6014c835916b0bb6315c6908cfd0956118a125c5e708aa32042a1863308060fec260824a87f7115431984031902007c18f873f09ae1464483801b002a16342cc8d2301d7241c0758c0d17f20fec20f8bee81d703ac24d84ab198103ae075859b0937126c7dd883a8b3712ac6af4599987a355c65d80eb1a3d16362c68455190214e42a1801f063e18cc20184e901fa102402d801500361adc6468c0320d645ac2ed8c55135a33ea2c6c6b709ae0c7c00a8455120e006c3578c3b1aaa03ac65c44d788aa32042a186330806179c26b824b84960f3226bc455190214e42a1801f063e18cc20184e901fa0cbc26b8a6d0d6e33b22bdc2cf198d13a62f385c109121cfc27483cc87df1adc1f742f585ea0f2a197c455065e15ea2c5c6b30d6e3772197c41f065d162660d8bf104be305a2c3c6b718610cbe2f38455065e005400f8587120e016c64085390181161e180860a865f11542f3832f072e016c06c8609003e0054765457b8c66100a02dc5e708aa18cc02d432f88aa179c319805b08aa241c31980d901b618241978165232215ec1ff4585883a0cca261c25f135112fe0f181e501450dae20e836b03f60ed478684be84f3109c037426f89863bfa0d7c26f04f206bc37182168b0331ec3578c788aff1abc632457d88d63ed47e245798d7e180a2bacc790adf1ac463e45678bae31d2135c4c104d5158e2608519132903be0b584c501dd15663b3882f07ee3fc47c8455780021d743e387d30c9d154e3e687d90c9d14be09e8a0a8a13109c1d740e78a12039a295c2390c81148e0338f7e85430d6c333919a83d317340f485cb0df2187c87d817905420dfa199c6290ba20cca28fc25f1cd910be111842e8a2f103409f80091309145632b850b0a23116407e450583b641fa075c16b020203ac7f245018d5e37aa017c02f0e6d13fe20f912889f7115c07e44f98d6637fa27bcfdf00fd13ce27984f715021b2c54444f78d921b1c54144f394d629a43628a6089df275465444ed93963f7c82b44e7933e37ba272c8971bf913262648cea89c7001c0058bec89c328446c944d189a2381c2968dee89a314a42958dfa899b10ac1d744af86ba15f2256c0090ec1125e13481468927087c4cb4483881a002430d448184420c2223ec43f061111ee841846a88f31f3c78d44219fca1e5481b411b8bb6465421082b702360eca23acf2d0c3901ce0398216817f02fc06d44738a6603f2238c2690f1911be1e981db10b206821cac50b072911b625c8ef688d7077400381a885fb152c17e429d88aa0a720a7c233029d07d61cb81f488b7116c77843bb8a860eea018c5db00610b862eb82e084e318d413844678032432a231c00912dd0d26136834880630bc4216824701860d1c0188ef308b50a8e12782a31fd9012624880491d61117612f843b03823b141f9445ba152176c79881c7225e189c3388629006100e61e981db00723f12227c63b20d5111e1148f50888b0e640b140ab8a0602aa176c2ed1c35105e65e86af197d103e6f48f611ad90fbe3598c8287d3116c48343d98876) (ReplayFast.packedGroup 6 0xfbc31b85d31e920c7c55246e3863e336202dc3631b96016c4cb43ef86e20fbc2f8800b0eca1fac10f8e790f9a149c35b84639c1e1cfc70543ef80161d943e683ef001e0bcc7ce846319ae1b2682f8dbc88c70d8c6dc43ef8c6e1adc2e98f491b7d0dc62e4837108c60fbc31b8c7304b20034624896d0dea31c2231c00b07de18dc12c8463063e37f2231c3ef0c6e002c36a43ef88c60fbc363c31f18e10fbe23186370ba63d241f7446388c60c7c65084630c6e1bca231c5f1063e002c3ae87970eca1f3431b85d31e921b8c3638a6d1c06118c2a984a9200e309a363c36300221a6e6ff8447184d17c631b86b70ba63d2450b43718d920dc46208c9500161d943e6852719450dc636485c90d8e0dc412f869b18e6076483187d50fd2097c4e585610a3e0034252cc7517da1a3c1618c4886e331a400587650f9a1f6437d81d920c63e7437c83711d8e3f8a1b8c3b7037a36d42a38725094a17c437783708df737242a38ea919b6375480184628d8f1b24363825f0d3625ac83187d50fd2272c36e8c748d8f1b24634800b0eca1f346db81d91f3a1b1c37cc5d71b711b1e363858a8deb151c75446c780163b1c36346c98d9231043648c950ba6087c37a8ca108261a7447b46f58c6e1b24379c5d31e922852364c6c90de61a6c12f856118e22fb443e86ef200d1bce31b85d31e920fbc34d86c98de618dc42186c88de718dc2e98f4910fa401c2c58db50ddf1054876859705551ba61e78f708af7132c2bd46e39c0a342c167892c83431d9c3ae886303411b5e3b287eb04be272c6ff46d38022342a363c6b30d8e3752362c6b71c1d18a635b8e168b93172400d86c50b92014c31486d3100d1b5612c88968da71acc70d8697185d1b3e13087650fb21fac39286b320c633cc4c046cb84be272c83189808d93306c34b8dba8d8f283c6ec46c5802a1722321c22121f90a8e0ec84e881a3107c1d78f5900de0344151804c85c318dc3218423208e3ecc827823b0e220b82351c637083e174c35146ad8d6638a46e282210d5904a620f906b080a174c09483b08d5737946d882210d551ab66e288c9195d1aae6d888c919391a8e147837b011a0ec42a183e501f90dae1b1836a8b9326cc31440a5814a1722350cde3193a36c434fc1d90a3d17762ee8de68b93172489a841f20d604a42024515993a1a5c61140a58b9244d4740906b014a145234dc00b1fb11a3e6fe8c71194218546da43718d1e0dc2314c629063e378400d801519421a5c61346599bfe19646134697800e075c22f468983b2185427485668c530c7c6f080531c010ffe1d584b507fd1856005821f21f909ee13d911083f307e4342449988723e4424c8e9a83f307e434485099a7a07e42848d270d2e18442f585e50b9234ec2098d450872076431487c91ca61f4c1de905307a6185234bc5091a811a2630885ed1a61183600685588beb3f4c235453588de1d72284c1f90c1a177c6a4433f83ae0cfa177ce430da217ba0fccab70c221cfc28482ef0c7207e43088f3b1a7600646478d3d0876222c69f91631a82351c8288d27051235142fa898d0d0e332415f82b51545142601081f885df0bbc55b44d58972128c75484db09aa14d40cb84d70a111a1e25c84a31d52130428c8e6685df222c6998d3f1a7a184430c8d2703f2008469d8d4304421a1c6a086890c3200940ee82ee8d13004c603468785b2351c44c8cc88d0b222c69f4681856a1082331c4390ab115e67f883f688d707743e688610af211aa32dc5351fe907e6698888b03f117d66a186991a8907e669f81f9156d0e2625c8ea9217e128c05f84db0be907e60fc86631a7a0e246938d3b0cb618a466487cd001a1d9232dc02509723aa425185190982265430a43898c2207e43318619071234f2177c73f05dd0e26693873f1a82076469d82ef9a8a301c3408d4283f334fc30881f9042f137c40884a30b2240ea0fccd270c22186433184df002a35040ec81f91022031c251853f0a6a0afc258873f01fa006c1ed87430e261c3438a838b21ee121c14f82ef0432196c10b42ef8712093c1778a430d8228fa340c3d30cfb10e441c4673884e0ec2337cf0702da21ca336c21f2109198e4458611156e174c69e8eeb1d8e1864331866d0cde104c6998cc9001a1d943e68d43044239546a3466f9a6a354c6a886531a9919b600a814b181234d46a98d510c4f075c31346638c32174c7758ec71a5634946978d2d02960984694866308721f9c41483f31cf2102480583b122a221ca333c7671311197e3b1865e8cc7098421c86408cbb0884165c2cb0cbd1966110825f139639f47a8465784424212329c2610872272c32087e68c9f1d74320c86d1d2918fe204887c8c5335046a3885b19910a468b08f3f05223fba1c4cd590712302c69c8d5d000e25da313c26120fe393c4e544dd89ba066230cc5d71dc10c4e130843906261c2433d8f8107ed0c4e21c82610626081a30acc07001e323a308cd490c1b1abc6a3460b806218a48684039898a00e2304d00f219a406a263c4c7059e38c43eb8e5e8c0f110413483be8c0b0e5c76745fb8bda176c2e7841303ce17e60f48ab88beb15c42aa4039800a040401c40ed820203b20f7c2b703dd17be72684391f35170e3a180a289af0f9c26b445588aa0aaa2d8c43904c2126a2bfc57f18cd0fe61fc813a8b5b))) (q (q (ReplayFast.packedGroup 6 0x1d843d683670542112c0c8863904b200544cc8529003e30a4686908522de04ba0c8c767105e1d843d6876510c21fac3ec87cd00b6114c0c88459114a3b7421a843d0c36102c00a82f3034e089411386451e7a418c2ff86010386099c5c984fd05d2203a22ccdb904be418c70444538eca1fac3ec8453114a36ca229cdc7138638ba225c6ad088b18e412c8de28543016c150813712e63fda150c767105e174c6ef8a53088a18e415044458ba61d943f589d907d3389c4528dc286cf0d9c31583e90daa26e21f4c7650fb2097c831889686cf19a44d942c98bd61862150cf49143904de02d899e81271a5c6fa405b863e016a046c5d307ca3fea02dc05b011a35c2034c00301320f4c0ed82da80b7016c0468137120e26fc2a683e9059238040348db504c2107c2ad8c7080d315344df890700d2034202dc31f0542016c0468ca106ce024c31b86dd025235441518d4e86cf06f469f83671b690a86046813701a2153448389bf059218dc6da868f194231c420e85d31e92087c70286590ad200441678d0a826f016c046831f1a7d0236150808d0127107c4df4069864e420484a809300d204da1ddcde51846189c6f34367920e18dc1939081223a1f2c349828681bb26fc06e806921290d8e12f849a85c323242208221032b0984464811f0ece147c3ae8a0f1cca08741b3887503aa3a148c9819500fd0a86419896d011a03444dc821f001626fc204875f0efa018c09e87650fd615347db8138811b0234445411f84be1e0a068c9bf2102425415086da811b125404640b58bd61c92046c05b1345021e6c386af1b09016e18f805b011a02d42e480d10c6e107c83586a3001e10cc0438dfd184e1b6408140d180b6023405a80d1020f001c37740d19b6a003c61381d70eca1f6483f84ff1c0102de16784cb0b4d023605a805b0c6e023417080b7063e32846ff830b1bfa107c8358405086609640038c2710120eec24b8e00816f016c04680b50c6e0c7c671800d04b204a46fe408d80b6041c24080b50b920edc0de811f088a001c05b80df004618dc20f906b06c6101404688090a86135c07e848701a102de18f80b708960d8c22c82211d3e11e2222c31f08a6111464b8cb50dba183c4cb4453863e18dc05b8453191a32d4008906b06c62fd42198cb70442040a229c25f20d60d8c219845303ae126c2748e3a88a7114c321845888a7346c0088c36820f016c05a8637063e041c006800708a6321c5ff825f0dba00448358cf1198a10cc2764107816a016c18f85c90902041c3b287cd088a321c65a81d920be32e2222c6370af611144fb843320d51116222873f1ba1041e02d831f016a120431b811f0a1a149c0838c8c8a4f097c2b0851f089706f40ec844b0022346a286c637023e340c083c41f20d605cc0088405011a041c14f44818616016a23ccc8d00222fd222ccd1d002230e2222cc97129637321f3c011184d0b7e0088c1c816f0c7c6da40b580b6172405b80b50d460b7c1afc0070a4d0b7e31b8017112241ac21987ef103611e444b40b5816e02d402d85c9076e06f431b82df000e0c2c20f906b080a10cc22280df0fde008c40d86b3112e201c4048e8b03b20eec8298e1a861718dc09442df8c6e04a436a40b580b602d408f863706bd02d602d80b70c2e12542e483b7037a18dc08f841f20d605cc202808d0a860a7c15f846901fa041c05a83e7075e1434287873f002200f416f830b0e8e028a222c8910022220a1afc41f20d610140d2c087053d041e8568445017902de02d85c90c6e041c05b835f083e41ac046828f086611641ad83a30fde003c043888f075e204c03786b30a261f1c10d80d91ea20abc0d28c3e86bf016c08380b7002e172431b841f20d60234147843308b20d6c1d1800f010e223c1d7806f079e144c10d83bd01b2204c15787c7034a3d4460240b780b6041c2e483b7037a18dc08f841f06c61014046854306be037c01184d71012034405b80fc86bf172402d86370d6e04a408386c706be001c2408c8b0d9700445f8448186c6097c2408e8b0ed21b2683189cb1c11120612f863720d610cc1b184810e7e1acc44b8e15028e386a240c637083e1014835843306c6206c1de83cf075e12ec1dd86b31c9639242408e4686bf107c31b906b080a150c1af80a508661d743b290310fa61fac1e783af09760eec35986cb0d9e32f2363c6c7000e34040088c1a8d8f18dc8358433025234046db8011205e306a083c05b0c6e047c20f906b080a0a7c043805b083e18dc202854320d610cc24a81730b920edc23481071372003435b875d0eca40c43e987eb079e1acc1d886cb0e7e3302083c05b0c6e1254094810719ae321467282a319cd1a6e12f906319c917c612f87eb13950dc6243829e80b70dc402d86c686e325b402dc3710be2016c1b1800b063e1b2202dc371063e17c402d800b0eca1f34671869b0c6e002c12c8dfd083a07ec43e8519184e3a4c48f85608ddf003c61345f180b6002c31b82590be2225a371c00f1851149e359800f185d0fbe7a48a1880b7016c363896d00b70fbc02d86e3063e002c3b287cd0a4e37f2371c05b043e0dc41f786370ba63d2418f86ef14da3f2437187eb109239e452646ef86c61b8e00586c98eca1f3434dc00f0d35016e1f786ef00b61b8c7e487cd0df60764364405b80161bec37a805a8ddf) (ReplayFast.packedGroup 6 0x3ac34384170e7e0136754853f0972128c209865b1e4e13ac1d385c1217a02ac7ae80d901e6019417f804d0045105e5fb8c4509aa105a075cbf31886135407542e9881611140ce8093015a016c16c82e88817024c21e8093088a0674056805b08160ba664f866305d21cfc653440b8126067405684070cc6102c21a85df0d3a1d6c2e989d91dd63262205c40b0bbe0cc4652444581261b2a21ec00d19090fee2eb848907f6009c258832e886b0eb420b440b882e1cec652419d812602b40ce8007193a0f7c205801f018e0ba2205c0ad00b6024c1338c9c880f016c0498c9e87bf321400387650f9a075c82f8ca8833b024c0ce8bf085d332ac6518c8b03b21d8c72f419d8126005464e40eb8b4a32ca049c0ad00b603ac0498007033a0ba41cd8c24833b024c00380eb015a0ba46118199897206740cc842709c50ba60758093052300340038bfc847712e40ce8427033107562eb8412838307dc1c540938ece206c04980eb015a016c0e082d905223bfc2608eb4838705bc61241c18eba1f4c056809301d60b640e181d70d2e08ec0e0863903aa007c39f82590547343472f8e0e83ab18e434b82591c1507060eb801f03820754261873f07f9075639f81d4847708ec6f186a10c6209620e1c0ad01d6024c16c875d0fa60a8c6168c231852076400f81c318020b3c12dc73f1861024e12d80ad02de024c17481d707be0fa41fb873f003e1d743e984c30c62075c12c83fd9b7e397c68043f7881e11ea1f4c7650f9a339482f8e0c87bf1a5c0eb87650f9a33a4187d05f1c350ba63ae87d3012603ac0de82a3185a18c4614906304b21622151ca0f1851096e02d80eb04b50a463ae82e9184a37c4179846f1bf1096e3b287cd184a075c0d48ce1056a37da049c25b015a05bc0494281a0a6181c3ec84c1105a129c28c90e6812703ac1d6805b0126016c612425b815a016c12d82678bc2174c0a583df09ba12c4148828109163fda12dc0eb0ba6276411dc5151bcd03ae056805b01d608ec12d839b00b602b4075823b04b6099c0058c6f09aa28b2133c0ad00b603ac11d825b0c721d9416c826684b718e4151843b061e002c0068c490022047c6618ce702d6096c676916319ca26d439f8ce8861f05bc15142df861e20a2151cce1001a1d943e682a31be2076482f8df68547003431c80111a12252c4218df4847703ac056805b05be08ec00582a307ce05c428c8ea887cf31a426a83d79b7e0b0e3578dbc854736cc16c82c31be20a8c6f9423b80b602b407582df04760e6e25c8ea90ac6128a11dc05b01d608ec170c763054108ee6d980111a12252c6fa873b04750b7e16f800d19ae338412f81710876146425384c11cc60efc20481d910fa339216fc16f1b66097c736875f05c207643f48df51be2229439d8df284b7132c167879c84771d7c3f488a51a3215ec39f8e3282df10ec2ac40eb802a03ac006800b015a31b466f84d5025d03ae00a80eb088a05ba112c63904b105be00a816e83ab36dc6868f411c1d07067f190631c15063e34d8cd682df1a84075c0ad00b60054075863922c604be2808de881d7174c4ec887d215e102400a8ddf0ece1d7c41787e901d600ac1f440eb873636c468389c90d56177419840ad815a03ac650411f847610b4178803f00dd03ae40380ad815a047c0038c27015a03ac02d8def002a378421d8127025e37f439f81d90022381405b8d0a825f10ec6fe8e0103b209a400881c107fa342a093c6390ba63d2454740eb815a047c0038c2700b6047c05680eb1bde049c0c78db4824f02b4075805b023e37bc09783ad03aa097c0b8816f04be10ec40c87851dfe020409386d104b5075621d8dc903b202dc0088d02825f016c08f80ad01d637bc09781d5031f097c0b885250a36063c0b7c7d90fd605bc596418f887620643c2882d1dfe3b7c82b808104a611dc278818f099e00445a841d5815a36d20b7c1a3040504be02d8def087604bc0b7825f080e1b4a0b7cdcd1b9209a40b782df1a0504be21d887d08120fcc414830f1c0103ae056811f000e309c00a8de0815b047c003812f03aa14a405686b701d6089444180eb00220b4639f8d12844b343c0088c2c82e310ec12f817083ab016c08f812f000e07541128011184908961db8df5224e342413490571d921fba0eac6b703a719d41798df882e339ac1fb81a310521f4c596412f823e26cc0038015110502b629480070016294c134843f0f0220a40b581711d0a1f4c436807f20a639dc33c847f03aa074c05686b705a21e1a08fc22519420f5c097805b044a047c39f8e01141e37f208fcdef0876047c4aa8db487af04bc02d82251bde10ec3ae913b0fa6047c1eb83e70c6236d42058dfd0da24152205c2591c790f9e205863910850f5e3ae87d322760f9c1eb8269148d0f9e3b3887508763914134867a87af0edc2b081c507ce0f5a205c43b154a047e12f8e9b023e049c51842df89360b7a1d6c63110850c3e134843b061d0896112880686cf175c1d642f38e7e37d2174c94b0d2e283c61a80111a2d0a866f889c31b65099e44e8df0844b016c0978191852a267a097c191025e32820c8c12f03220892113c25f0fb21fac3644225844a378400a86390eca154c61342258dae36d20c8c12f0322089431582591bf908966da869f1bf9064631585d10dd63782097c80700b6)) (q (ReplayFast.packedGroup 6 0xc3a170c5d313b236cc6fa82610ac2059a16fc5d30536276402d82671b6203fc6f382611dfa308a14dc093009a003c3b287d91b6a0a6c1d68e008543006c6f0429ba0fe075c61342819846071631c855681ff003c0264093809a0d7c02d81f901fe07143b3882f0ba6267c34880930d6e102443e818f045b387461685df0c32195c70941c5809a006c4d9418f9d8e28620b8c01b184505a600d8dde81ff125402d81f9009a03fc003814502ce14a400b801b001e286c60084c51cce048c6164167801e30920a2c00f1835049e0078bfc81ff016c0fc899f137218e407f86b70ece20bc049812322c6387207fc5d31e92184c50e40eb802e013205bc32701d6420204ac3270a960bf4811406582ce04ea026c05b037a0254005800d000e01946208c8517e2004400a880719421354026406580b601940fc8095000e003400580b7024e05140b4818f01fe071400a8199034503fe0a8825f087605c428c80ff1e2507166f181d91d3e13a410d8de5035310b483b418f84be016c2e98413031e068e4418c26833b30c47638c2c831f174c209801510fa401c204842707461514789830d1d1e10ec893873f143a37820b4c25f0402001c006800b02d231cc0ec90630d123a7c27487d90b3612940b686b718da0b2463d416989c6097c005887d002a1024636845d0876068c7ed414584be08046378c2502a2051415087d50fd2272c6f9803f85e210b401f806c828b174c20984e6824f08046708c4917fa005466f8127031e33943ec81d902da13a42eb8ce6824f174c0a2816d0be2339a05bc007001a002c0ce81c5024e08b40d481d9016e0c9c8408f131f1e095c2a2816906ea418c852818b0fb2007c3c28c230876020205bcc1b002200546808db108760f9c05b8db51b7e13141df873f1fc506a66db81a9185103ae78980eb1f1d08b62e98413045a18e419390811e923c4c7c7854506ea42942d7422d983636d4008801510fa34046d88409098a398a093c00b09c631a484080150022095c6368c530876049c63981d9077e1304262902318e1049e31c85d308263d2450c8126838b36cc6378c2503530c9c8408f131f1e15141ba90a4833b338466b8c4917fa18e4840905b0022005412b8ce71986337c21d819d19ca07640a380b719d21cfc676419d8ba605b47a487d90b52071207fc135061a1002075c5450dbd025602d806503f203ac0ce8ca3012a03fc64a409581d602540ce8ca5194619740e98ca6833b025402d806503f206740ec80ff0352147c07f8db9045a36f4357873f1b7d08b67f18dbb087e051a0d4cdf30c8636ca0cec0eb012a016c03281f9035237f42a59033044e36dc193819c844f382412f82e9097211820d4c0eb012a016c6f8806503f206f40d48db70d8a1cfc70583ef087e1442103c1d7185106a63b28226812b03ac02d806503f2025465188071942152c81183a7204632540d481d399521abc39f8caa835313040ec8ca704c213bc26f8c9d22460efa04ac1d30c5603ac02d806503f208b414d8259053602540d485e502f506a60ec83d704be185483187d90fa21f5440c87c70fd2081c1868a8f0a96408c2608eff03521abc82f8c7b1e2633b20d4cde90bce05ea04ac29b03b206f41418fe320c61f643e887d5105a1f1c3f4886f03520b841408207061a0b7c361905f0d7e0bbc04a81ff0d1e3c4c6714095a2460a245228a97012a2a6a177c5190a96439c70042819b6a36ec0ff82811b610b867f190630faa21bc3f487d10f8e07641eb8615040e0c3416f86af20be381463d865119d90b7e70d843f0cf50a6e6fe902309822ad40ff913b1bc508b6315822d04b2076428f89b8845b03ac44b41d381d6016c64f8df105c218ac12c419da0da12bc09c40eb875a03aa0cacdbd1b6a408c26f86af1b7d03ae11681d300b601940fc81bd01d60edc89181950a220fba0cac195194e32546528261044216547f3840910fa2fc20cacfe3032a0a6c4688dff1c26408c260819d1dfd0a6e6dd8db520460a0426081d71cc618fc60d4195853623440ca8e1285370a6c2ef8fe31b76174c327429b8b16234431440eb80b601940fc81bd01d6420484a829b050f0ddc14340eb845a03ac6538c9d192a3294130822113961f943e38f51002a2fc2075c1d3045a016c03281f91fc60b7c07582ef03fe0f046da42ef9bca448c6d885950c7e0eea075c0eb05de099c1e0c0150cb10bbe1338db481d737946d88deb01d60eec0088d0685bf26e446889a6845b016c03281f903a6212416f822d09dd0b7e2e8862b07820f7c7a48a3b037a09a416f83ef07ae0bbc7029023098217ba177c26905dd0fbe19390811f42425216fc51905be439a1efc5d10c560fba1e0c5d10c5608b4375812e85d339fc4e541d380b601940fc82e90a96408c26081d31b660e9e19382fd9f5a0bf20e9cc9f04be0e9c6ef83df1be622943f38e530782449c6fb86af03a50f7e6ef8c9f0e7637d4891819d07810e9e334801f102237cc6848df901d703ac7a042e980b6139a0cec81710de110433d40eb9c9e2292056cce91d8e33b2055cde71d8e37aa049c4391db901960568093033a019405583df000e1d9c40d84b9094613047e28ca2815702b416c840700ca001c0eb819d012602b433187650f9a174c4ec8c8920be32f2032c19d076e024c056805b037a111420582e90016) (ReplayFast.packedGroup 6 0x37c0e281ff05a2037c2ec82a303520b1c70e82df087e09a43b28e6f0fb21fac6a48acb012a36fa16fc01f1a250b4616382a303fe06a41f682670eca21cc70e8e1705a2383a167c1b9218606ea163c2c7059d0b4621f89fe859f007c3578d10858f06a416782a31cca28e2151c0df03fe179c150c5db1d65089e0e280de844b23247e1851e83ff037c0e28a9e82d70adc78a40df8352037c01b8c910352089406f8037044e007c0b58cff0ece10fc13488750cf505ae1f681ff0a1200dc0b5875f1d7635dc21f8a08844f06a406f8227006e007c67c42278352037c01b8d7b0352037c11282cf006e39946bb42258352037c39f80370b8d037e06f85eb153d037e55982250352089c0bd80de8483090404540df81be007c140cd150d62344206fc1a9044a037c55982278456038450781c19c361ac470f40e19c221ac470640df844a2a7c26f80df035206f41f681c10b9e089c16286e5066e0d04345838b0672005407085bf0b7230a2113ca9f07da08940e08ec109be06a41138ca3194a324464a82211b9d089e11381d70456190c12dcdbd045b1ac46e0422b90e235e2113cdb71ae6089c25141c189be204425182170a6e12c41d481c0844b052c54f41578d6a055a10ecc85087e33a20d4c021035101ee784840d070201ec80642078b960e820ebce190d6238520e2c4df200a1d9c41784df1d360fd4219840907163d1c1ed844c835327d426f88110946146474d843307160f6c1ca41a18bb611220ccc4b10955014e029836082a716ec0a9419589620ffa0c7c3c50761050e20e814282d3175c1b5410b8a92042a020c5130081016620a8058806f067c01b41678a5a3a6a0abc6af1b5d054e0a984b6828b03f429b84a10aee03a209bc0211ac1049e18a8a4e820f16cc0ab853701d103fe0028c0e81d7024c01b8832812700dc6b8408f811e3e3a01bc04d00b604dc0838037001a001c0b381270d0e003c6168075985e1abc12d4037826e03ac01b870301fe01d404981d9028a0f4c8458fd30f9a1f64430846b1ece069c82a90630c06180442886bb043a0b1c446822b0b561bc20a2c09303b201d4083804d028a104c2eb89970442003c6154145801e0fc472e409380ea041c049804d0dc6075c1f484130bae195c7044075820e04dc075807503b205141e982251b7a1cbc66b84b911d9051603a804d044a051203ac093009a01d46db40ff81fe124c0b440ff820e05a40ec822501fe306c7e987cd088e36e42eb8dbd0826417c66b4169820e04dc07580df0126013402d8df1001e30a40eb90490cc61f64705873f0545041e01b804d020e024c01b8dfd00b637bc09b80eb009a08946da800f184e16c41e9908b1fa6380470287cd08d63b1c7b3897e826f013400d8137032a05a402681a907ee104c2eb88db1bc904de0ca804d026e003400381a9024e00540cc4137809a006c0b482251b6103ae04980eb1a1a076402d8d09026e01340c78d01001e300400385b107a6343c0d082d0831f03ac026800f031d06a60078c22826f04dc0264195806e0a8402641698126013400d8de2806f01340078037000e220a01bc0370c7209640d440758c721b8c7e98552806f01341af81950126013402d822d0eca1d743ec8e53006e076432f8493132e397c11086b3038a13147e28815079e01d400782f1185501d663a8c7b18ee159c5094037832a016c0268093006e1d7472987650fb2006c6f184c51c9a382c0ca80df0126013439f800f040e0a8a01bc075174e2eac6f8849302ce00dc0b4422d9b6e36cc0ec801b1b62131406f87651f221f6421c82e107f9071600d8de88353024c44b418f831e30020cac04d002e22420c7c007038905c620486e8826f006c00b8d068127024c09b90950436420412b809501fe3f9c0d14137826e024c0628137009a016c0b885d304ce003c4ec801700b6024c0d490330952408c260818f045a003414081d7032a386c148c6811a1d0a063318c2c845b2ff467481d7032b098421c83be831f40cc2548195031d06a66708c251bee37d415a82611d2d06566118d07081e10820c7ccdf03fe33b43578cea82e3024c09b90230982013402d81710ba6003c4ec8db319ae306c6de8dbb03ae417c7da8e4c82e3024c09b8495032a36c209bc04d001e04dc6da8c270ba605c47008ec7151d05c61308fe7151e08842ef86191bfd04de026800f00b604dc003814502e230942c385d30bbe3b1c30c8c2d0ca630aa09bc281137204dc049804d001e006c00b85d3110606a40c788910d6e3e6421c822c835319b48428c6d043606a41794281809a003c14880ed0502013400782ef05be1adc24c83ad04590b7e026800f05bd0bbe026805b0e06338400b81671a12075c2638df922c60bbc77442f38442006c6f242ef84421adc7f38df904c20bca140c0ff184e338c0eb82811cb90b8639f8dba85bf006c611840f13d90a6e2a2818502690a0615a8e0281db26e46da409381da001c0068093009a041c16c812681db016c026829b001e0b7c13382810ba62764026800f01da198c3b286390aa630b2076c5d30c723d2402d8413009a003c6708df9184a0b843cd801701da3422170c6390aa50b7e026829b001e024c2e986391e921d943ec8017184e381468581d71cbd0a6e02d804d05360b7c17085d313b2104c331876519d21f340078c2d03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x14741c28409031e37f220cc63b089e107c094843306f6007482e902f0a3204f45058d0c882300043bd863b082208a428e83850812063c70644179bfa04a4638405d80021dec31d8ceb00ba104663c844f025210cc8178e0c80bb0264114805c830f30bc3598187184d103e1e58e58813f100c20f906b0972027c202440b8bd22152203c1dd05b502962e680a48807172c20943ff87122a7a1b8c43b1f3d0ba63d08f8b20e909de1ff82e903c337b43588de883bf05440ef4049809201ba086c135021a03a2025c54901763e54025859922e105ce12687770c09038e1ce80e31d9d04c631d841f089e04c42029071013e0b841b885a0826318ec20f844f0026100c202905d014e163c098817304ee0782201c63b083e113c009840520ba163c89944018a260faa1ffc01f05d2248c35c82e9003e13ea1fbc5d30f890e1600382291cb50ba6174838487cf007c4d142e9804232741f383f70bc60ba430c8de485d3004c61180070ba608841ff8de105b23b346f38265081e0ba21ffc6b71bd63b1c4db8de687fb1da47eb43f780420fdc6f285d71bd2015c28043f780420fdc6ef8de307ce3274110847d1bce37a4357873f1bd50fde01089b3063e37820cacecd0a8e065405043f1a0ea143c06a42db81320b6a1f3c0211b6235b41f88de107ce001c1fb43e787ce0fde0098c2287cf18e45108de31bd232741f38d6d003a341c23d82af1ec23aa473a85190a5d0fc601089b280bf1af402f40818ebe3aec8bc843f0a3202021d0c3a1199d0fbe2a68907026a167407443e983ba0b6a1f3c095063e07e21f2c439000e15621efcded0d6a37aa1eec01f082213321edc1dd20350f5e110864c87ab4424432902c879310e478443378bae0cda1e3d12d02890c562a183148357069c17a81aa878b18dc51043c38bd205ea005c00b001a31421e0c32b069618121dfcae715410eee1108f531c49037e06f862087533bec49143a787a619da1d2c5c10dee0f9423a43a18cea047c1c2c9a3003e35b2096c01f0709017e002813f013204b4506805e82e7113c0b98468872b15c42a7411f823e35da0efc4b903be39d21c2c63b07090a3e20c828e823f03244d183a10456025418f81f90c720e5434380ff199635e400780091922317c35780130022047c6bd8d6119f235d48b189b51ae50e864d1822b0cc60e5618f8d6e8337009c258819b094e150426682f3884e0f1a0cdc4db05e6066a1c5c549073d0b8625c83cd1d52027c29e844f05c10e162a48fa9230643bc234418f8ba6063a1bec5df0c41024e0498d6486eb002466843738b7616d42a74143931e14840a1840308d1034606e80d081033e1c040436b8a92054409a80fb1f290bce1f082aa819335dc0648d66856300142ac40c9876e0bcc4d1836b001e0a246b79123192209943438d79057e332c009828315160dcc33180c9128e0ac435f8a9a86e700441b5c36b13461a1c07f866286d70bcc6b743318bc60cc21b3c35101063e3a1b0c0050cc5077e3d0830103bd0d7e75d8e85102e20a417141bf837e0ce678f903083f741844c140898112026e20e837c811310744c781fb0286100c04d85a106ce0f9404484a2866f015c0a2431586b63202187cf4902890bf6236841107c2026c75442f39af21ac46be831f0d6635c2043c847010d0bbe25883d485c3463406090bd05cd0b7e04d84b302390b1e220903085831104134849a85470f4c78e423b88562b3210bc2650ab5081e21383a283ef0c6c10841579ad600dc6eb402b805620b40d4414b8d3211c20a2ca19151d007e00d801e809b013438041379f92227202ccd9b18c633544b88d6080a7200428b401f803e014c1e190ed153d01361c88750803f07dc02685db1d86007c02685db00b23bac2f58a2c80b301342ed8413003e055c6fa8ce11b6600540d48f771849013602680590786014c8768a3c80b3007c64f804d80b2013402980c780b62a7a026c04d00b2007c10b8d83028a052c063873f002a35fc6668d81182200140ed845e809b016401b804d00a62a7a026c059006e007c0a2804d006e08ea083c037153d016609b810702ae00846ce805387860f74876841b00b2014c1c583a50239055e00f8206820f041c1e190ed0042055a103c0211b21041e00f8206809b007c083801f00420132133c315138908ee71c86b11c69085e00f8d6f040f00846c88037020d053644c8ce080ab02ec02a87c4820f1ad46fd40df829a187a026c04d1b21007e00f85eb042e037c00a810701fe176c2e787131021041e063801f842e037c00f8107002a081c10ec21d000a00245f6421d97fa000c6244107842e007c06f823b020e330c00280151801041e10b823b01be005407f85db1d860fb406f821704ce08ec00a82a301fe041c018821d000a30ac6148c1717e230b44da8c06843b087466442a3837a0b1c15140ff81fe2ff40038cca81ff003407f421d990a33b46748cd5043a0e12103c65b018a12e475484a3017e03042699191072e3b2a083c01f2066152c811810709620b0426c83c9084e0bc410383b0842f0fb40fbca9f028b085c2f584df0296007c40884a30a6e1504258814507b60e2c0fb875106e60e4438042d19882002464242c78d5e30bc0028cea854700846ce42279852000c63941ff982e000c63141c58bb6104a0d4c7d90fd62b2a06fc22709de) (ReplayFast.packedGroup 6 0x449a030c84b185d00be13b802f02de0182019ce15204e386a017c03500c209dc040802f0dba28a2017c06104ee00d4040802f00e200cc04681d7013e1fd46fb822100ea012c0ef814c80eb0884127809705ca12e42d18df118de01d44474097857e05342a4863322ce101422b811908360b9c25087350a0e13ca046cdc11b7a36cc6dc871d0a920b940258633080a335c63484090b1900ce040803280eb102403a403383ae096c01981c080e300d40388a28805f00d46178c2518660b9402580710dba0afc1e5824f17da30ac114802e81030c7c04a9023018a37dc6128db30982338415a857d1be20eb41988df5006637ca030c06112463bec030c33700c200d404b8c271bfe02346da9081064e3ec412b80811c01025e13b8061012e1cfc0a240978d66126470d406180c21b74273407584420f5c3bf851c80c301844918efb00c300d413b80971f6201d403080a91c061cfc4ac40a981521adc31880bb0ba644b46fc89bf025210244a18c7a81771cfc70740a987a607743fa8e150e7e182470b40619b6a36e46d98907137e1cfc2198409083e36fc63487dd013208a4409877b00c1025e01a8277034602a404b80bb1bea0f1470540bb8066101a04bc4e7120e26fc219841f012d02a627380d101d9027e05d840a81370aa41a840898ba6066a017c02f0e3a29aa038c549025a0dec233810a806b00d402fc00717e2138c07f8277185e017c61288830736309a02fc3b70d66027c613405d85be0e7a01ac05d006a301c647827703f21a1455b8195013635140198d42806b017413b8071006a327c6548807194206f43578cab0bda1d7c3f480010f8e32a458a8b190cc6329c044817b194900d602f807100ba09dc3b38765105e218c3e687eb01de00d40c880a90d5e040c08481310bae00745098d0f1bea049c70f41319c4a0dc46fc41099be60dc470c410384420eec7a98e55071233ba054c7cd026202a40848e13075a040a084c5d705e23b341e783d91be9040e6f983b91c1102a608180a91caa39640d381091c12075417a41318f9a08847b386af1caa118c084c3ad05b233a2077c767105e309461789a106e21abc28c8c3318623aa42f683cb0c321d6c615405f80e2017402f8276811b380c13b80330d5e380439f8e0480bf017c26889a109cd017e3b381a3103603bc098862b0212175c216805705e20ed41e7850b058e017c42483b7011a0fac3528e5a821303bc0988767105e206c081808d0ba6042402b884900bf017c70041319be60a546ff41098eba3a141328a33042e0d94637410387a60e141ec8c6e81df1d843cc87650fd61f343b3882f103608847b389cb034e095c0e8808d0bc6174c00e81cf058a0b8c6f780ef1a1102366f882951bf901c602e8071011a040c36e8ca482071d7c3f482210eb63d4c34e86f5195902a610f859b18f20cc40d5408d84ee01c402e808d0261025e2cd8102806708847eb810901521f9401990a6811b1d943e687eb030e025c2f185d305fa1c940e1808d1ea63954677408d8402086c10f818f1466080c36e841f011a0ab4709420398ee161463a418f8dba121204bc1870eca1fac0e180971cb63f5c7a9818e812f1d9c431821b043e080c0d586dd083e01bc704809707a60fa20d5cc7718ea31cc2b381ab142631ea101c441058e40bc1e78e0905e231ca0e1c6dd1c29061e3b287eb0f9a08847b38fd71ea6061c72a818f0bc6174c17e872519dd063e70581951c21061e7068e1b075a388a098cc2f0262103c37a884a8263088436e8c2a80e301c4418408984421d6c1028203034e0bac159831105161fe2038c05d00e2022461340a98882099427b8fd6811309dc3b287cd0112380431980a90dba37fa054cf67028a458c6fe40898eca1fac1f6844104ca099c10b902f13963ba420b407184ee220c03886dd134d01c603887610f321d943f587cd0442272c7b381a71ea6095c0e881450bda00740e782c501de343c68a83ad1a1901c63b288730882099433d405d80ba34cc4458d3f1a8e09dc0fc863b180e323c1db831f05c202246a5813100e20afc6648d4318b60ad438e8099045223fc0548a6a80bb017413b8bf1030e327c4038ca119521d7442c8663194e2acc1d68ca30e7e06ac6554187900e328418f8ab280bb01740c382771836063c6da8db308761d9c8178035105e36dc6dd83710bc6174c7598dc0831f0a546d94187830e09dc3b3882f10c6070c01a8191045a10ec1b8902f031e18d41378a210e7e3842137c63514421abc707418f9c3e063c705422d9bea09bc39f822c84df18d46fc81ab108637c2116c6b11bf506ae1e983da83231d9c4178df71c3610ec1b8902f1c460eb4706403584ee1d943e683b70cea110416388c1051240bc2608eb5057e06442ac83cf1be233842f182b520be074401a90c1118625320c8c6631bed061e13b8767105e068c0c38def08760dc48178e071bfa063e31c8a20830f064413b405f9bea09bc70e405d80ba26e46da8dbd00be18dc116405f9b7a306c13b805f1b760654116405f888240bc5108db680bb063c13b8187076e0b841db8089063e04c43b2876100021f343d6877b00ba339c70a8c7500be395202ec765076e0c7c098863b00ba15bc3e68229144206aa0c7c6dd031e101e4d38dfe870b0f4c203418f84ee061c000877b082210643598c710452)) (q (ReplayFast.packedGroup 6 0x1abc6f58ced024b26ac092418f8eca06a408d4125802e344a023c033043a011c3b281a903822a7c2ba87650fd600043bd876710d620bc24a8ebf142618cc51481d7044607ec20683811e123ca403183f504ba160c382855d067a049418c40478066063c232876700021d94417886b0ef61fac0d481d50d722c0c6778f21142637ec70c822303f610342418063061a0fd4023813d827a146409c41d588ca381c7008f21142606ac6ff867f2255070e1e78b5c814300140018c50806b00d405041bb88720ce433341af8c5a1074107419b803e068a0ccc01f0751063e1968c7c819f1e54067405d8caa01720c3c01f1bd63b046f3417f9d7e2a7a095c12b20f904ee09d81330e9a0e520b7c219030e08520b5c399072e0ae4121894e82d305448088f1282cb0ae4548412b9ec63b3a094c1290d5e386c4ec8e0c825338744ec8e0e824f36ec1618ec71b7d046e0a28ec705d903d62c58db481d724bc0d440d99c26088c63b40b59a923b1c6a240a58146063404bc1831f1d023618b81b68067023401b80330826176c022c097006e007c0624033811a03ac022808d0bb605147638a1b014a02d400a82c90bd63bac07684e505da139c0d185050faa03641768033204e13e206cc01b10610296022808d1436176c0a28ec71e92447c31b80ed1fee006c204883105da00ac273409984be06a421f80f4805b176c216824701864414779802d03f901c608d8030808b023401b89a3011a176c0a28ec7008a2abc05280ed05da01fc2734045811a176c0a28ec700e20edc06c80ed002e026416e804505da1394273812718e237fc206904b07a6003c0d141278d6631e470a8d11081a131414e40d9811a176c0a28ec705da098403f84e70c6e05a410787411e92063c27281a307a624ac20340458c72176c107841b082a098c093822f031e0e8c7a2840101b20adc0d780451575049e2da831481e718dc32340d7802e054414d80d3001e0e8c06d40d3884e035a04ccbe1024e06ec16b8ef5014501fe2ed84390352206441683bd066a40b2038c3b7011a00dc0de80930bb603cc0a28ec7106201c4557816505da139406982c1034501c604683b701e606f401b8093028a176c763812900e20bb413484e700be0d7c03f80990346034c42e812a81a7023401b80930bb6051476382ed01a603b20b2c5db024e05bc0b58023047a0c5c0c6817f1f1d04ae8408ec7050d04a64df84150e8211a448340f3811a00dc04985db076e03cc5578129028a03b476380a522460bb42728261093604ac0d14129811a00dc04985db01e62abc02783b7037a17cc0b7830b075a0a240188283028a03b42ef81a322460bb413081a90c8220643f383bd1cf22b2c1e783d104361f540e38ef110de3b4c33c87b1153902960528724823710b419940f3811a00dc04985db02362f8407981ef10ba170c0a240f381e6023401b80930bb6051476381a305da04a4272411b811a00dc04985db023605140768ec705da04ae41880d3811a00dc04985db035220640f7814d08820ae41de83cf1e8a034c0f585c2823703cc04680370126176c0a28ec70236068c1768129858220c208dc1991b6d03ce0a2811b079e03cc094808d006e024c2ed83b71d8e177c30c80ed22460ef440c81a91bea384c63b878f194d046e04680370126176c08d862b061d046e046803701263d1425e84bb038e04a40b781270bb606f47b784310aa2122c08d812b0dfa189430e85cd0e3207d439e412b811a00dc04981c71e8a12f409484310916049c2ed837d03da04ac15c85c2825703cc094808d006e024c2ed8ec7038e1024076814d100e066a08dc08d006e024c079811b06de0ca2094c08d006e024c2ed8637061d046e1c782b9025103ce04680370126447c0a2408d8752071404640db8f42046c83a40c1879a100c06d408d875204ac0e180c10972023400b80f3072e0ba41ff408d875207541d481c302563aa40608519011a28a40b28575081a075a0b2ce73145104ae00781c28183100c25c83cd002e0b9400780f30182036e20f812b20d503061cb80c102ca0c0406d41c383860ea400f8eb509823aa428c8ab3145226540f041c3875206f40e18a9f0972007c85f802283870ea425c81c3023a2a7a0e1c3e3082a0eba079c4b901e642f476541bb845e07b40db41ab946a1ae471b41a79a02005c64a41718bb606a421c8819105a0fcc0b883bc83373284700802b1bdd06661138ac31c15065616285e503b60f4c1358fc4832337a47068e2108de30ba0c7c41b082a135c2b24187845e0c84051416f90fa3cbc29181f282d706dc0f68fbc829b176c0dd8f170436074474f41438bbe0e92044c01f01110236271808c8263000c16d412d8b7a08ea094c293024f07c40b5410b833e00ba084c019005d040e1c6855120d90346178842d02a201b41209076811b023460740938456034401788330125034600f80d11ad903be31985e50b9e03bc08e85c1082a0ab2077c4b107560ab2068c11f0b8e1cfc11540c5823e35b205dc01f028502a61e981dd0cf9027e2c9818a805f00bc1158277005e047c04bcd790d5e1cfc6bd408d8006317a040c37518c101d621d835480bf25b46384035a1da165c0cc402f8026017c01a8081005e2acc5f89033018a12a4642869d084201d2040c02f194200bc4034075803a322a038c433120e) (ReplayFast.packedGroup 6 0xcc0248c790012009411b862f12a206844ab8212804b007c0248de918f200246fb85db004a06ec70d4025809237dc63c8e15081a00242ed801b004a02540138d47095204fc0678001055e1dec7a18ef08093176c00d8033009208dc23981a1220a43e415e40498092007c029804b1bbe007c636801b012a34ec09f8de5081a00cc2ed8027096a0584031911f0a01018e00f8de51bce176c01981bd1bc61a640a58c9d001e005c6118117024a341c08086a71249012e00d8053012a176c0198027095212d42588161009631bc69e813f019e0abc36086bf145a3bc478b911f1e6e19944e8404b80a601242ed804b0036025431c8063081a00242ed827f0376000410d8d450ef639ea031c5db003600cc63b85810872447c63981bb043a003c16882690cdd014e00f89cf0092014a025cc750096384a029c5db145215d40e0804b801206ea024c5db003600cc31a80251d66012411b84730342441422182bd0d0602b2024c5db003619d402486af030d01262ed801b0c6a3afc0128095006628b430885810d5e04fc0048e170ebe10343be882b04a6018c277821b03424612012c01b0c6a176c0bf401b804a006c024831f01d900d62ed80348093009412d404787162ada01ec31f12c900962ed80250066006c01e8cef063e132201ec0330a6500e600f84c8805700b474040258036009401580f30751009601583a900be009408d402b8056006c00f803301e63a043308ffb079e00b40f081c11566092c0d4402d8962012c1e6841f06b645c42d080b3053d00ae00d8035153e3c842ba81c1004b00240c7401b803636cc00d80690056009401c801b005a36c201cc0c3048e10b402482f0805b006c64a803319ae176c0128db904b6049c134802d01ea36dc0bb8f1f029500b660d8005037500ae00d803319ae00ac00d8db1001e006c2ed8c1b000a069a015c25b003700940de801b0053030c123802d085a0bc405780488037006c6f98029002a176c0128033037a03d46f8800f193e28a4516814d04be3b1c2148df50506449c14486a7067500a600d8033184a338400285db00a628a200dc5db00560094019801b068e030c12382ff057a0d5c1d481450c562aa4338873f1436102407582ec803700ac00d8029002a077c1d44029880e0ea408d88310346409c3ea875f013200a483f401b80560ea400d81de8057176c01c802b004900c601e806a805701c407a801f008e37a46f186af1bd602ac763803103aa003c64e912300560c24813885f1f81011e038801f0066003c02381d5068e091c21682f10852022c037404780fe003c01384b101b2129c26080470d9a13bc0ca8128808f13040b88ec7008e32ac0caceff1cc620643f588611f823f1a0b8c4c11c3a329c26d8e630812115207ac01106b101c654f8539004e04f425880708073176c01c40ad86ae19aa023c6751d8e04a201cc039008e007c0564047807200940238005003e03d46f486af031e02aa07ac07f01ea04a47638e0b05e61d041ee40f580fe007c07a81711a1e005c653912306c505c60029143135504961ce8429059d03d60028ec70eba089407a8cab0eea0492023c01f185e308c03f86af033900e60128039037a00b201cc039004a2a7c0708f4b05e618f43a483dc807300cc0cb8039003e078201cc039153e01fc03081c103b61d9c826881b10c6065201cc00500c100960b88047007200546d88db318d200cc66b8009004a17640d3c1bb024d05c612d8047808e31bc012803319c200242ec818f1bea284c5164047808e005401c4047804a00e40f681a702e200cc66f80090bb2011a0d3c0250bb200cc0d38ceb19d21abc5098cec834f00940f581ed007200242ec81a7044a003c65341a79d8e002411281a683db31b42ec81ed02e231da0f6ca130b0107ae01281eb02e207820f5c5d903372a7c50981c0804b066c0128db918d236cc206803319ae002401c80151b62176c3338126804b009401c819b09ce00540efc5db023601fc50d41a7801e13ba012c039033600cc2ed8043004a31bc670800900a7014c7638a2c80a7063c6fa4025802a069c00a802503aa02b400485db044a014a0eac5db1bca385403f86af1c263b1c70b4053892a1c0c20680531bd2378c357842f0155014e111840d001206fc3b3800100a610dc417886b0ef60fd4325900d00c6157c24f82f90a6102b62ed803319be33ac03f86af0159069e2ed8c6d00fe31dc76385808337096c01c801503c215d451481d70336003c559419b88761e3a0cbc53319dd064620683d4831f176c561413d8b221bb207ac0050a69033e06784ac80e3135c33980fc805b182c038802c81b314e429f819709ae19ca05ac0a3062e1fc2023c225001e3272021c0431e5e094475140398072306c0cd85db006608746118061008e309c2e280350d9a309403f819c808f176c35b87650352067201cc5db006608740238cd704b600e4034c01f01d900e66348db10072049c01a81bb1b6500e607a8db51d8e36ec0dd8db30c6e458c6db80690072069a023c033043a011c0cc801f031d011e019821d044a011c0c7803500021d943b981a90322379c6748ca71c3637d43578e1d016a18642ef8e0b1356005c68740b598ee00043bd8767105e384c06c81fb081a145c031830d07ea04f405a4191843a00043b9875d075a3b1c27781290322))) (q (q (ReplayFast.packedGroup 6 0x1b42b6808e8123022c0a880d28063026c04580190082054409a80310122241a04dc0230a9a0ea2045c1510bb60594024808b025a023c2da85451e2604d419281810156035415b83170146026c046408f82a2023c1d180fd0f42044406d408f884e01b424881c68117176c0b281ef016a0c94789853b0a8a135c1d982070761010601180411f1e0c9c1d440418082023c0118151013a03c40c080fb01f203541d180cb084e08d41188ee300da022c1818f8d01fd027604780b7009101063d090750602027402081271e8a08e4174409d8f4241d418081511f1e04d418d8321014609c404e408f818e008c0a8800f002e023c071813501ba0dcc25e8ee481c7031c011808f023a0c6c0a880d3030a020c1d18ea505d10376011808f018e054409a85910a9d023e8408327011d033e2dd85731dc9031e06e80498752008e0a88023063e1524024836b1e2604d4007836d0782024475b40238972008a05fc0e302e5008e01180cf021d008e01190750572031a011d0750f420c040a8802306a241dc093848d026a039c251402382a2044c0118017017d008e08981510046007405f402382261e8400f802301ee128a089d03320ea0d4c0b485410a32086c3d081510026003c008803b022601b4204834502520e4c126801b1b220fd441787690dfe3e3c186820504b504a6195809e824f03c40a883510232020c3c58ecb0726264a035c06b1dda01b2092c15100da0a9483b411d82a23c4c7c785930a9e16ec2b5856d0f4201b4078803b1dc9033e83a87a106020ba4771834b06cd00c606781690baa00c40b5411b8d62366a08cc03b06a100c60ac8397071e0c5c15c80310365043e174815120ea1e841c7834b0e36043c04f40ab81563b2a08bc31f1b21036601384b101b2003c2538c930982229a086c86910c23d1c7a284090385027e09c809f0265042e0858da1087e368a085c4410876369207fc6e502890216042811f1ac503d62e086fd06fd03ce8bd84b902a60a62075c43902cd033e0b28168818f176c8818abd08260af205dc0bb003e327205dc4ef017600bc0e9831f003e448c06385cb00262fc420985fb190a0d0c65140c7805e176c89640c38bb63b3205dcc93015f006c01b8092815b132c15140ab86020c140dc400b9afa002c12c8e1080b7006c02d4099860e0c74191408785de128a034c5e90bca01a400d809880d302ac2f280870bca01a2055c5e90bca026604c85e50bd21acc3578daa813336b435b8da8812b3b8c06a4085810a022600c810a810b02146cd801f08a102166cc8d8f010a36442708663001a1a1c66a40859b361acc6c9831f01031ac46cf407f8bbe0fda037c06f006e0664016406f80360f9c016404982a20dac2a4810c805b006c0168093009200dc0f0404980de006c0168093006e01fc1d4801b012600dc04085d7009202ea040c25f0036024c2b0855b006e075c030857509d2428c0ec80e080ff01bc019801b005a024c03f85d704be006c0498037040206f415f8a29153e066c21d8a1306260a0c1448cef1c460ad4545407f84be00dc0eb8a29044213a421d8fe703b21654030863f01c101be016801b012600dc559402d805a01bc038c037075101be016801b134501a601b846480bb006c063402d805a041c00d85c6808f18cc02e402d808e00cc034802b005a172c147811c80d3006c077805b0036070413080c50ab615d2023c047009700dc00d873f0189011e023800f0066006c0348017009610b479884a905e2142c2eb80c500de0984019801b01fe08040388a31145206ec281407181120fac059827904360b2c070406f9c3630b41488ce880d3003c02585d7003603142ba819b067e0182025c2010c7a458c00d80c503ae038432e81c0808f17940bd800f0072075c32b8060807b0f4c2fa4039803608aa005c00b0101009621d881b105e15e477f401b8066006c0128038803700f42ed801b006606f455e9103057a43d41a5804b212500f6012803319d61acc0238025006600f46714047808e00cc0128cea808f176c0238ef10066441415e8025003600cc358817519dd011e02380690066009400d89650c723d244fe40698066006c11b821b004a339c0198ce119be3124674819119c9011e012801b0c6a00cc75f89fc804b006c0128047046a098a023c01b05ba01a40388047092a009400d825504c6106c204821b1e6e02140378d4680e331e4034c6b3008f006c16e804700d231fc012801b04aa098c20d840904363cdc0428d5500df1b6c1d44069804a006c63c827d04aa098c2048071043602146a34047808e01a400d80250baa18ec18740698036009431d8f4b006a2a7a023c0471bfa009418f80e0808f011c037801b004a31c412a8263035e102410d8dff22123f2443440478036009418f80690c760954131840904360214023406f80de01fa042c009104501fe012801b035e098c12a841b1e6e086c2048c7100121ac470386db104634fa037c02500de00d40e040718a920464250406f8036009431d85db006a05fa034c0350add018e55e91031c55014e2ed8aae804b006c02980250bb62abc1d44053804a139c00d80250bb6014c1d481451446286a029c02500a6176c1d481bb0235014e004805e804b006c0128235006606f42ed8ef10342440c84982bd21ea012e042852a809319d40cd40258036) (ReplayFast.packedGroup 6 0xc05086b1189d023e24786a8810b176c035407380d600241368085002608d400880190f16056404882b7012601cc2e6808f153d0246035823500122af40d985cb216a12fa042c00900320244042814500d6176c004806b01160d2400e83210e860d0409d409180120074004806b012242ec04280ab072e3b5483e82fb0042064c0a240ab8012004c0358091010a022c767812b06ba0d3c5f0815d0b96040c1d4409180d6021415b800901260ea2047c00900d609b4051827505aa073c1b7808e810b01ac00480850bb60d22042c00900d6004c16e801d01160e3c1c8808501e604aa042c00904ea02141b78210810b01ac0048391012609d40d680850b9a073c16a8a9e810b01ac004801d00260e3c1c88275010a00ee049803a810b172c0488215036204aa035c1090011019e03385d503ce178c06f8f7301ea404a034c5c10df9019e2ea806722423dcc1bf400989c2007c6c780090116364403480a700d61cfc3a285f680d71c548c2406980d2029a029c00f182d00266cd801f010a36640458d910872014c02780ab00d600242ac40ab8116364421c800f03fe1562029c6b11b3e014c63140a599aa0b646ca408b81160294053c11b1b3d0296052808b063e364a045c08b021102965088109033e25f4052406783ca178c03340a58f8a17b450c402b818200aa048c09102dd027e2e98142813b02bc373404b803e012a04dc01b1b2101660378058805b00b401b825a81330ea439284e680ff096c54f807f1451025e02d8198812b0a1403b81e32151024e13686390131024611981f6811f06b4108408b811e0c7c045408f8c76176c01d408b8c76176c1e34083863e367a016c01b005a359a036c1e3036d01a633a806b00d2324c21d8559001a024c2ed8aaf005101ae649839b19a901a608b8c93087601a42ed860d012501a66498d991d8e15fc0048767103620bc17140438026010a033d1210c3d01466ca83ad1b31010602480350bb63b340e2801f00320074891804119d230b46878005205e3e4c70585fb1c3901060288019008101462ed8ecd006a007c00c9123003a07146708c251a1200148178f931be217ec6fc40498bb6006c00f8d8f1d9a379c021801f0036004c6c74043838a176c00d801f0086363c66f8c231bd200143578deb00ae00742fd8de51a0e378c34c8f771fca1d74434810d0f2a1dd4254903702421b043244043838a006c02180290032010460d836119ad010e0e280350bb6006c5168df71b2233846128057003a17ec0028df31a1237c434c810107a61d940008861021a1e4c2fe84a90d7e0332020c0bb0872176c132816d10e619ea01fc0291b2100ee8968a9e8053366c04081c519aa366c00f8d8f0bb600ec6cc843900520ac460b40298052176c01384b1096a0cbc0e28d89003e363c1fd83e31b2e071c204842718c6010c11183d51b2900a66c48d9b003e363c2ed811b1b3e071401d8cd51b32198c0028009182e318c1ac80d90052365434c8d9680773b1c4ee4031985a382c6748d0f1c3a00140564023801a001c5fd401580de363a008c04100220d44065803b004600c406a801502323e3c2d680bd007e0e44024403f8062004406a811906a2054400a80cb008200ec7c785ad017a005c1e040318076010401f80110196008c83b856d01fa164c7c7803100a1008e01d801120ee008c1f8803f083e0dca028c2970e5100fe01d80411e260d2c0b4403b802200ec01f871506cd00fe00880cb0076151401883a3021d00ee0a88135002a004401d87a10602049a01dc0110196167c1d140158022032c83b835120ea03541f88573023203f40c28181017a0e747654011808200441c780151e260c940b440158046010410d80150a3200fc2c98f8f061a00ec204854503563a841df403b802200fc2da85b7006205441c8806d1dc60354024803b2159012600780171d9500fe0a8803f0b7616f42b5856d0f4201b401d81511dca005c856403f802a00c40208011071e0e4c126808b064a3e3c0c180d0802b00c40208011071e0e4c126839102a2108c823806d014e00ec04a4011808205440248011013e0d3419583ef007e019c2048049004600c408481510022027c1a68041065602bc649830d0282086c6c880690a3204d4074859d01a201ac05f82a7002a01440858e6901d900fe041804900620544008809f069a010409290ad007e0932041c049006204240a88011013e0d34020832b015e0c3410d85b701d214642a68d9100d21024036812509223dc412640699d423622008c0490022020c034871b011d01a60188049008201a401882bb0121022e020802301150246041808f81e20352045c54f02d1020e02081511f1e04d41a68715065501a61ce80d10499012600b804906a6003c018804102a201a47c783c10536034c1d182e880d3003c0a88083019e01a2041c18502a2020c06980fc80a318c40284083806201241a984bb05d101a6041806c80a301a434a4049802e003c018804102a202fc124842d20ea01040a8806d01660e8c041829b06563e3a018c04102a2022c00780311e2604d40c1817d01ae0f02018c0310a8a0122018c023006214ec1d4403180a241dc045808f0162024401880230a9e03f41f882b7031a025c18b40518116023c0588031001e008c2b685db00a2153c0b291050149023e045800f02a2)) (q (ReplayFast.packedGroup 6 0x344fa400f800227d2006c009020e171a005c31f153e002600480ef000d00260008009033e006c014809a8013003c00580011b36008c0028009182e35846c48d97007a088444c80a48017001402580388003006400881cb002600340058001005e004408280250e3606ca006c013001600040038047003a004409e800d02b61cfc2aa86e1094d00460178013038a002c0038001005e1d2c00881e5097e0c5c778871b00010046000802f001a002c00385e9039e09cc008871b057a0c0c37284f50d1a058c75f81b10f15004678b802e801b002c00380010bd20044009800d094600640178017002a1d2c00f80250dca0da478b402585a604144e6400d8032003424e82cd005d005e1cc8243002d007e01781e503c612fc18b801782aa1e2a00ac5d503ce17e40a4400d80160a34003801d0e7e001400c874b03160fe2000c019000e17a401782a1000a0034000825a801b008c0eb4001805e176c209800d03a2004c10e85750016001c01785db1e4200043af877b0fd220ac5598223012201ec612400d8046001485482511e2d002e54f81090186001e0068027000e067c0848117000e007c00680170046067c0848d97044236640058c93001e005c0068007033e04246cc83e5182d002e1fe8024800f002c00b8023000a03240038015004e0c7c01640078016005c00280c90baa009c00685df0e4a001c00c802a800f002c00b8005019217540138f490bbe1c940038023005a079c46690fb03d201dc1bb808c805b0034015c0291b21009e0118005004e18f402e800b0046042487d8f4b00cd009e0058023000a2a7c1e6813d013e0b9c07e83e1038e042402e401f801a002c01180051b1200ec084400d800a007c037802c800f005c0028027023e018c0068d9b00b6002c00b800d000e318c2e98d99004e00146c480231b2e0f2441384130f8e0162003c017001a002c0028d891b32009c08f8d9b0066174c015800f1b22305c21c8007037d009e006801b033e00a46cd8d91006a0202006c1090016008c2fd800c802f005c004800b0046007c08485d521f601341ef40178012002c2fd8108801b04240f385d50bc6019c03681b505ee037c00680690d51003606f808f0c45002e00580090016001400f8de9021201244e7400b802e003401b8017006200bc006800b0046001454f85ed0bb604f401385cf096218f417381c7079e008c0708ab300ca075a01bc00500860422018c019002f00dc00b80310d62367c0028060806f005c0118d97001a005c00580310066047c6ca83a700a500ce08f8c9304ca1ac46cf831f1926008c6c880250ed2272c6cb40319b36005e037800a801b002c03580050212070400980408017001400580c9001a006c0028d89000a010c12d400d800a36ea005c073033e04240228005002e002c0188c93010200140198cd3001a0c7c3318d9080671bd41cd8d9080631ac40578005193602740188441028d005e6c6803700a1002e0028017001e1ac40058033006e337468287f31841002e01180051b163054054800a80e700146db406b80de3662032c26502ed018e0de803700b901463588dda808b00146de40318036008c002815680470014018802300b900e6037825a8063022401880390212175c0318051004e12d425885ed0bf604f407e8425038e0f3c2098a130046116c122823f070e0114260860b043a3c72031c013006101460118a9e8073007c6f48023139d00c60118031014d00a600280291ac100c601c8023803e18ac2eb80310046031475f85c68047175c0188109063e104c01b8d9b1b22008c2448027010e0aac26d89dc804700dc6cd8023182e002466a82b50cc639740ee805080630014018801b00c30c7c01f40318bae104c315800503120f0c0a4801d0026010c018804880bb096c03780a680b71ac40054055800a096a027c1651daa12fc046404d93b2019a022c04d0dc900ee2fd801580ce43ea005c0831b210026002801f002a36c2002c00b0d6200ec0018009006e001400f8de90cc6070431a812304b20382005c00b0006002401b801f1bda388c01d8003001200dc00286630ece22640e08025043609ec559400b8016000a01dc00300120034005c0330a66000c004803719dd0026001801b008a08aa002c00b0006002401980048013002c07780090017000c00580371451002e001801b1add002602e8002800b0014004809700050026001805b03c10016001801b023e0014004800b001a18ec001805b07da080403f81371c19002e02780030c76016c1f6801b04021ac403f800a8013000c00d811f000a003431d805b07da08041d4807f038215d41cf805501c2283c20f844f034a2aca002c00300360e8401b81968007002403580850076018400181e503720bdc85b81cd0416173a001c06b00760184119800900260014136808500e6018c05c801d0042022c04981150142028c13a82bd0372072c1bc806502be0a040018289224602ac0568c9d00fa308a056cf9101ca2adc09f85748157332466f8cef19d203ac670403b810a01ac0028009002601cc0318021011602ac104803b02f228b4277821d0ebe1d744158e5305c604ba01dc009015608340358085007502ae0428073089201aa050c06b001218d40a7893a81233cac19a813080c302140358009036e0724108400580320022001c061000a) (q (ReplayFast.packedGroup 3 0x4c0028e2b028a0ea43a18382800b00040848011000200640a28005075100360098019001a04242ed800f800220c40a283a90bda015c000800303460054007807500bd005e0278108802b000404c401182f20512007c001080d002e000800a801b0084003400b801600040a2400b8e860ea2001c001001a002c0388002801b00040058003003635c40058003003620ca005c00101d9002600084e0800f000450d40058212176c02b8ec70e8606f400180790212176c25f8285012a0e740464001800e001400080af00a9001e0378001800e003c0008d9b0d621cfc6cf4005800200140058009003600fa004c0090002) (ReplayFast.packedGroup 1 0x201bc00140018012042400080210026006400385db001e002c00b4001800204242ed800d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31245 : (runProg 6 (evenMask 217) (s31245,get4 s31245 0) p31245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h5 h9 h25 h50 h57 h67 h89 h98 h122 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have good : Claims4 f s31245 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3595,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1042,Z5247,Z1042,Z1042⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6768 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7714 u25 25) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3831,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1196,Z5491,Z1196,Z1196⟩,⟨(R u112 Z2058 112),(R Z7024 u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u127 Z2818 127)⟩,⟨⟨Z567,Z4839,Z567,Z567⟩,⟨(R u96 Z1451 96),Z6086,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R (R Z7332 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z763,Z5071,Z763,Z763⟩,⟨(R u32 Z1631 32),(R (R Z6406 u25 25) u89 89),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2402 48),Z7542,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3384⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3656,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1102,Z5271,Z1102,Z1102⟩,⟨Z1959,Z6828,Z1959,Z1959⟩,⟨Z2677,(R (R (R Z7730 u25 25) u89 89) u122 122),Z2677,Z2677⟩⟩,⟨⟨Z366,Z3876,Z366,Z366⟩,⟨(R u96 Z1236 96),Z5603,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7121 u25 25) u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2866⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨Z1506,Z6146,Z1506,Z1506⟩,⟨Z2308,(R Z7389 u122 122),Z2308,Z2308⟩,Z3165⟩,⟨⟨Z894,Z5116,Z894,Z894⟩,⟨(R u96 Z1655 96),Z6486,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2456 48),Z7597,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3719,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1137,Z5317,Z1137,Z1137⟩,⟨Z1996,(R (R Z6890 u25 25) u89 89),Z1996,Z1996⟩,⟨Z2748,Z7825,Z2748,Z2748⟩⟩,⟨⟨Z459,Z4757,Z459,Z459⟩,⟨(R (R Z1358 u89 89) u122 122),Z5879,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨Z2189,(R Z7170 u122 122),Z2189,Z2189⟩,(R u57 Z2953 57)⟩,⟨⟨Z677,Z4953,Z677,Z677⟩,⟨(R u32 Z1531 32),Z6226,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2334,(R (R Z7438 u25 25) u89 89),Z2334,Z2334⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5157,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6590 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z7642 u25 25) u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3464⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3799,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1161,Z5436,Z1161,Z1161⟩,⟨Z2024,Z6958,Z2024,Z2024⟩,Z2776⟩,⟨⟨Z518,Z4791,Z518,Z518⟩,⟨Z1411,Z6002,Z1411,Z1411⟩,⟨Z2231,(R (R Z7240 u25 25) u89 89),Z2231,Z2231⟩,(R u127 Z3044 127)⟩,⟨⟨Z719,Z5031,Z719,Z719⟩,⟨(R u32 Z1574 32),Z6298,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R (R Z7490 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3323⟩,⟨⟨Z1015,Z5209,Z1015,Z1015⟩,⟨(R u98 Z1856 98),(R Z6678 u122 122),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2604 113),(R (R Z7698 u25 25) u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,Z5253,Z1070,Z1070⟩,⟨Z1924,Z6786,Z1924,Z1924⟩,⟨Z2661,(R (R Z7718 u25 25) u89 89),Z2661,Z2661⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1200,Z5506,Z1200,Z1200⟩,⟨(R u112 Z2067 112),Z7049,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2823⟩,⟨⟨Z588,Z4859,Z588,Z588⟩,⟨(R u96 Z1458 96),Z6102,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R (R Z7345 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u57 Z3124 57)⟩,⟨⟨Z774,Z5083,Z774,Z774⟩,⟨(R u32 Z1638 32),Z6430,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),(R (R Z7567 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3393⟩⟩,⟨⟨⟨Z153,Z3663,Z153,Z153⟩,⟨Z1114,Z5280,Z1114,Z1114⟩,⟨Z1966,(R (R Z6833 u25 25) u89 89),Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z7788 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z377,Z3881,Z377,Z377⟩,⟨(R u96 Z1244 96),Z5681,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R (R (R Z7125 u25 25) u89 89) u122 122),Z2136,Z2136⟩,(R Z2890 u128 128)⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4923,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R Z1513 u89 89),Z6162,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2313,Z7402,Z2313,Z2313⟩,Z3180⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5138,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u98 Z1752 98),(R (R Z6502 u25 25) u89 89),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u48 Z2462 48),(R Z7615 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3439⟩⟩,⟨⟨⟨Z186,Z3741,Z186,Z186⟩,⟨Z1141,Z5353,Z1141,Z1141⟩,⟨Z2004,(R (R Z6906 u25 25) u89 89),Z2004,Z2004⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7846 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z473,Z4763,Z473,Z473⟩,⟨Z1370,Z5907,Z1370,Z1370⟩,⟨Z2206,(R (R Z7191 u25 25) u89 89),Z2206,Z2206⟩,Z2962⟩,⟨⟨Z692,Z4974,Z692,Z692⟩,⟨(R u32 Z1535 32),Z6246,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R (R Z7442 u25 25) u89 89),Z2339,Z2339⟩,(R u127 Z3254 127)⟩,⟨⟨(R u67 Z968 67),Z5178,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u67 Z1800 67),Z6606,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2506 113),Z7667,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩⟩,⟨⟨⟨Z293,Z3816,Z293,Z293⟩,⟨Z1167,Z5440,Z1167,Z1167⟩,⟨Z2028,(R (R Z6971 u25 25) u89 89),Z2028,Z2028⟩,Z2781⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4802,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z6022,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2238,(R (R Z7244 u25 25) u89 89),Z2238,Z2238⟩,Z3054⟩,⟨⟨Z724,Z5059,Z724,Z724⟩,⟨(R u32 Z1580 32),Z6318,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),Z7505,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3328⟩,⟨⟨Z1024,Z5216,Z1024,Z1024⟩,⟨(R u98 Z1860 98),(R Z6706 u122 122),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2614 113),(R (R (R Z7702 u25 25) u89 89) u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3620,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R (R Z1089 u69 69) u81 81),Z5260,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1948,Z6798,Z1948,Z1948⟩,⟨Z2667,(R (R Z7722 u25 25) u89 89),Z2667,Z2667⟩⟩,⟨⟨(R u67 Z344 67),Z3861,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1215 32),Z5543,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u127 Z2831 127)⟩,⟨⟨Z595,Z4878,Z595,Z595⟩,⟨Z1480,Z6118,Z1480,Z1480⟩,⟨(R u112 Z2285 112),(R (R (R Z7350 u25 25) u89 89) u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3141⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5094,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),(R (R Z6450 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7580 u25 25) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3399⟩⟩,⟨⟨⟨Z159,Z3675,Z159,Z159⟩,⟨Z1124,Z5289,Z1124,Z1124⟩,⟨Z1974,(R (R Z6837 u25 25) u89 89),Z1974,Z1974⟩,⟨(R u113 Z2718 113),(R Z7805 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z382,Z4737,Z382,Z382⟩,⟨Z1324,Z5720,Z1324,Z1324⟩,⟨(R u98 Z2164 98),(R Z7149 u122 122),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u57 (R u49 Z2898 49) 57)⟩,⟨⟨Z654,Z4929,Z654,Z654⟩,⟨(R Z1517 u89 89),Z6175,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2318,(R (R Z7412 u25 25) u89 89),Z2318,Z2318⟩,Z3193⟩,⟨⟨Z927,Z5142,Z927,Z927⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6514 u25 25) u89 89),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u48 Z2471 48),(R (R Z7634 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3452⟩⟩,⟨⟨⟨Z258,Z3760,Z258,Z258⟩,⟨Z1145,Z5418,Z1145,Z1145⟩,⟨Z2010,Z6916,Z2010,Z2010⟩,Z2764⟩,⟨⟨Z498,Z4773,Z498,Z498⟩,⟨(R Z1383 u25 25),Z5958,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2214,Z7214,Z2214,Z2214⟩,(R u57 Z3015 57)⟩,⟨⟨Z702,Z4992,Z702,Z702⟩,⟨(R u96 Z1549 96),Z6267,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,Z7469,Z2343,Z2343⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z989,Z5190,Z989,Z989⟩,⟨Z1825,Z6626,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z7671,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3823,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1178,Z5460,Z1178,Z1178⟩,⟨(R u48 Z2035 48),(R (R Z6985 u25 25) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2785⟩,⟨⟨(R u67 Z543 67),Z4808,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z6038,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z7273,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3075⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨(R u96 Z1603 96),(R Z6338 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2378 112),(R (R Z7515 u25 25) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3339⟩,⟨⟨Z1030,Z5225,Z1030,Z1030⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6737 u25 25) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2626,(R (R Z7706 u25 25) u89 89),Z2626,Z2626⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3649,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1094 u69 69) u81 81),Z5264,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1954,Z6811,Z1954,Z1954⟩,⟨Z2673,(R (R Z7726 u25 25) u89 89),Z2673,Z2673⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨(R u32 Z1221 32),Z5562,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u57 Z2095 57),Z7114,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2841⟩,⟨⟨Z614,Z4906,Z614,Z614⟩,⟨(R Z1489 u25 25),(R (R Z6127 u25 25) u89 89),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2295,Z7372,Z2295,Z2295⟩,(R Z3156 u121 121)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5104,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z6466,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),(R (R Z7584 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3427⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3703,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1129,Z5303,Z1129,Z1129⟩,⟨Z1989,Z6864,Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z7817,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z400,Z4746,Z400,Z400⟩,⟨Z1350,Z5743,Z1350,Z1350⟩,⟨(R u98 Z2171 98),(R Z7155 u122 122),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u57 (R u49 Z2910 49) 57)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4940,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),(R (R Z6190 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,(R Z7431 u122 122),Z2329,Z2329⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5146,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1770,(R (R Z6530 u25 25) u89 89),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R (R Z7638 u25 25) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3458⟩⟩,⟨⟨⟨Z265,Z3764,Z265,Z265⟩,⟨Z1151,Z5432,Z1151,Z1151⟩,⟨Z2018,Z6934,Z2018,Z2018⟩,Z2771⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4778,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R Z1407 u89 89),Z5978,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2226,Z7231,Z2226,Z2226⟩,Z3034⟩,⟨⟨Z714,Z5007,Z714,Z714⟩,⟨(R u96 Z1559 96),(R Z6282 u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R Z7476 u122 122),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z993,Z5200,Z993,Z993⟩,⟨(R Z1844 u34 34),Z6650,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2555 113),(R Z7682 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩⟩,⟨⟨⟨Z309,Z3827,Z309,Z309⟩,⟨Z1188,Z5469,Z1188,Z1188⟩,⟨(R u48 Z2045 48),(R (R (R Z6989 u25 25) u89 89) u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨(R u67 Z555 67),Z4816,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1444 96),(R (R Z6058 u25 25) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R (R Z7309 u25 25) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3087⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨(R u127 (R u96 Z1608 96) 127),(R (R Z6358 u25 25) u89 89),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2388 112),(R (R (R Z7519 u25 25) u89 89) u122 122),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3359⟩,⟨⟨Z1038,Z5236,Z1038,Z1038⟩,⟨Z1899,Z6746,Z1899,Z1899⟩,⟨Z2647,(R (R Z7710 u25 25) u89 89),Z2647,Z2647⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5248,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6772,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7715 u25 25) u89 89) u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u67 Z331 67),Z3832,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1197,Z5492,Z1197,Z1197⟩,⟨(R u112 Z2061 112),(R Z7034 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2820⟩,⟨⟨Z568,Z4840,Z568,Z568⟩,⟨(R u96 Z1452 96),(R Z6090 u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),Z7336,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3105⟩,⟨⟨Z764,Z5075,Z764,Z764⟩,⟨(R u32 Z1632 32),Z6414,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),Z7544,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3385⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3658,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z1960,(R (R Z6830 u25 25) u89 89),Z1960,Z1960⟩,⟨Z2678,(R (R (R Z7731 u25 25) u89 89) u122 122),Z2678,Z2678⟩⟩,⟨⟨Z372,Z3877,Z372,Z372⟩,⟨(R u96 Z1238 96),Z5628,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7122 u25 25) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z2867⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨Z1507,Z6150,Z1507,Z1507⟩,⟨Z2309,(R Z7395 u122 122),Z2309,Z2309⟩,Z3166⟩,⟨⟨Z895,Z5127,Z895,Z895⟩,⟨(R (R u96 Z1658 96) u128 128),Z6490,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2458 48),Z7601,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3724,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1138,Z5325,Z1138,Z1138⟩,⟨Z1997,Z6893,Z1997,Z1997⟩,⟨Z2749,(R Z7827 u122 122),Z2749,Z2749⟩⟩,⟨⟨Z470,Z4758,Z470,Z470⟩,⟨(R Z1359 u122 122),Z5883,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2203,(R (R Z7177 u25 25) u89 89),Z2203,Z2203⟩,(R u57 Z2956 57)⟩,⟨⟨Z678,Z4957,Z678,Z678⟩,⟨(R u32 Z1532 32),Z6230,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,(R (R Z7439 u25 25) u89 89),Z2335,Z2335⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5160,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z6594,Z1796,Z1796⟩,⟨(R u112 Z2483 112),Z7656,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3465⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3800,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1162,Z5437,Z1162,Z1162⟩,⟨Z2025,(R (R Z6960 u25 25) u89 89),Z2025,Z2025⟩,Z2777⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨(R Z1412 u89 89),Z6006,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2234,(R (R Z7241 u25 25) u89 89),Z2234,Z2234⟩,Z3045⟩,⟨⟨Z720,Z5042,Z720,Z720⟩,⟨(R u32 Z1575 32),(R (R Z6306 u25 25) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),Z7492,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3325⟩,⟨⟨Z1016,Z5211,Z1016,Z1016⟩,⟨(R u98 Z1857 98),Z6682,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2605 113),(R (R Z7699 u25 25) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,Z5255,Z1072,Z1072⟩,⟨Z1932,(R Z6790 u122 122),Z1932,Z1932⟩,⟨Z2664,(R (R Z7719 u25 25) u89 89),Z2664,Z2664⟩⟩,⟨⟨Z335,Z3858,Z335,Z335⟩,⟨(R u32 Z1206 32),Z5513,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),(R (R Z7057 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u127 Z2827 127)⟩,⟨⟨Z590,Z4860,Z590,Z590⟩,⟨Z1463,Z6106,Z1463,Z1463⟩,⟨(R u112 Z2279 112),(R (R Z7346 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u127 Z3133 127)⟩,⟨⟨Z775,Z5089,Z775,Z775⟩,⟨(R u32 Z1640 32),Z6434,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2410 48),Z7573,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3394⟩⟩,⟨⟨⟨Z154,Z3665,Z154,Z154⟩,⟨Z1119,Z5286,Z1119,Z1119⟩,⟨(R u98 Z1968 98),(R (R Z6834 u25 25) u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2712 113),(R Z7800 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z378,Z4733,Z378,Z378⟩,⟨(R u96 Z1245 96),Z5693,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,(R (R Z7126 u25 25) u89 89),Z2146,Z2146⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4924,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1514 u89 89),Z6166,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2314,Z7404,Z2314,Z2314⟩,Z3181⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5139,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u98 Z1755 98),(R (R Z6503 u25 25) u89 89),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u48 Z2465 48),Z7616,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3445⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,⟨Z1142,Z5357,Z1142,Z1142⟩,⟨Z2006,Z6909,Z2006,Z2006⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7849 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨Z1377,(R Z5943 u122 122),Z1377,Z1377⟩,⟨Z2209,(R (R Z7204 u25 25) u89 89),Z2209,Z2209⟩,Z2965⟩,⟨⟨Z694,Z4979,Z694,Z694⟩,⟨(R u96 Z1546 96),(R (R Z6250 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,(R (R Z7443 u25 25) u89 89),Z2340,Z2340⟩,(R u127 Z3255 127)⟩,⟨⟨(R u67 Z970 67),Z5183,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u67 Z1801 67),Z6614,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2507 113),Z7668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3817,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1173,Z5441,Z1173,Z1173⟩,⟨Z2029,Z6975,Z2029,Z2029⟩,Z2782⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4803,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z6030,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2240,(R (R (R Z7245 u25 25) u89 89) u122 122),Z2240,Z2240⟩,Z3055⟩,⟨⟨Z735,Z5060,Z735,Z735⟩,⟨(R u96 Z1600 96),Z6319,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2375 112),Z7507,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3333⟩,⟨⟨Z1027,Z5217,Z1027,Z1027⟩,⟨Z1869,Z6710,Z1869,Z1869⟩,⟨(R u113 Z2615 113),(R (R Z7703 u25 25) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3642,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R Z1090 u81 81),Z5261,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1950 u34 34),Z6799,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2670,(R (R Z7723 u25 25) u89 89),Z2670,Z2670⟩⟩,⟨⟨Z346,Z3862,Z346,Z346⟩,⟨(R u32 Z1216 32),Z5548,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),(R (R Z7096 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u127 Z2833 127)⟩,⟨⟨Z606,Z4880,Z606,Z606⟩,⟨Z1482,Z6122,Z1482,Z1482⟩,⟨(R u112 Z2286 112),(R (R Z7351 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u127 Z3145 127)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5097,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),(R (R Z6451 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2431 112),(R (R Z7581 u25 25) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3412⟩⟩,⟨⟨⟨Z160,Z3677,Z160,Z160⟩,⟨Z1126,Z5290,Z1126,Z1126⟩,⟨Z1977,(R (R Z6838 u25 25) u89 89),Z1977,Z1977⟩,⟨(R u113 Z2719 113),Z7810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,Z4742,Z383,Z383⟩,⟨Z1325,Z5727,Z1325,Z1325⟩,⟨Z2166,Z7150,Z2166,Z2166⟩,(R u57 (R u49 Z2901 49) 57)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4931,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1518 u89 89),Z6178,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2326,(R (R Z7423 u25 25) u89 89),Z2326,Z2326⟩,Z3194⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5143,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z6518 u25 25) u89 89),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u112 Z2472 112),(R (R Z7635 u25 25) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3454⟩⟩,⟨⟨⟨Z261,Z3761,Z261,Z261⟩,⟨Z1146,Z5422,Z1146,Z1146⟩,⟨Z2014,(R (R Z6921 u25 25) u89 89),Z2014,Z2014⟩,Z2768⟩,⟨⟨Z501,Z4774,Z501,Z501⟩,⟨Z1395,Z5962,Z1395,Z1395⟩,⟨Z2217,Z7215,Z2217,Z2217⟩,(R u127 Z3030 127)⟩,⟨⟨Z704,Z4994,Z704,Z704⟩,⟨(R u96 Z1556 96),Z6270,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z7470,Z2344,Z2344⟩,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨Z990,Z5196,Z990,Z990⟩,⟨Z1828,Z6634,Z1828,Z1828⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7672,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3500⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3824,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1181,Z5464,Z1181,Z1181⟩,⟨(R u48 Z2038 48),(R (R Z6986 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2786⟩,⟨⟨Z544,Z4809,Z544,Z544⟩,⟨(R u32 Z1431 32),Z6046,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z7275 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3077⟩,⟨⟨Z739,Z5064,Z739,Z739⟩,⟨(R u127 (R u96 Z1605 96) 127),Z6342,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2385 112),(R (R Z7516 u25 25) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3351⟩,⟨⟨Z1031,Z5227,Z1031,Z1031⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6740,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2628,(R (R Z7707 u25 25) u89 89),Z2628,Z2628⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3651,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1095,Z5265,Z1095,Z1095⟩,⟨(R u98 Z1955 98),(R (R Z6818 u25 25) u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2674,(R (R (R Z7727 u25 25) u89 89) u122 122),Z2674,Z2674⟩⟩,⟨⟨Z356,Z3868,Z356,Z356⟩,⟨(R u96 Z1229 96),Z5563,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z7117,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2861⟩,⟨⟨Z616,Z4909,Z616,Z616⟩,⟨Z1500,Z6134,Z1500,Z1500⟩,⟨Z2304,Z7377,Z2304,Z2304⟩,Z3158⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5106,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z6470,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R (R Z7585 u25 25) u89 89) u122 122),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3428⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3706,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1131,Z5304,Z1131,Z1131⟩,⟨Z1990,(R Z6866 u122 122),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7818,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z403,Z4751,Z403,Z403⟩,⟨(R (R Z1355 u89 89) u122 122),Z5744,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u98 Z2177 98),Z7156,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u57 (R Z2916 u25 25) 57)⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4942,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z6198,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,(R (R Z7435 u25 25) u89 89),Z2331,Z2331⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5148,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6570,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2477 112),(R (R Z7639 u25 25) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3460⟩⟩,⟨⟨⟨Z267,Z3793,Z267,Z267⟩,⟨Z1154,Z5433,Z1154,Z1154⟩,⟨Z2019,(R (R Z6935 u25 25) u89 89),Z2019,Z2019⟩,Z2773⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4779,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R Z1408 u89 89),Z5982,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2227,Z7232,Z2227,Z2227⟩,Z3035⟩,⟨⟨Z715,Z5015,Z715,Z715⟩,⟨(R u96 Z1560 96),Z6286,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z7480 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3317⟩,⟨⟨Z999,Z5202,Z999,Z999⟩,⟨(R u98 Z1845 98),Z6658,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7684,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3506⟩⟩,⟨⟨⟨Z310,Z3828,Z310,Z310⟩,⟨Z1190,Z5470,Z1190,Z1190⟩,⟨(R u48 Z2047 48),(R (R Z6990 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,⟨⟨(R u67 Z556 67),Z4817,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1445 96),Z6066,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z7313,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨(R u32 Z1627 32),Z6378,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2389 112),(R (R Z7520 u25 25) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3372⟩,⟨⟨Z1039,Z5239,Z1039,Z1039⟩,⟨Z1905,Z6751,Z1905,Z1905⟩,⟨Z2648,(R (R Z7711 u25 25) u89 89),Z2648,Z2648⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5250,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6773,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2659,(R (R Z7716 u25 25) u89 89),Z2659,Z2659⟩⟩,⟨⟨(R u67 Z332 67),Z3835,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1198,Z5499,Z1198,Z1198⟩,⟨(R u112 Z2064 112),(R (R Z7042 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u127 Z2821 127)⟩,⟨⟨Z569,Z4843,Z569,Z569⟩,⟨(R u96 Z1456 96),Z6094,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),Z7342,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u57 Z3112 57)⟩,⟨⟨Z765,Z5077,Z765,Z765⟩,⟨(R u32 Z1633 32),Z6418,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2405 48),(R Z7549 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3660,Z141,Z141⟩,⟨Z1108,Z5277,Z1108,Z1108⟩,⟨(R u98 Z1962 98),(R (R Z6831 u25 25) u89 89),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2679,(R (R Z7732 u25 25) u89 89),Z2679,Z2679⟩⟩,⟨⟨Z374,Z3878,Z374,Z374⟩,⟨(R u96 Z1241 96),Z5658,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7123 u25 25) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z2869⟩,⟨⟨Z628,Z4917,Z628,Z628⟩,⟨Z1508,Z6154,Z1508,Z1508⟩,⟨Z2310,Z7399,Z2310,Z2310⟩,Z3167⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5132,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 Z1749 98),(R (R Z6498 u25 25) u89 89),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2459 48),Z7608,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3436⟩⟩,⟨⟨⟨Z184,Z3733,Z184,Z184⟩,⟨Z1139,Z5332,Z1139,Z1139⟩,⟨Z1999,Z6897,Z1999,Z1999⟩,⟨Z2750,Z7828,Z2750,Z2750⟩⟩,⟨⟨Z471,Z4760,Z471,Z471⟩,⟨Z1360,Z5891,Z1360,Z1360⟩,⟨Z2204,Z7181,Z2204,Z2204⟩,Z2958⟩,⟨⟨Z679,Z4959,Z679,Z679⟩,⟨(R u32 Z1533 32),Z6238,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,(R (R Z7440 u25 25) u89 89),Z2337,Z2337⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5167,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1797,Z6598,Z1797,Z1797⟩,⟨(R u112 Z2485 112),(R Z7657 u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3467⟩⟩,⟨⟨⟨Z288,Z3810,Z288,Z288⟩,⟨Z1164,Z5438,Z1164,Z1164⟩,⟨Z2026,(R Z6968 u122 122),Z2026,Z2026⟩,Z2778⟩,⟨⟨Z522,Z4800,Z522,Z522⟩,⟨(R u32 Z1418 32),Z6014,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2236,(R (R Z7242 u25 25) u89 89),Z2236,Z2236⟩,(R Z3049 u121 121)⟩,⟨⟨Z721,Z5057,Z721,Z721⟩,⟨(R u32 Z1577 32),Z6314,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),Z7494,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3326⟩,⟨⟨Z1017,Z5213,Z1017,Z1017⟩,⟨(R u98 Z1858 98),Z6686,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2612 113),(R (R Z7700 u25 25) u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨Z1934,Z6791,Z1934,Z1934⟩,⟨Z2665,(R (R (R Z7720 u25 25) u89 89) u122 122),Z2665,Z2665⟩⟩,⟨⟨Z336,Z3859,Z336,Z336⟩,⟨(R u32 Z1209 32),Z5524,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z7061,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u127 Z2828 127)⟩,⟨⟨Z591,Z4868,Z591,Z591⟩,⟨Z1466,Z6110,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R (R Z7347 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u127 Z3134 127)⟩,⟨⟨Z777,Z5091,Z777,Z777⟩,⟨(R u32 Z1642 32),(R Z6438 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2428 112),Z7574,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3395⟩⟩,⟨⟨⟨Z156,Z3668,Z156,Z156⟩,⟨Z1121,Z5287,Z1121,Z1121⟩,⟨(R u98 Z1969 98),(R (R Z6835 u25 25) u89 89),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2713 113),Z7802,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z379,Z4734,Z379,Z379⟩,⟨(R u96 Z1247 96),Z5695,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2158 u34 34),(R (R Z7127 u25 25) u89 89),(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z2892 u128 128)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4926,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z6170,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2315,Z7406,Z2315,Z2315⟩,Z3182⟩,⟨⟨Z920,Z5140,Z920,Z920⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z6506 u25 25) u89 89),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u48 Z2466 48),(R Z7630 u122 122),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3446⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3758,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1143,Z5368,Z1143,Z1143⟩,⟨Z2007,Z6910,Z2007,Z2007⟩,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨(R Z483 u9 9),Z4770,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1379,Z5951,Z1379,Z1379⟩,⟨Z2210,Z7207,Z2210,Z2210⟩,Z2999⟩,⟨⟨Z695,Z4983,Z695,Z695⟩,⟨(R u96 Z1547 96),Z6262,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,Z7454,Z2341,Z2341⟩,(R u127 Z3256 127)⟩,⟨⟨(R u67 Z981 67),Z5184,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R Z1812 u97 97),(R Z6618 u122 122),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2511 113),Z7669,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3820,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1175,Z5454,Z1175,Z1175⟩,⟨Z2030,(R (R Z6983 u25 25) u89 89),Z2030,Z2030⟩,Z2783⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4805,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z6034,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R (R Z7246 u25 25) u89 89),Z2242,Z2242⟩,Z3056⟩,⟨⟨Z736,Z5061,Z736,Z736⟩,⟨(R u96 Z1601 96),Z6322,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2376 112),(R (R Z7513 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3335⟩,⟨⟨Z1028,Z5223,Z1028,Z1028⟩,⟨Z1871,(R (R Z6720 u25 25) u89 89),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R (R Z7704 u25 25) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3644,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R Z1091 u69 69) u81 81),Z5262,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u98 Z1951 98),Z6806,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2671,(R (R (R Z7724 u25 25) u89 89) u122 122),Z2671,Z2671⟩⟩,⟨⟨(R Z350 u69 69),Z3863,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1218 32),Z5551,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,(R (R Z7107 u25 25) u89 89),Z2083,Z2083⟩,Z2836⟩,⟨⟨Z612,Z4881,Z612,Z612⟩,⟨Z1486,(R (R Z6125 u25 25) u89 89),Z1486,Z1486⟩,⟨(R u112 Z2287 112),(R (R Z7352 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u127 Z3147 127)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5100,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z6458,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2432 112),(R (R Z7582 u25 25) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3417⟩⟩,⟨⟨⟨Z161,Z3679,Z161,Z161⟩,⟨Z1127,Z5293,Z1127,Z1127⟩,⟨Z1981,Z6857,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7815 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z391,Z4743,Z391,Z391⟩,⟨Z1327,Z5733,Z1327,Z1327⟩,⟨(R u98 Z2167 98),Z7152,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u57 (R u49 Z2904 49) 57)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4932,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1519,Z6182,Z1519,Z1519⟩,⟨Z2327,Z7427,Z2327,Z2327⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z931 u81 81),Z5144,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R (R (R Z6522 u25 25) u89 89) u122 122),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u112 Z2473 112),(R (R Z7636 u25 25) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3455⟩⟩,⟨⟨⟨Z262,Z3762,Z262,Z262⟩,⟨Z1147,Z5423,Z1147,Z1147⟩,⟨Z2015,Z6925,Z2015,Z2015⟩,Z2769⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4775,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1404,Z5963,Z1404,Z1404⟩,⟨Z2218,(R (R Z7216 u25 25) u89 89),Z2218,Z2218⟩,(R u127 Z3031 127)⟩,⟨⟨Z705,Z4996,Z705,Z705⟩,⟨(R u96 Z1557 96),Z6274,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,(R Z7471 u122 122),Z2345,Z2345⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z991,Z5197,Z991,Z991⟩,⟨(R Z1840 u34 34),(R Z6642 u122 122),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2552 113),(R Z7675 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩⟩,⟨⟨⟨Z300,Z3825,Z300,Z300⟩,⟨Z1185,Z5467,Z1185,Z1185⟩,⟨(R u48 Z2039 48),(R (R Z6987 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2787⟩,⟨⟨Z545,Z4810,Z545,Z545⟩,⟨(R u32 Z1432 32),Z6050,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z7276,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3078⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨(R u96 Z1606 96),Z6346,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R (R Z7517 u25 25) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3352⟩,⟨⟨Z1036,Z5230,Z1036,Z1036⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6741,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2645,(R (R Z7708 u25 25) u89 89),Z2645,Z2645⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3653,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1100,Z5266,Z1100,Z1100⟩,⟨(R u98 Z1956 98),Z6822,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2675,(R (R Z7728 u25 25) u89 89),Z2675,Z2675⟩⟩,⟨⟨Z359,Z3874,Z359,Z359⟩,⟨(R u96 Z1232 96),Z5564,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R (R Z7119 u25 25) u89 89),Z2110,Z2110⟩,Z2864⟩,⟨⟨Z617,Z4910,Z617,Z617⟩,⟨Z1501,Z6138,Z1501,Z1501⟩,⟨Z2305,Z7378,Z2305,Z2305⟩,Z3163⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),Z6478,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),(R (R Z7586 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3710,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1133,Z5305,Z1133,Z1133⟩,⟨Z1992,Z6867,Z1992,Z1992⟩,⟨Z2731,Z7821,Z2731,Z2731⟩⟩,⟨⟨Z404,Z4754,Z404,Z404⟩,⟨(R (R Z1356 u89 89) u122 122),Z5745,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u98 Z2180 98),(R Z7167 u122 122),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u57 Z2947 57)⟩,⟨⟨Z671,Z4946,Z671,Z671⟩,⟨(R u32 Z1523 32),Z6202,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R (R Z7436 u25 25) u89 89),Z2332,Z2332⟩,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z936,Z5149,Z936,Z936⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6574,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R (R Z7640 u25 25) u89 89) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3462⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3794,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1159,Z5434,Z1159,Z1159⟩,⟨Z2020,Z6941,Z2020,Z2020⟩,Z2774⟩,⟨⟨(R Z511 u66 66),Z4787,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1409 u89 89),(R (R Z5986 u25 25) u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2228,Z7237,Z2228,Z2228⟩,(R u127 Z3042 127)⟩,⟨⟨Z716,Z5023,Z716,Z716⟩,⟨(R u96 Z1561 96),Z6290,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z7483 u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3319⟩,⟨⟨Z1005,Z5203,Z1005,Z1005⟩,⟨(R u98 Z1846 98),Z6670,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2602 113),(R Z7685 u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3510⟩⟩,⟨⟨⟨Z320,Z3829,Z320,Z320⟩,⟨Z1193,Z5473,Z1193,Z1193⟩,⟨(R u48 Z2048 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u127 Z2815 127)⟩,⟨⟨(R Z561 u73 73),Z4818,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1446 96),Z6070,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z7315,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z761,Z5069,Z761,Z761⟩,⟨(R u32 Z1628 32),Z6394,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R (R Z7521 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3375⟩,⟨⟨Z1040,Z5241,Z1040,Z1040⟩,⟨Z1911,(R (R Z6753 u25 25) u89 89),Z1911,Z1911⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7712 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3615,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5252,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6782 u25 25) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2660,(R (R Z7717 u25 25) u89 89),Z2660,Z2660⟩⟩,⟨⟨(R u67 Z333 67),Z3839,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1199,Z5503,Z1199,Z1199⟩,⟨(R u112 Z2065 112),Z7046,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u127 Z2822 127)⟩,⟨⟨Z586,Z4854,Z586,Z586⟩,⟨(R u96 Z1457 96),Z6098,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R (R Z7344 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3115⟩,⟨⟨Z773,Z5078,Z773,Z773⟩,⟨(R u32 Z1636 32),Z6426,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),Z7550,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3392⟩⟩,⟨⟨⟨Z152,Z3661,Z152,Z152⟩,⟨Z1113,Z5279,Z1113,Z1113⟩,⟨(R u98 Z1963 98),(R (R Z6832 u25 25) u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2680,Z7787,Z2680,Z2680⟩⟩,⟨⟨Z375,Z3879,Z375,Z375⟩,⟨(R u96 Z1242 96),Z5666,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7124 u25 25) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R Z2888 u128 128)⟩,⟨⟨Z634,Z4921,Z634,Z634⟩,⟨Z1512,(R Z6158 u122 122),Z1512,Z1512⟩,⟨Z2311,(R (R Z7400 u25 25) u89 89),Z2311,Z2311⟩,Z3176⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5133,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u98 Z1750 98),(R (R Z6501 u25 25) u89 89),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u48 Z2461 48),Z7613,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3437⟩⟩,⟨⟨⟨Z185,Z3739,Z185,Z185⟩,⟨Z1140,Z5345,Z1140,Z1140⟩,⟨Z2002,Z6902,Z2002,Z2002⟩,⟨Z2754,(R Z7840 u122 122),Z2754,Z2754⟩⟩,⟨⟨Z472,Z4762,Z472,Z472⟩,⟨Z1368,Z5903,Z1368,Z1368⟩,⟨Z2205,(R Z7185 u122 122),Z2205,Z2205⟩,Z2959⟩,⟨⟨Z680,Z4971,Z680,Z680⟩,⟨(R u32 Z1534 32),Z6242,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R (R (R Z7441 u25 25) u89 89) u122 122),Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨Z967,Z5173,Z967,Z967⟩,⟨(R u67 Z1798 67),Z6602,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R u112 Z2487 112) u128 128),Z7662,(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3488⟩⟩,⟨⟨⟨Z289,Z3813,Z289,Z289⟩,⟨Z1165,Z5439,Z1165,Z1165⟩,⟨Z2027,Z6969,Z2027,Z2027⟩,Z2780⟩,⟨⟨Z531,Z4801,Z531,Z531⟩,⟨(R u32 Z1419 32),(R Z6018 u122 122),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2237,(R (R Z7243 u25 25) u89 89),Z2237,Z2237⟩,Z3052⟩,⟨⟨Z723,Z5058,Z723,Z723⟩,⟨(R u32 Z1578 32),Z6315,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R Z7501 u25 25) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3327⟩,⟨⟨Z1019,Z5214,Z1019,Z1019⟩,⟨(R u98 Z1859 98),(R Z6702 u122 122),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2613 113),(R (R Z7701 u25 25) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3619,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1083,Z5259,Z1083,Z1083⟩,⟨(R Z1946 u34 34),(R (R Z6795 u25 25) u89 89),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2666,(R (R Z7721 u25 25) u89 89),Z2666,Z2666⟩⟩,⟨⟨(R u67 Z343 67),Z3860,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1210 32),Z5537,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u127 Z2830 127)⟩,⟨⟨Z593,Z4870,Z593,Z593⟩,⟨Z1476,Z6114,Z1476,Z1476⟩,⟨(R u112 Z2281 112),(R (R Z7349 u25 25) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3139⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5092,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z6446,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2429 112),(R (R Z7579 u25 25) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3397⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,⟨Z1122,Z5288,Z1122,Z1122⟩,⟨Z1970,(R (R (R Z6836 u25 25) u89 89) u122 122),Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z7803,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z4736,Z380,Z380⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨(R Z2162 u34 34),(R Z7142 u122 122),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u57 (R u49 Z2895 49) 57)⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4927,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1516,Z6174,Z1516,Z1516⟩,⟨Z2317,Z7407,Z2317,Z2317⟩,Z3184⟩,⟨⟨Z922,Z5141,Z922,Z922⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6510 u25 25) u89 89),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u48 Z2468 48),(R Z7631 u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3451⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1144,Z5378,Z1144,Z1144⟩,⟨Z2009,(R Z6914 u122 122),Z2009,Z2009⟩,Z2763⟩,⟨⟨(R Z484 u9 9),Z4772,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1380,Z5954,Z1380,Z1380⟩,⟨Z2212,Z7211,Z2212,Z2212⟩,Z3009⟩,⟨⟨Z697,Z4985,Z697,Z697⟩,⟨(R u96 Z1548 96),Z6266,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,Z7468,Z2342,Z2342⟩,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R Z984 u81 81),Z5185,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1818,Z6622,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7670 u122 122),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3821,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1177,Z5459,Z1177,Z1177⟩,⟨(R u48 Z2032 48),(R (R Z6984 u25 25) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2784⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4807,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z6035,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z7247 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3061⟩,⟨⟨Z737,Z5062,Z737,Z737⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6334,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2377 112),(R (R Z7514 u25 25) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3337⟩,⟨⟨Z1029,Z5224,Z1029,Z1029⟩,⟨Z1873,Z6729,Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R (R Z7705 u25 25) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3645,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1093 u69 69) u81 81),Z5263,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1953,(R (R Z6807 u25 25) u89 89),Z1953,Z1953⟩,⟨Z2672,(R (R Z7725 u25 25) u89 89),Z2672,Z2672⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨(R u32 Z1219 32),Z5559,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z7111,Z2084,Z2084⟩,Z2840⟩,⟨⟨Z613,Z4904,Z613,Z613⟩,⟨(R Z1488 u25 25),(R (R Z6126 u25 25) u89 89),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2292,Z7371,Z2292,Z2292⟩,Z3151⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5103,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z6462,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7583 u25 25) u89 89),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3424⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3680,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨Z1988,Z6863,Z1988,Z1988⟩,⟨(R u113 Z2724 113),(R Z7816 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z392,Z4745,Z392,Z392⟩,⟨Z1347,Z5738,Z1347,Z1347⟩,⟨Z2169,Z7153,Z2169,Z2169⟩,(R u57 (R u49 Z2907 49) 57)⟩,⟨⟨(R Z668 u69 69),Z4939,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1520 32),Z6186,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,Z7429,Z2328,Z2328⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5145,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1765,(R (R Z6526 u25 25) u89 89),Z1765,Z1765⟩,⟨(R u112 Z2474 112),(R (R Z7637 u25 25) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3456⟩⟩,⟨⟨⟨Z263,Z3763,Z263,Z263⟩,⟨Z1148,Z5431,Z1148,Z1148⟩,⟨Z2017,Z6927,Z2017,Z2017⟩,Z2770⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4776,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1406,Z5974,Z1406,Z1406⟩,⟨Z2223,(R (R Z7227 u25 25) u89 89),Z2223,Z2223⟩,(R u127 Z3032 127)⟩,⟨⟨Z706,Z4999,Z706,Z706⟩,⟨(R u96 Z1558 96),Z6278,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,Z7472,Z2348,Z2348⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z992,Z5198,Z992,Z992⟩,⟨Z1843,Z6646,Z1843,Z1843⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7681,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3503⟩⟩,⟨⟨⟨Z308,Z3826,Z308,Z308⟩,⟨Z1187,Z5468,Z1187,Z1187⟩,⟨(R u48 Z2041 48),(R (R Z6988 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2797⟩,⟨⟨(R u67 Z547 67),Z4814,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1440 96),Z6054,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z7302,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3086⟩,⟨⟨Z747,Z5066,Z747,Z747⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6350,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2387 112),(R (R Z7518 u25 25) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3357⟩,⟨⟨Z1037,Z5235,Z1037,Z1037⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6744,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2646,(R (R (R Z7709 u25 25) u89 89) u122 122),Z2646,Z2646⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3654,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1101,Z5269,Z1101,Z1101⟩,⟨(R u98 Z1957 98),Z6823,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2676,(R (R Z7729 u25 25) u89 89),Z2676,Z2676⟩⟩,⟨⟨Z365,Z3875,Z365,Z365⟩,⟨(R u96 Z1235 96),Z5592,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7120 u25 25) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z2865⟩,⟨⟨Z618,Z4912,Z618,Z618⟩,⟨Z1502,Z6142,Z1502,Z1502⟩,⟨Z2307,Z7381,Z2307,Z2307⟩,Z3164⟩,⟨⟨Z883,Z5110,Z883,Z883⟩,⟨(R u96 Z1653 96),(R Z6482 u122 122),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7587 u25 25) u89 89),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3432⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3716,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1134,Z5314,Z1134,Z1134⟩,⟨Z1993,(R Z6871 u122 122),Z1993,Z1993⟩,⟨Z2734,(R Z7824 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z405,Z4756,Z405,Z405⟩,⟨(R (R Z1357 u89 89) u122 122),Z5764,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R Z2185 u122 122),Z7168,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u57 Z2950 57)⟩,⟨⟨Z676,Z4948,Z676,Z676⟩,⟨(R u32 Z1530 32),Z6218,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R (R Z7437 u25 25) u89 89),Z2333,Z2333⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5152,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6586,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R Z7641 u25 25) u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3463⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3795,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1160,Z5435,Z1160,Z1160⟩,⟨Z2021,(R (R Z6948 u25 25) u89 89),Z2021,Z2021⟩,Z2775⟩,⟨⟨Z512,Z4789,Z512,Z512⟩,⟨(R Z1410 u89 89),Z5998,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2229,(R (R Z7239 u25 25) u89 89),Z2229,Z2229⟩,(R u127 Z3043 127)⟩,⟨⟨Z718,Z5030,Z718,Z718⟩,⟨(R u32 Z1573 32),Z6294,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R Z7486 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3321⟩,⟨⟨Z1014,Z5208,Z1014,Z1014⟩,⟨(R u98 Z1847 98),Z6674,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2603 113),(R (R Z7697 u25 25) u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3512⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3830,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1195,Z5483,Z1195,Z1195⟩,⟨(R u48 Z2050 48),(R Z7019 u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2817⟩,⟨⟨Z565,Z4836,Z565,Z565⟩,⟨(R u96 Z1450 96),Z6074,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z7316,(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3103 u128 128)⟩,⟨⟨Z762,Z5070,Z762,Z762⟩,⟨(R u32 Z1629 32),Z6402,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,Z7540,Z2401,Z2401⟩,Z3380⟩,⟨⟨Z1041,Z5242,Z1041,Z1041⟩,⟨(R Z1918 u97 97),Z6757,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7713 u25 25) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31245 ok31245)
