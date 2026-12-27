import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s35390 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 17114816751) (lf 7305658340891777351716) (lf 1106053)) (node (lf 8117414157133615939724) (lf 7379454313390888255504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 6715425585324827770924) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 1157555956185153558) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 1197998184555724812) (lf 3162407) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 127004935774343) (lf 6715389545532692463640) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 7600959377255090946100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810641) (lf 13154656324) (lf 1810641) (lf 1810641))) (node (node (lf 114908697059465) (lf 3473761) (lf 114908697059465) (lf 114908697059465)) (node (lf 61026184060967) (lf 7822257242551085383708) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 9298239990318203011150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639378441399271468) (lf 8560172030501967134728) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7896026205551422750854) (lf 878300893987373086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579666835849238) (lf 8043744273325080887326) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 7583965201) (lf 1157532865769537548) (lf 7583965201) (lf 7583965201)) (node (lf 138553767657652) (lf 108861181181966) (lf 138553767657652) (lf 138553767657652)))) (node (node (node (lf 13221798021) (lf 2105585) (lf 127554355527716) (lf 13221798021)) (node (lf 87421577519247) (lf 7600842263873569800208) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 9371846803936382615596) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 1071945232335880218) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552868493) (lf 3309875) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335525) (lf 7822320290746845429784) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 7822338321638029361206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 13556596769) (lf 15638241445) (lf 15638241445))) (node (node (lf 1243039680132513813) (lf 3244399) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 105015105872015) (lf 8855419025868775440412) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 9372081032898448162936) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 6051225687487578062860) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7969714099905612644488) (lf 1135014320024813612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825541145) (lf 7822203205952626606120) (lf 3825541145) (lf 3825541145)) (node (lf 12544200349672429617172) (lf 725164211931660302) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139653413519542) (lf 107762072190996) (lf 139653413519542) (lf 139653413519542)))) (node (node (node (lf 40134926016521) (lf 3358987) (lf 1062958370958917682) (lf 40134926016521)) (node (lf 270353) (lf 7822320286348798918672) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 7379508373079091216430) (lf 2105535) (lf 2105535)) (node (lf 6376087639) (lf 1157554857613033508) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863553039) (lf 3547567) (lf 43433863553039) (lf 43433863553039)) (node (lf 8560081976655523119240) (lf 7600770212876601507868) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 8855419042361449857082) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 16778535034) (lf 15503777959) (lf 15503777959))) (node (node (lf 6641530511650192507012) (lf 3219847) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 9371720695450234617886) (lf 11879702697) (lf 11879702697)) (node (lf 61028197556239) (lf 725164211529007112) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788341934) (lf 107761535320076) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 102815008792731) (lf 1144024269602144328) (lf 102815008792731) (lf 102815008792731)) (node (lf 67624193450011) (lf 8043618178033072422952) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976533143) (lf 1125988427059118094) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979451) (lf 9224281846451064619030) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 92919001391241) (lf 3473689) (lf 127556637229126) (lf 92919001391241)) (node (lf 125906229502117) (lf 6862900447727854010392) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 9371864819434403758126) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1157555957258895398) (lf 14967038111) (lf 14967038111))) (node (node (lf 927837191354310790) (lf 3391821) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 90673421238059478307602444) (lf 7895981168451274506268) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560262138234951729288) (lf 9372026963314640552008) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 84671522357256) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118207768879251) (lf 900827137522073616) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538661720085) (lf 7822257243650597011486) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439662223) (lf 1157555955245629448) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507057856689) (lf 84671925010446) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 51129237069845) (lf 7822104113566684741648) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 8855364989270316662824) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 1157515274254319638) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 891797393312727066) (lf 14020102025499227422780) (lf 14020102025499227422780))))) (node (node (node (node (lf 1597575) (lf 17114718431) (lf 891802890870865956) (lf 1597575)) (node (lf 52228882915351) (lf 7895963147455695224848) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 7379517379178834346028) (lf 4228309023) (lf 4228309023)) (node (lf 1126021967399051466) (lf 1157516374034399258) (lf 1126021967399051466) (lf 1126021967399051466))) (node (node (lf 5167521805) (lf 3326247) (lf 5167521805) (lf 5167521805)) (node (lf 1035923583082487942) (lf 7527055291976643887128) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167279687) (lf 7822338320538517733428) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 1157552660737228868) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850312) (lf 3178857) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11142112670088899641358) (lf 9150422815860589019164) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100344827939109294114947084) (lf 9298239993616737894484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 129751499767816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84628054252200188107210772) (lf 878300894658461736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 9371927861033094037534) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448465) (lf 17248124940) (lf 14027448465) (lf 14027448465)) (node (lf 17114800311) (lf 129751902421006) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11140481062) (lf 11208302727)) (node (lf 105014031999119) (lf 7379508356586416799760) (lf 105014031999119) (lf 105014031999119)) (node (lf 516157) (lf 8043699245025388494892) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 747687706754334756) (lf 8389369885) (lf 8389369885))) (node (node (lf 774704907479523460) (lf 3359031) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 128104984289447) (lf 7896134288639582126104) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876165) (lf 1044946175029739594) (lf 1876165) (lf 1876165))) (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715618958) (lf 9372026939125384740892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 88520619204628) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648386740367253582) (lf 738667308058443788) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1269787) (lf 918841538447507508) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 6715425583125804515368) (lf 12416639145) (lf 12416639145)) (node (lf 14832804037) (lf 882783600947789838) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070709319761976) (lf 129752305074196) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 1188989886728962057) (lf 3440913) (lf 1071967769371164722) (lf 1188989886728962057)) (node (lf 1319057) (lf 9371864802941729341456) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 7379517380278345973806) (lf 2105533) (lf 2105533)) (node (lf 6376054863) (lf 882796795087323174) (lf 6376054863) (lf 6376054863))) (node (node (lf 96216999387271) (lf 3293509) (lf 96216999387271) (lf 96216999387271)) (node (lf 12550791341) (lf 8855148809891132719132) (lf 12550791341) (lf 12550791341)) (node (lf 119310502125705) (lf 9372026955618059157562) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 1126027460996972648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879686289) (lf 6715425577628246376478) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 882794046778015752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 102815008776339) (lf 1135020368882270286) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845873339) (lf 7896107275837910876200) (lf 16845873339) (lf 16845873339)) (node (lf 5973401685) (lf 1157516373631746068) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 137449020801046) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 6198790635083801870468) (lf 3440925) (lf 127556905664586) (lf 6198790635083801870468)) (node (lf 1026919682362613892) (lf 8043492068447412797464) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 178126521466949) (lf 9298239972726016966702) (lf 178126521466949) (lf 178126521466949)) (node (lf 778333) (lf 111061479538738) (lf 778333) (lf 778333))) (node (node (lf 44531361898509) (lf 3391829) (lf 44531361898509) (lf 44531361898509)) (node (lf 12684992677) (lf 7379481341585722294300) (lf 12684992677) (lf 12684992677)) (node (lf 50033081294923) (lf 9298086866831360507980) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855486620552901755048) (lf 90169080578056) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 100615582834823) (lf 878294296514854936) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622757) (lf 9150422816960100646942) (lf 12416622757) (lf 12416622757)) (node (lf 8191291231262545068174) (lf 1157506477490077708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818463007429755056) (lf 90169483231246) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 51129237020685) (lf 7379400270195359711248) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107741) (lf 9371900844932887904296) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 882794047717539862) (lf 14564368537) (lf 14564368537)) (node (lf 16980599005) (lf 1071941381091901466) (lf 16980599005) (lf 16980599005))))) (node (node (node (node (lf 10000343173) (lf 2105473) (lf 1071946878650040356) (lf 10000343173)) (node (lf 34636696838159) (lf 7379472327789397770256) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341855) (lf 9371765739143089799212) (lf 8523341855) (lf 8523341855)) (node (lf 1126020867820175514) (lf 909815645750247450) (lf 1126020867820175514) (lf 1126020867820175514))) (node (node (lf 24740957921293) (lf 3375405) (lf 24740957921293) (lf 24740957921293)) (node (lf 22542605918217) (lf 7896017195049270280216) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 9371900851529957670964) (lf 113812943986823) (lf 113812943986823)) (node (lf 9445732885817342951584) (lf 1157562556342026308) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 10403111059) (lf 3342697) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 7822320292945868685340) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 639588116256112652) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094462613) (lf 954870334661230632) (lf 101715094462613) (lf 101715094462613)) (node (lf 855785096552431766) (lf 7379472340983537303592) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948553) (lf 1157554856002420748) (lf 16174948553) (lf 16174948553)) (node (lf 17114652887) (lf 82473304375316) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 127554489745446) (lf 13355835527)) (node (lf 8191075032088930599054) (lf 7379517363785671557136) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499761) (lf 7896161321232462676012) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 882795695575695396) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828892453707908) (lf 3506491) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121808009) (lf 6198817663272125448220) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 9372062982216054931510) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908967) (lf 1126010968322555978) (lf 1908967) (lf 1908967))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703087) (lf 6862945487022662680606) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 141303082745889) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 91268860657676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3959660571) (lf 1144021519950659638) (lf 3959660571) (lf 3959660571)) (node (lf 12416622745) (lf 7896017203845363302440) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573102740) (lf 909815644944941070) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2039993) (lf 90170020102166) (lf 2039993) (lf 2039993)))) (node (node (node (lf 92919001325703) (lf 3178773) (lf 16778215474) (lf 92919001325703)) (node (lf 160531650773029) (lf 9372080975723843518480) (lf 160531650773029) (lf 160531650773029)) (node (lf 1450145) (lf 8043618181331607306286) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 11140382753) (lf 6375989279) (lf 6375989279))) (node (node (lf 96217938911367) (lf 3227975) (lf 96217938911367) (lf 96217938911367)) (node (lf 1523886) (lf 6715371533333206204444) (lf 1523886) (lf 1523886)) (node (lf 128107668906181) (lf 9371864833728054919240) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621357445551554600) (lf 5460866824533992112136) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 47830836387863) (lf 3359103) (lf 47830836387863) (lf 47830836387863)) (node (lf 16174686353) (lf 7896017198347805163550) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 1157533965012746248) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 5682263785514463297550) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 837756402579759250) (lf 5829855753602429288464) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001528610971) (lf 7600977385056530694184) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385289) (lf 1157552657516003348) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663316666) (lf 8781388854094412939290) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 7379454317793767399558) (lf 3359007) (lf 129757942218856) (lf 7379454317793767399558)) (node (lf 1324087980348211239) (lf 6862945483724127797272) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125908377215173) (lf 7379517383576880857140) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 141302814277682) (lf 761937) (lf 761937))) (node (node (lf 44533509398537) (lf 3359063) (lf 44533509398537) (lf 44533509398537)) (node (lf 15906349229) (lf 7379508363183486566428) (lf 15906349229) (lf 15906349229)) (node (lf 113263389532354) (lf 9150666036628746534988) (lf 113263389532354) (lf 113263389532354)) (node (lf 1941613) (lf 91268592222216) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 878288799225069596) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148056213) (lf 8043681222930297585694) (lf 12148056213) (lf 12148056213)) (node (lf 8781650092016033906830) (lf 738678858970333196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980582581) (lf 891790796242960398) (lf 16980582581) (lf 16980582581))) (node (node (lf 85837127663781805736280076) (lf 6346391609265000529936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9372026945722454507560) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 1157536164975558678) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 111061009776666) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 11074117765) (lf 1056881) (lf 9224254832549881741348) (lf 11074117765)) (node (lf 86441664234464075638292494) (lf 6641611572038928285712) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325179) (lf 7527172396562072010796) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 1044923634571608090) (lf 6241869901) (lf 6241869901))) (node (node (lf 86321394720901) (lf 3522861) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112224777) (lf 7896026202248525037592) (lf 57727112224777) (lf 57727112224777)) (node (lf 127007486173319) (lf 8043618185729653817398) (lf 127007486173319) (lf 127007486173319)) (node (lf 15436906690) (lf 1044943976006484038) (lf 15436906690) (lf 15436906690))) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 9371864809538799108124) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629963) (lf 9372081016405773746266) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994217999302828) (lf 9224011624975863758860) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 119307280490633) (lf 900827139401121836) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639543) (lf 9371720700947792756776) (lf 8120639543) (lf 8120639543)) (node (lf 48933972254741) (lf 1157562552583929868) (lf 48933972254741) (lf 48933972254741)) (node (lf 139654621610198) (lf 90169885884436) (lf 139654621610198) (lf 139654621610198)))) (node (node (node (lf 7305658333200028598407) (lf 3178761) (lf 891820483057057842) (lf 7305658333200028598407)) (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 9371927868729675431980) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 11007172644) (lf 16980353229) (lf 16980353229))) (node (node (lf 3154255887) (lf 3440961) (lf 3154255887) (lf 3154255887)) (node (lf 128104447385737) (lf 6715326497336932417564) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 9371864826031473524794) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 15839010924) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339626117) (lf 3473785) (lf 99516339626117) (lf 99516339626117)) (node (lf 3288670225) (lf 6862963501421172195358) (lf 3288670225) (lf 3288670225)) (node (lf 61028331806791) (lf 1157503178686709768) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507191861423) (lf 9395650572) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6107160603) (lf 954873085252239432) (lf 6107160603) (lf 6107160603)) (node (lf 16711622809) (lf 7822239234749645635624) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 1044923633766301710) (lf 14564384967) (lf 14564384967)) (node (lf 16711884985) (lf 10066739222) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 110510650499205) (lf 3326231) (lf 129755526299716) (lf 110510650499205)) (node (lf 95119098552453) (lf 7379400274593406222360) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 9371846805035894243374) (lf 1614019) (lf 1614019)) (node (lf 17114587355) (lf 1044926383820439590) (lf 17114587355) (lf 17114587355))) (node (node (lf 783713206245908614) (lf 3490121) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11068316686594672459788) (lf 9371702679952213475356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107668906121) (lf 9371900862525073948744) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388457) (lf 78074452492296) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1252047979033067543) (lf 3539327) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1482805) (lf 7600878300367170224158) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 17248092168) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192107185) (lf 6051225688587089690638) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983952621714) (lf 6641512492847125954576) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4094124077) (lf 8855355982071061905448) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 1125988427461771284) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019293) (lf 7453232287984164061210) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 614413) (lf 3195173) (lf 137454792163436) (lf 614413)) (node (lf 161631833538599) (lf 7822176175558769311768) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412670172896167502018) (lf 9371765743541136310324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827025) (lf 891820487016497220) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072136) (lf 3318163) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103915460010125) (lf 7379517370382741323804) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 9372062994310682837068) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 909801896485994504) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7895918115861830975622) (lf 900827138327379996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 7896134291938117009438) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965261) (lf 88520081686540) (lf 7583965261) (lf 7583965261)) (node (lf 138555109966036) (lf 1062927584633176078) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 103914386186381) (lf 6420223621556246741008) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 7379481350381815316524) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1157552657650221078) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002893577404478) (lf 130852219371546) (lf 14093889002893577404478) (lf 14093889002893577404478)))))) (node (node (node (node (node (lf 1204357) (lf 17114816735) (lf 91270471270436) (lf 1204357)) (node (lf 8117414157133615890572) (lf 7527028265980833103888) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341791) (lf 7527082324569524437036) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 1125988427595989014) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3211559) (lf 1155085) (lf 1155085)) (node (lf 100617059360903) (lf 7379472332187444281368) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 17248583748) (lf 2105565) (lf 2105565))) (node (node (lf 97316510998665) (lf 3490145) (lf 97316510998665) (lf 97316510998665)) (node (lf 61027123585063) (lf 7896044218846057807900) (lf 61027123585063) (lf 61027123585063)) (node (lf 59929625468997) (lf 9372026966613175435342) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091621) (lf 108860778528776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 878304192522305566) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 8855419026968287068190) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 891801246301208588) (lf 14027448525) (lf 14027448525)) (node (lf 1135043460841767092) (lf 111060204470286) (lf 1135043460841767092) (lf 1135043460841767092)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 129753378816036) (lf 7231862348606289805445)) (node (lf 105014032031887) (lf 7822203192758487072784) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 7600977387255553949740) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1157562553523453978) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3391797) (lf 95118293049477) (lf 95118293049477)) (node (lf 92919941079177) (lf 7896107267041817853976) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466157489704943750) (lf 9371864823832450269238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941733) (lf 13557309514) (lf 1941733) (lf 1941733))) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (node (lf 131404458746023) (lf 9150566931048665137180) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 141296371245064) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 7453178237092054122508) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7969822190145161576596) (lf 1144021519279570988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8120639529) (lf 8855220874082240544808) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 738678859104550926) (lf 14564368581) (lf 14564368581)) (node (lf 2039929) (lf 108861583835156) (lf 2039929) (lf 2039929)))) (node (node (node (lf 40134926082057) (lf 3522827) (lf 1071965570347876402) (lf 40134926082057)) (node (lf 1319071) (lf 7896107262643771342864) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 7527082325669036064814) (lf 1548473) (lf 1548473)) (node (lf 6376087631) (lf 1125990077601628196) (lf 6376087631) (lf 6376087631))) (node (node (lf 5301985295) (lf 3178821) (lf 5301985295) (lf 5301985295)) (node (lf 8560118005452542083208) (lf 7822131141761518780444) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 9150566947541339553850) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 17249026170) (lf 1908841) (lf 1908841))) (node (node (lf 7822122132367603810436) (lf 3375485) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702673) (lf 7379481342685233922078) (lf 11879702673) (lf 11879702673)) (node (lf 61029271330887) (lf 738678858701897736) (lf 61029271330887) (lf 61029271330887)) (node (lf 1080995317645164718) (lf 108861046964236) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 102814874558611) (lf 954875284275494988) (lf 102814874558611) (lf 102814874558611)) (node (lf 67623924949019) (lf 7527172394363048755240) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967038103) (lf 725162013311025172) (lf 14967038103) (lf 14967038103)) (node (lf 68727731871803) (lf 127553416003606) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 110511187435657) (lf 3490073) (lf 129755660517446) (lf 110511187435657)) (node (lf 810742502202318980) (lf 7379409281792660979736) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1459212463857270853) (lf 9298086850338686091310) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 1125991177113255974) (lf 17114587343) (lf 17114587343))) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 8043555121041219354652) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 9298276015816687157320) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 738665109035188232) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87421443301511) (lf 918841536031588368) (lf 87421443301511) (lf 87421443301511)) (node (lf 11363464596172608782356) (lf 7896044219945569435678) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131405532684431) (lf 1125988426656464904) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 9224065669270903930894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 33537051025421) (lf 7895891089861657165840) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 9150512894450206359592) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 747686058896179222) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 10335174682) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1597587) (lf 17114718399) (lf 909817289648783396) (lf 1597587)) (node (lf 34636696870927) (lf 9371702673355143708688) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 7527091331768779194412) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253801626) (lf 88521021210650) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 3020136461) (lf 3408169) (lf 3020136461) (lf 3020136461)) (node (lf 1035927981128999046) (lf 7600842268271616311320) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167328839) (lf 8043699249423435006004) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 1157554859760517188) (lf 1777825) (lf 1777825))) (node (node (lf 7674638256168252833928) (lf 3211625) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11142328850567662002214) (lf 9297996768450533867548) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 100344827939109294114897932) (lf 9372026969911710318676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 130851011411976) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84628054252200188107210760) (lf 878301994170105896) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292327) (lf 9372026940224896368670) (lf 12819292327) (lf 12819292327)) (node (lf 14027432137) (lf 1044923633632083980) (lf 14027432137) (lf 14027432137)) (node (lf 16711999703) (lf 130851414065166) (lf 16711999703) (lf 16711999703)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 107763280150566) (lf 13355786375)) (node (lf 122606218043535) (lf 7527082309176361648144) (lf 122606218043535) (lf 122606218043535)) (node (lf 516153) (lf 8855355984270085161004) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 1157516374705487908) (lf 14832853205) (lf 14832853205))) (node (node (lf 918820095555379332) (lf 3424567) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 101716168335497) (lf 9372026936926361485336) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 9371909859828724056118) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876133) (lf 1157552661139882058) (lf 1876133) (lf 1876133))) (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 9372062967922403770396) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 88520753422358) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740367253550) (lf 7231862344203410636812) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 2080612379) (lf 954870335466537012) (lf 2080612379) (lf 2080612379)) (node (lf 12416639129) (lf 7379508369780556333096) (lf 12416639129) (lf 12416639129)) (node (lf 121510330671253) (lf 1157532865903755278) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070709319761976) (lf 137448886583316) (lf 13872528070709319761976) (lf 13872528070709319761976)))) (node (node (node (lf 84122371432583) (lf 3457297) (lf 15570108466) (lf 84122371432583)) (node (lf 1351717) (lf 9372026932528314974224) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 7527091332868290822190) (lf 1515697) (lf 1515697)) (node (lf 8523604055) (lf 1157532867514368038) (lf 8523604055) (lf 8523604055))) (node (node (lf 113809185431687) (lf 3342661) (lf 113809185431687) (lf 113809185431687)) (node (lf 12483674284) (lf 9150296715071022415900) (lf 12483674284) (lf 12483674284)) (node (lf 128106595147913) (lf 9372080998813587701818) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1157562558757945448) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7822230220957885309060) (lf 3473789) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 882780302412906504) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 129751768203276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120407194820755) (lf 1135026965952036954) (lf 120407194820755) (lf 120407194820755)) (node (lf 138001394393243) (lf 8043681228427855724584) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 909815645347594260) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 7453223280784909303834) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 7379382255801213173892) (lf 3473693) (lf 129755928952906) (lf 7379382255801213173892)) (node (lf 1026919682631049348) (lf 6346436649659320827928) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747322053) (lf 9372026949020989390894) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 1318962) (lf 778329) (lf 778329))) (node (node (lf 26939175854089) (lf 3424597) (lf 26939175854089) (lf 26939175854089)) (node (lf 11611185293) (lf 8043564128240474112028) (lf 11611185293) (lf 11611185293)) (node (lf 5302231115) (lf 8855392030659290234956) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 8560027915313891016712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 118207768879239) (lf 900827138058944536) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622741) (lf 9297996769550045495326) (lf 12416622741) (lf 12416622741)) (node (lf 8781587041621250719886) (lf 725162012774154252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1007667) (lf 7305658328797149446158) (lf 1007667) (lf 1007667))) (node (node (lf 85835946946058649289785356) (lf 8043483056850111528976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107381) (lf 9371909852132142661672) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 891801246972297238) (lf 16711885001) (lf 16711885001)) (node (lf 16980598973) (lf 107762474844186) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 11074084997) (lf 1056895) (lf 107763145932836) (lf 11074084997)) (node (lf 52228882882575) (lf 7527046280379342618640) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325111) (lf 7822257251347178405932) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967331803290) (lf 1157536165243994138) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 42333143965709) (lf 3391789) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727112241189) (lf 7379517368183718068248) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 9298239976024551850036) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892581) (lf 909835987185123398) (lf 1892581) (lf 1892581))) (node (node (lf 84672462880915) (lf 3178861) (lf 84672462880915) (lf 84672462880915)) (node (lf 131403519221927) (lf 8043681221830785957916) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849541) (lf 9372081014206750490710) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 7453124193896525578252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094462601) (lf 981891932425502760) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825655861) (lf 7527046293573482151976) (lf 3825655861) (lf 3825655861)) (node (lf 14027399313) (lf 1071945231396356108) (lf 14027399313) (lf 14027399313)) (node (lf 17114652855) (lf 6125012668180596998164) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 129753513033766) (lf 11208417415)) (node (lf 8191210140627843104918) (lf 7527091316375616405520) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 466993) (lf 8043735273822407524396) (lf 466993) (lf 466993)) (node (lf 14832804045) (lf 891802896977936420) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980976582788) (lf 3350935) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 128104984289445) (lf 6346391615862070296604) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745221) (lf 9372080996614564446262) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1157562556744679498) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288703017) (lf 7379454321087469649950) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 725156514947497992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 882782497342373900) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 6107144219) (lf 918841538850160698) (lf 6107144219) (lf 6107144219)) (node (lf 16711622837) (lf 8855247895680004816936) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1157536164438687758) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 7453232285785140805654) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 110511187370119) (lf 3293461) (lf 108864805060676) (lf 110511187370119)) (node (lf 160532187643941) (lf 5829873772398985314328) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105521) (lf 7822320302841473335342) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 11141390374) (lf 8523603999) (lf 8523603999))) (node (node (lf 113810124955783) (lf 3293511) (lf 113810124955783) (lf 113810124955783)) (node (lf 1417261) (lf 7379454319987958022172) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 8855365006862502707272) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621361843598065704) (lf 630578717978099720) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 47832447000599) (lf 3383707) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 8043591150937750011934) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 909815644542287880) (lf 131405666967695) (lf 131405666967695)) (node (lf 111225898279995991730552880) (lf 81373390077966) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 981871590655615122) (lf 6198790635077291409424) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 7822338313941447966760) (lf 16845856923) (lf 16845856923)) (node (lf 8120901717) (lf 1062938032678469652) (lf 8120901717) (lf 8120901717)) (node (lf 138555311210682) (lf 9224110711864247484442) (lf 138555311210682) (lf 138555311210682)))) (node (node (node (lf 7379454317793767399556) (lf 3408159) (lf 130857453863016) (lf 7379454317793767399556)) (node (lf 1324087980348211239) (lf 7379454317788934766616) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111478853765) (lf 7527091336166825705524) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 141303082745906) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 82208726765350394861289480) (lf 3424599) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 15906218125) (lf 7527082315773431414812) (lf 15906218125) (lf 15906218125)) (node (lf 119860459299010) (lf 9298239989218691383372) (lf 119860459299010) (lf 119860459299010)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 878294296783290396) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163456660) (lf 7600977379558972555294) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7583965263) (lf 1157515273583230988) (lf 7583965263) (lf 7583965263)) (node (lf 16711852213) (lf 909805195020877838) (lf 16711852213) (lf 16711852213))) (node (node (lf 85837127663781805736230924) (lf 6862900443329807499280) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9298275998224501112872) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 10805755926) (lf 67626206978075) (lf 67626206978075)) (node (lf 2089087) (lf 8560199061995336056858) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 13221601413) (lf 2105599) (lf 108862657576996) (lf 13221601413)) (node (lf 86441664369572614550798358) (lf 6715398548333900709904) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 7600959372857044434988) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 1157552657918656538) (lf 8389369947) (lf 8389369947))) (node (node (lf 95117487743109) (lf 3359023) (lf 95117487743109) (lf 95117487743109)) (node (lf 89462576903014139050622984) (lf 9371765728147973521432) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8486466157489772093634) (lf 7822320307239519846454) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906709733) (lf 1157552660871446598) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226767) (lf 8043708243428550230044) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849485) (lf 9298276037806919712880) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135039063399170220) (lf 81373255860236) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 119309428007061) (lf 918841537910636588) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 6715398561528040243240) (lf 3825639465) (lf 3825639465)) (node (lf 51132995510293) (lf 1157506477624295438) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654621610166) (lf 8781388850795878055956) (lf 139654621610166) (lf 139654621610166)))) (node (node (node (lf 1122313) (lf 3211529) (lf 13153894450) (lf 1122313)) (node (lf 270367) (lf 7379535378184181071888) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 9372026947921477763116) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 17248321572) (lf 14832738461) (lf 14832738461))) (node (node (lf 5301739535) (lf 3473729) (lf 5301739535) (lf 5301739535)) (node (lf 128105521160329) (lf 6862900449926877265948) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 8043708259921224646714) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 17248911468) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525670533) (lf 3506553) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583703081) (lf 7379472335485979164702) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556295) (lf 1157506477221642248) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407143362735) (lf 1044912086343630860) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 50031738740763) (lf 963880284506996808) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 7896026211044618059816) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1157552657113350158) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 107762206408726) (lf 2056315) (lf 2056315)))) (node (node (node (lf 92919001325701) (lf 3375385) (lf 130855037943876) (lf 92919001325701)) (node (lf 125905692598437) (lf 8043483061248158040088) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7822338317239982850094) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 1157552658723962918) (lf 14967070879) (lf 14967070879))) (node (node (lf 927828394321764486) (lf 3162443) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11068532865974057410596) (lf 6420241642551826022428) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8560262142083443769540) (lf 9371909869724328706120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 9224011622776840503304) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1252047979033116695) (lf 878285499884830736) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 33538661834789) (lf 8043600158137004769310) (lf 33538661834789) (lf 33538661834789)) (node (lf 131406606491851) (lf 1044923633363648520) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192074449) (lf 6125012664882062114830) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1286173) (lf 6715299469142098378768) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 9298077839840896450600) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 725164212468531222) (lf 8120901657) (lf 8120901657)) (node (lf 68727732019261) (lf 91269800181786) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 221199) (lf 3227941) (lf 137454926381166) (lf 221199)) (node (lf 100617059377319) (lf 7895963151853741735960) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 7527109350565335220276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105567) (lf 1157533969039278148) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849055752) (lf 3375457) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 130303739076749) (lf 8043600157037493141532) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9372081008709192351820) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441600868428) (lf 9127215112) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 7896026205551489900690) (lf 954870333855924252) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 34638307581975) (lf 8043708244528061857822) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448785) (lf 141296639819788) (lf 5436448785) (lf 5436448785)) (node (lf 138555109966004) (lf 1071934784022134798) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 121506572230797) (lf 6641584550441164013584) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 7527055302971760164908) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 1062938032812687382) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889002893577273406) (lf 137449289236506) (lf 14093889002893577273406) (lf 14093889002893577273406)))))) (node (node (node (node (node (lf 1597573) (lf 17114816703) (lf 8560036937906308562980) (lf 1597573)) (node (lf 17044242358287) (lf 7600815242275805528080) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 7822230229749414133804) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 738678859909857306) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 1946296333) (lf 3227943) (lf 1946296333) (lf 1946296333)) (node (lf 127005875364007) (lf 6715398552731947221016) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 7896107282434980642868) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 1044942876494856260) (lf 1810593) (lf 1810593))) (node (node (lf 114908697043081) (lf 3514795) (lf 114908697043081) (lf 114908697043081)) (node (lf 61026049777679) (lf 8043618171436002656284) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 9298276019115222040654) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 111059801817096) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13745439023113) (lf 981891931754414110) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639143) (lf 9150566932148176764958) (lf 12416639143) (lf 12416639143)) (node (lf 14027448521) (lf 909815644810723340) (lf 14027448521) (lf 14027448521)) (node (lf 17114800359) (lf 9224281842053018107918) (lf 17114800359) (lf 17114800359)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 130852890460196) (lf 9597689991)) (node (lf 122606218076303) (lf 9371729694952907980816) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 7822338316140471222316) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 747687700647411745) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 3424565) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447402149) (lf 9371846792941266337816) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 7896134305132256542774) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 13557047370) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 88519813898248) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 84671790792716) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7969822190145161576584) (lf 900827139535339566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 88520215904270) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693423836756508728) (lf 111060607123476) (lf 1693423836756508728) (lf 1693423836756508728)))) (node (node (node (lf 1188972293469110281) (lf 3375377) (lf 13556596786) (lf 1188972293469110281)) (node (lf 1319069) (lf 9371846788543219826704) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7822230230848925761582) (lf 1548465) (lf 1548465)) (node (lf 8523604059) (lf 1157562554194542628) (lf 8523604059) (lf 8523604059))) (node (node (lf 43433863667727) (lf 3195205) (lf 43433863667727) (lf 43433863667727)) (node (lf 8560118009301034123400) (lf 7895918118056491204636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 9298140900131284402234) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 1157554862176436328) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7822230220957885309074) (lf 3391869) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16174686383) (lf 7600842271570151194654) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 747686057956655112) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788145326) (lf 111060070252556) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 120407060603027) (lf 981896882039767116) (lf 120407060603027) (lf 120407060603027)) (node (lf 11585104751533025091610) (lf 7600959370658021179432) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14430036119) (lf 725164212334313492) (lf 14430036119) (lf 14430036119)) (node (lf 69827243499579) (lf 129752439291926) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 110512261177481) (lf 3522841) (lf 130855172161606) (lf 110512261177481)) (node (lf 1026919682631073957) (lf 7600770210677578252312) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178125984563269) (lf 9371900848231422787630) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 107762944606258) (lf 14966972575) (lf 14966972575))) (node (node (lf 9346855575561) (lf 3490125) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686285) (lf 9371720694350722990108) (lf 11879686285) (lf 11879686285)) (node (lf 8560262142083443753096) (lf 9372062992111659581512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 7231862342004387381256) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 100615985504407) (lf 954870333050617872) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608667668) (lf 8043618172535514284062) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 131406606491791) (lf 725157614727577612) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107209818288) (lf 738668407570071566) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 51129237069837) (lf 5829873768000938803216) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 7896161319033439420456) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 1157516373765963798) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025498287898684) (lf 1044919782925025306) (lf 14020102025498287898684) (lf 14020102025498287898684))))) (node (node (node (node (lf 106662426886276) (lf 17114587327) (lf 11006263332) (lf 106662426886276)) (node (lf 52228882915343) (lf 6420241635954756255760) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 7822239236948668891180) (lf 4228243487) (lf 4228243487)) (node (lf 1126021967399051418) (lf 882794047985975322) (lf 1126021967399051418) (lf 1126021967399051418))) (node (node (lf 5167620109) (lf 3424553) (lf 5167620109) (lf 5167620109)) (node (lf 1035927981531652230) (lf 6715425574329711493144) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211393167559) (lf 8855355988668131672116) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105553) (lf 1071964470836232225) (lf 2105553) (lf 2105553))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 9371783744745506291740) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 9372062998708729348180) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 137448081276936) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84628054252200188107194376) (lf 900827139132686376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292311) (lf 9372080983420424912926) (lf 12819292311) (lf 12819292311)) (node (lf 16174948557) (lf 1157552656979132428) (lf 16174948557) (lf 16174948557)) (node (lf 16711999671) (lf 137448483930126) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 108862791794726) (lf 10134610055)) (node (lf 122608365592719) (lf 7822230214356251344912) (lf 122608365592719) (lf 122608365592719)) (node (lf 516145) (lf 9371864818334892130348) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 90170758414372) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828891648401540) (lf 3506487) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 128105521160359) (lf 9372062965723380514840) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 9371927874227233570870) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 1071967772794011722) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283283) (lf 3506545) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719405) (lf 9372080982320913285148) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 141300800765985) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648379043718479918) (lf 90169349013516) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 32437673631771) (lf 981891933230809140) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 7527082322370501181480) (lf 16711622839) (lf 16711622839)) (node (lf 14832803989) (lf 891801246435426318) (lf 14832803989) (lf 14832803989)) (node (lf 2040041) (lf 84672461881366) (lf 2040041) (lf 2040041)))) (node (node (node (lf 92918464454791) (lf 3490065) (lf 15838576690) (lf 92918464454791)) (node (lf 29140078370853) (lf 9298275985030361579536) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515681) (lf 7822239238048180518958) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 891803996489564198) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938927759) (lf 3162439) (lf 96217938927759) (lf 96217938927759)) (node (lf 1425580) (lf 9297870667660967264284) (lf 1425580) (lf 1425580)) (node (lf 128107132035269) (lf 7822338331533634011208) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 1157555961956515948) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 11879653521) (lf 7379508364282998194206) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967755) (lf 1157532865501102088) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946257) (lf 130851279847436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 120409073901723) (lf 1144046259834699888) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 8855337967672552390696) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 10805739540) (lf 8120901719) (lf 8120901719)) (node (lf 139654890217690) (lf 90170288537626) (lf 139654890217690) (lf 139654890217690)))) (node (node (node (lf 7379454313395251101828) (lf 3490077) (lf 130855440597066) (lf 7379454313395251101828)) (node (lf 1368103) (lf 6641584554839210524696) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9298276001523035996206) (lf 125907840344261) (lf 125907840344261)) (node (lf 778321) (lf 2105394) (lf 778321) (lf 778321))) (node (node (lf 44531361898505) (lf 3490133) (lf 44531361898505) (lf 44531361898505)) (node (lf 15906218149) (lf 8855220867485170778140) (lf 15906218149) (lf 15906218149)) (node (lf 1486237360290627659) (lf 9371900864724097204300) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052579047833768) (lf 7231871349203642138632) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 118209782161559) (lf 954870333587488792) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 9371783745845017919518) (lf 103915996881045) (lf 103915996881045)) (node (lf 8781650092566125297806) (lf 1157507577001721868) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980582629) (lf 91268994875406) (lf 16980582629) (lf 16980582629))) (node (node (lf 85837127537679366701088780) (lf 9371648630159615164432) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685107373) (lf 8855419032465845207080) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 1157533965952270358) (lf 14564270233) (lf 14564270233)) (node (lf 16980484317) (lf 9224254827052323602458) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 13221568645) (lf 1056893) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 52231030431767) (lf 7822194185559232315408) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325103) (lf 8043618180232095678508) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 10805788698) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3457325) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727649128487) (lf 7527091320773662916632) (lf 57727649128487) (lf 57727649128487)) (node (lf 127008023109831) (lf 9372026952319524274228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 13288874054) (lf 1876163) (lf 1876163))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 9371846795140289593372) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 9150666044325327929434) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399366860) (lf 78074720927756) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 119307280507017) (lf 1135014319756378152) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655849) (lf 7822194198753371848744) (lf 3825655849) (lf 3825655849)) (node (lf 16174948497) (lf 1157555955514064908) (lf 16174948497) (lf 16174948497)) (node (lf 17114521783) (lf 84672327663636) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 130853024677926) (lf 13355901063)) (node (lf 8191210140627843104910) (lf 7822239221555506102288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056825) (lf 9371900847131911159852) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 909817295487451172) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3375425) (lf 1171471) (lf 1171471)) (node (lf 101716168319113) (lf 6420178592157042720796) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 8043681238323460374586) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 15570575464) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3424633) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288702993) (lf 7895963155152276619294) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1157502079175065608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735759) (lf 891789696731332620) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738724379) (lf 981891933633462330) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416524441) (lf 7379517376979811090472) (lf 12416524441) (lf 12416524441)) (node (lf 48934106488855) (lf 10805690382) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711884985) (lf 91269531746326) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 110512261111943) (lf 3326229) (lf 111063828348996) (lf 110512261111943)) (node (lf 160532187676709) (lf 6346382606463792283672) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105505) (lf 8855337970971087274030) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 11141128230) (lf 14967070935) (lf 14967070935))) (node (node (lf 113811198697607) (lf 3342663) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538124849165) (lf 8043537106642709839900) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 9150512912042392404040) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 76974940848136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 6863008537417445982238) (lf 3959857203) (lf 3959857203)) (node (lf 122609439695047) (lf 1157536164036034568) (lf 122609439695047) (lf 122609439695047)) (node (lf 111225898279994892218925104) (lf 9224038647673139658766) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 981886983952629915) (lf 6346364587667236257808) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1126004373065261210) (lf 7896125290236420390952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 1157554856539291668) (lf 5973385241) (lf 5973385241)) (node (lf 139654822838458) (lf 747682203894595610) (lf 139654822838458) (lf 139654822838458)))) (node (node (node (lf 122893) (lf 3490079) (lf 137454523727976) (lf 122893)) (node (lf 161631296618535) (lf 7527028270378879615000) (lf 161631296618535) (lf 161631296618535)) (node (lf 117111747289221) (lf 7822239241346715402292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 891820483057057825) (lf 1827037) (lf 1827037))) (node (node (lf 82209907356971112272592904) (lf 3490135) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 97318390243469) (lf 8043591149838238384156) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593516738) (lf 9372026965513663807564) (lf 119860593516738) (lf 119860593516738)) (node (lf 68727060930605) (lf 882780298319118344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 878296495806578716) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 8043699237328807100446) (lf 1499191) (lf 1499191)) (node (lf 5436465169) (lf 747686058225090572) (lf 5436465169) (lf 5436465169)) (node (lf 16980418741) (lf 9529868302) (lf 16980418741) (lf 16980418741))) (node (node (lf 86322065875085) (lf 7379409277394614468624) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 9372062974519473537064) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 17248206870) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243663423) (lf 127553684439066) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 11074183301) (lf 2105597) (lf 8560181053094384680996) (lf 11074183301)) (node (lf 86441664369572614550798350) (lf 7379481334988652527632) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292319) (lf 7822320301741961707564) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1062938033081122842) (lf 6241869853) (lf 6241869853))) (node (node (lf 95118293082253) (lf 3162419) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347826477860678565896) (lf 8043618169236979400728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7896134315035445444742) (lf 7896107283534492270646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908965) (lf 1157554859894734918) (lf 1908965) (lf 1908965))) (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 8043735265026314502172) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 9372063014101892137072) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 8559955859918876213260) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 119309428007049) (lf 954870334929666092) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 1531274456747122756) (lf 725162012908371982) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 139654621479094) (lf 91269397528596) (lf 139654621479094) (lf 139654621479094)))) (node (node (node (lf 22541666230281) (lf 3293449) (lf 909835981346619442) (lf 22541666230281)) (node (lf 270365) (lf 8043618164838932889616) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9372062976718496792620) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 1044925284308811812) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603766799) (lf 3506497) (lf 25840603766799) (lf 25840603766799)) (node (lf 6789194545579406164104) (lf 7379409283991684235292) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 8043735281518988918842) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892551) (lf 15973228654) (lf 1892551) (lf 1892551))) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703057) (lf 7822194193255813709854) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 725162012505718792) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773255855) (lf 1062926485121548300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6107389979) (lf 981894683016511560) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487963) (lf 9371765736944066543656) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384919) (lf 1157554856136638478) (lf 14564384919) (lf 14564384919)) (node (lf 8523849851) (lf 108861718052886) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 110511187370117) (lf 3408153) (lf 137452107808836) (lf 110511187370117)) (node (lf 99517145063557) (lf 6198817661073102192664) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 8855355985369596788782) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 1157554857747251238) (lf 14967038159) (lf 14967038159))) (node (node (lf 927837190414786694) (lf 3195211) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11068532865974057410572) (lf 6715389547731715719196) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7969930299079227113608) (lf 8855419050058031251528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 6051198663690790535176) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 87421443301523) (lf 878288798419763216) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661834773) (lf 9371765731446508404766) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609439694991) (lf 1157552656710696968) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192074417) (lf 693632411296284686) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944730714125) (lf 7379382255796850196496) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107771) (lf 9371864816135868874792) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 1157509776696098838) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227553884) (lf 8781397861293667696666) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 614415) (lf 3309861) (lf 614415) (lf 614415)) (node (lf 96218610196615) (lf 8855193843688383250456) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 8043618184630142189620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826977) (lf 909834887673495620) (lf 1826977) (lf 1826977))) (node (node (lf 79724190736521) (lf 3408225) (lf 79724190736521) (lf 79724190736521)) (node (lf 8707709976289488437388) (lf 9371765730346996776988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 8855419053356566134862) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639378441600868396) (lf 1062924286098292744) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437260579666835947558) (lf 8855364983772758523934) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 7583965257) (lf 882794047046451212) (lf 7583965257) (lf 7583965257)) (node (lf 138555109834932) (lf 107761669537806) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 8117288054694580748428) (lf 6715371526736136437776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091037) (lf 7822203208151649861676) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 1157554856673509398) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186097745982) (lf 747687701452734500) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))))) (node (node (node (node (node (lf 1204359) (lf 140204578824383) (lf 8781397866791225835556) (lf 1204359)) (node (lf 34636696870935) (lf 7822176171160722800656) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 9371756731943835041836) (lf 4228309039) (lf 4228309039)) (node (lf 138003407790235) (lf 747686059164614682) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 3020038157) (lf 3309863) (lf 3020038157) (lf 3020038157)) (node (lf 819750800968704134) (lf 7379481339386699038744) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179225630408775) (lf 9371846808334429126708) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 1044942874347372612) (lf 1777873) (lf 1777873))) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 61027123585039) (lf 8855274910680699322396) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344237589254090412032012) (lf 9372081009808703979598) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 127552476479496) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 84626873552489231146975240) (lf 878296496611885096) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416639127) (lf 9298140884738121613342) (lf 12416639127) (lf 12416639127)) (node (lf 16174948559) (lf 10805673996) (lf 16174948559) (lf 16174948559)) (node (lf 17114800343) (lf 127552879132686) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 10134560903) (lf 3252619) (lf 137449960325156) (lf 10134560903)) (node (lf 122608365592731) (lf 6715425569931664982032) (lf 122608365592731) (lf 122608365592731)) (node (lf 9371806279240076607646) (lf 7896125292435443646508) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 747687708901818404) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552966797) (lf 3506485) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 9371864807339775852568) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964805) (lf 9371873831031705026614) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 17248632906) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458745999) (lf 9371927859933582409756) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 88520082333708) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 8559982881516640485388) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7969822190145161560200) (lf 900827139937992756) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639157) (lf 9371729708147047514152) (lf 12416639157) (lf 12416639157)) (node (lf 14564368533) (lf 882794047180668942) (lf 14564368533) (lf 14564368533)) (node (lf 1693423836756377656) (lf 127553281785876) (lf 1693423836756377656) (lf 1693423836756377656)))) (node (node (node (lf 1188989886728896521) (lf 3408145) (lf 1044946171204288562) (lf 1188989886728896521)) (node (lf 1319065) (lf 9298077826646756917264) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9371756733043346669614) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 882796790993436705) (lf 6376087583) (lf 6376087583))) (node (node (lf 87420906365063) (lf 3227973) (lf 87420906365063) (lf 87420906365063)) (node (lf 8560118009301034107016) (lf 8043492070646436053020) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 9371927876426256826426) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 1157555961688080488) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7822230218758660702340) (lf 3416479) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 61029271330831) (lf 88519813251080) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144045712428351662) (lf 9224281840953506480140) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 120409073885339) (lf 1144026468625399884) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107355) (lf 7822320299542938452008) (lf 12685107355) (lf 12685107355)) (node (lf 999917878962077846) (lf 747686058761961492) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140204713140411) (lf 130851950936086) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 110512261243017) (lf 3391773) (lf 137452242026566) (lf 110512261243017)) (node (lf 1026915284316102788) (lf 7895918115857467949080) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521434181) (lf 9150666020136072118318) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 108862456250418) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854093) (lf 3359055) (lf 26939175854093) (lf 26939175854093)) (node (lf 15906250925) (lf 6715398554930970476572) (lf 15906250925) (lf 15906250925)) (node (lf 1663051) (lf 9372081006510169096264) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 7305649318299359805448) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118208171548823) (lf 1135014318145765392) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973625493) (lf 8855274911780210950174) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092566125297862) (lf 725160913262510092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445818464106941382832) (lf 7231862345302922264590) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 33537050976269) (lf 6862891436130552741904) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107757) (lf 8043735271623384268840) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 88520752775190) (lf 16711885013) (lf 16711885013)) (node (lf 16980599021) (lf 1062934181702942746) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 9463472261) (lf 9445881521099197104318) (lf 1044925280483164196) (lf 9463472261)) (node (lf 52231030431771) (lf 6715389541134645952528) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 7896026213243641315372) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 891801247240732698) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 5167751181) (lf 3457321) (lf 5167751181) (lf 5167751181)) (node (lf 1384489) (lf 7379508360984463310872) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9371864822732938641460) (lf 127007486189767) (lf 127007486189767)) (node (lf 1712289) (lf 1071964472111644740) (lf 1712289) (lf 1712289))) (node (node (lf 10403094675) (lf 3309929) (lf 10403094675) (lf 10403094675)) (node (lf 11879702671) (lf 7527172387765978988572) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323595) (lf 9372081013107238862932) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 5682236762817187397644) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84122774184073) (lf 918841537642201128) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282290327) (lf 6715389554328785485864) (lf 12282290327) (lf 12282290327)) (node (lf 14027432081) (lf 1062938032141598732) (lf 14027432081) (lf 14027432081)) (node (lf 16711868599) (lf 9224416950041839468558) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 111061815083046) (lf 11208351879)) (node (lf 7010483411371519295630) (lf 9371756716550672252944) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 499769) (lf 7822347323339725979692) (lf 499769) (lf 499769)) (node (lf 16980353243) (lf 882795691481792545) (lf 16980353243) (lf 16980353243))) (node (node (lf 918828892453732493) (lf 3522871) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104447402121) (lf 9372080980121890029592) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 9372026953419035902006) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1157555959674814538) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719377) (lf 6715371534432717832222) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 141302814277665) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740299874350) (lf 747674507313201164) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 50029859676187) (lf 1144021519816441908) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 7822230227550390878248) (lf 12416622761) (lf 12416622761)) (node (lf 14295802005) (lf 1157533965415399438) (lf 14295802005) (lf 14295802005)) (node (lf 2040025) (lf 7453223278585886048278) (lf 2040025) (lf 2040025)))) (node (node (node (lf 110510650499207) (lf 3522833) (lf 15972810802) (lf 110510650499207)) (node (lf 1315079681447624741) (lf 9372062961325334003728) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105529) (lf 9371765740242601426990) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 909818394999078950) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198713999) (lf 3211591) (lf 113811198713999) (lf 113811198713999)) (node (lf 1523884) (lf 9371657643955939688476) (lf 1523884) (lf 1523884)) (node (lf 114912455598217) (lf 9298077857433082495048) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361844068098088) (lf 1126029660020228204) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174686377) (lf 7527082316872943042590) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 891801246032773128) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991999184944) (lf 137448349712396) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 120409073868947) (lf 1144052856904466556) (lf 120409073868947) (lf 120409073868947)) (node (lf 16845889723) (lf 9371846801737359360040) (lf 16845889723) (lf 16845889723)) (node (lf 5973401625) (lf 17248190484) (lf 5973401625) (lf 5973401625)) (node (lf 139654890217658) (lf 8560027925209495666714) (lf 139654890217658) (lf 139654890217658)))) (node (node (node (lf 7379454317793297612932) (lf 3522845) (lf 137452510462026) (lf 7379454317793297612932)) (node (lf 30239724216359) (lf 6715371531134182948888) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 9372080992216517935150) (lf 112713432342661) (lf 112713432342661)) (node (lf 761945) (lf 127554154201138) (lf 761945) (lf 761945))) (node (node (lf 44531361882121) (lf 3539285) (lf 44531361882121) (lf 44531361882121)) (node (lf 12684992653) (lf 6862999529118679597084) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 8855419052257054507084) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052578913616040) (lf 7305658325498614562824) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 100615985488019) (lf 981891931351760920) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058213) (lf 7896107270340352737310) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125265038) (lf 725164211797442572) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980582613) (lf 882783596854001678) (lf 16980582613) (lf 16980582613))) (node (node (lf 85837127663781805736280084) (lf 6198817656675055681552) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 9298239969427482083368) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 909815645481811990) (lf 16711884953) (lf 16711884953)) (node (lf 16980484285) (lf 108861986488346) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 10000375941) (lf 1056889) (lf 8781532974780047196196) (lf 10000375941)) (node (lf 86440483642843358226989070) (lf 9371720687753653223440) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325087) (lf 9371783753541599313964) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 17248239642) (lf 6241869909) (lf 6241869909))) (node (node (lf 42334217805837) (lf 3506477) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 7600878297068635340824) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393151111) (lf 9372080995515052818484) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 17248600134) (lf 1892547) (lf 1892547))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745419407) (lf 8043699236229295472668) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 9372026973210245202010) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399366828) (lf 8781289767206029213708) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 101715094446217) (lf 1144021519011135528) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 7895981175048344272936) (lf 3825655833) (lf 3825655833)) (node (lf 1744981) (lf 1125988426924900364) (lf 1744981) (lf 1744981)) (node (lf 15503909047) (lf 9224065672569438814228) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 137450094542886) (lf 13356032135)) (node (lf 8191210140627843072142) (lf 7896026197850478526480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 9371909854331165917228) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1157536165915082788) (lf 14832803997) (lf 14832803997))) (node (node (lf 2080514063) (lf 3408193) (lf 2080514063) (lf 2080514063)) (node (lf 128105521160357) (lf 6641539521041959993372) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 8043699252721969889338) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958119) (lf 17248878696) (lf 1958119) (lf 1958119))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703085) (lf 8043537107742221467678) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 725157614459142152) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 909804095509250060) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3959676955) (lf 918844288233209928) (lf 3959676955) (lf 3959676955)) (node (lf 16711622825) (lf 7527091329569755938856) (lf 16711622825) (lf 16711622825)) (node (lf 1540282755513507862) (lf 17248141326) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 16712016057) (lf 909809593067388950) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 92918464454789) (lf 3293463) (lf 127556503011396) (lf 92918464454789)) (node (lf 99517413531813) (lf 6862891440528599253016) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9150485876150976970798) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 17248337958) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198828687) (lf 3457353) (lf 113811198828687) (lf 113811198828687)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035209) (lf 7896161336625625464904) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 639585917232857096) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1252030385236410391) (lf 3506559) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1378133375436881971) (lf 7379517371482252951582) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131405532717255) (lf 10805641224) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107241) (lf 82472901722126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 981886983818403986) (lf 6420151563962208682000) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124085) (lf 8043699242826365239336) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 1157555956050935828) (lf 8120901705) (lf 8120901705)) (node (lf 2072701) (lf 7231871359099246788634) (lf 2072701) (lf 2072701)))) (node (node (node (lf 221197) (lf 3178789) (lf 130857722298476) (lf 221197)) (node (lf 161631833489447) (lf 7600815246673852039192) (lf 161631833489447) (lf 161631833489447)) (node (lf 125907840311429) (lf 7896026217641687826484) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827033) (lf 891820489163980868) (lf 1827033) (lf 1827033))) (node (node (lf 82209907429036952849072140) (lf 3539287) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 130304007577741) (lf 6863008536317934354460) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 9298276018015710412876) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 891787497708077064) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6715326495144419672198) (lf 878304192388087836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 9371864810638310735902) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448841) (lf 1157516373094875148) (lf 5436448841) (lf 5436448841)) (node (lf 15369674933) (lf 1044913185855258638) (lf 15369674933) (lf 15369674933))) (node (node (lf 121506572230805) (lf 8043492064049366286352) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091061) (lf 9372080988917983051816) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 1044923634303172630) (lf 67626341195803) (lf 67626341195803)) (node (lf 14093889002893577404510) (lf 129752707727386) (lf 14093889002893577404510) (lf 14093889002893577404510))))) (node (node (node (node (lf 13221666949) (lf 2105593) (lf 111061680865316) (lf 13221666949)) (node (lf 86441664369572614550765582) (lf 7527055287578597376016) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325175) (lf 7896107278036934131756) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 1157554856941944858) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479126669) (lf 3195187) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824421) (lf 7527172385566955733016) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 9371846809433940754486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 1071965573770756166) (lf 15638241477) (lf 15638241477))) (node (node (lf 1243039680132481045) (lf 3211631) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16040452239) (lf 8043744272225569259548) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323589) (lf 9372081028500401651824) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 6789122479188201341064) (lf 981891932693938220) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8120639541) (lf 7527055300772736909352) (lf 8120639541) (lf 8120639541)) (node (lf 1531274456747122708) (lf 1157507577135939598) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 136354878636214) (lf 9932521492) (lf 136354878636214) (lf 136354878636214)))) (node (node (node (lf 40133852274697) (lf 3326217) (lf 13288128562) (lf 40133852274697)) (node (lf 270361) (lf 7527172381168909221904) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 1157552658589745188) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3522881) (lf 43432789811215) (lf 43432789811215)) (node (lf 8560118009301034123428) (lf 7526983236581629083676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 8043744288718243676218) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892519) (lf 17248927854) (lf 1892519) (lf 1892519))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 8043555122140730982430) (lf 11879702701) (lf 11879702701)) (node (lf 61029271330891) (lf 1157507576733286408) (lf 61029271330891) (lf 61029271330891)) (node (lf 1144046262788341966) (lf 1071933684510507020) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 87421711769747) (lf 1135017070347386952) (lf 87421711769747) (lf 87421711769747)) (node (lf 67624059232283) (lf 7379535391378320605224) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038151) (lf 1157555955648282638) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 111060741341206) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 110512261111941) (lf 3424537) (lf 111063962566726) (lf 110512261111941)) (node (lf 99517413499013) (lf 6641539518842936737816) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 9298077843139431333934) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1071947981584711718) (lf 17114587351) (lf 17114587351))) (node (node (lf 927837191354318991) (lf 3293515) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11068532865973856010252) (lf 7822194192156302082076) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 9298239987019668127816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 693629112761401352) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 100615582834835) (lf 878294295977984016) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 7600896314765679738910) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405532717199) (lf 1157554855733985288) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191877809) (lf 7453178238191565750286) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537051025429) (lf 7526956208386795044880) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074925) (lf 7822347321140702724136) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 738678859641421846) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227553852) (lf 882790193923768346) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 614427) (lf 3326245) (lf 614427) (lf 614427)) (node (lf 127005338443943) (lf 9371702677753190219800) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 7527172400960118521908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810649) (lf 1157536168062566468) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015049) (lf 3440993) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 7600896313666168111132) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 9150666037728258162766) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639371844329504812) (lf 107761266884616) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7896026205551489900678) (lf 1135014318951071772) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579666835947542) (lf 8043735266125826129950) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 5436416017) (lf 882782501436162060) (lf 5436416017) (lf 5436416017)) (node (lf 136354744402100) (lf 9224254820455253835790) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 8117414157133615939732) (lf 6862945479326081286160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228341815) (lf 9371729710346070769708) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139035) (lf 1071945232067444758) (lf 138003542139035) (lf 138003542139035)) (node (lf 14093889002892771967038) (lf 7231871364596804927524) (lf 14093889002892771967038) (lf 14093889002892771967038)))))))
set_option maxRecDepth 524288 in
private def p35390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc1d183a5128a25345de8a9b105a20cc492886d0eaa07cc2be85810106327c51c80670215462e8c381151042207438a871722e21bc440d881f196232bc408918b0f5624cc49a893b105a20bc4198945124e218c8c78a9b047e063401d917d1472464619e85810ea9463e40e881b19662044098812f195231e4310918d87c61f928c5c3a5073e2a6c0978c78a30f208440e87150e2e206c34184550892461c8c4cafd014e080a8c3d1710de2206c40f8cb1104232bc40e8cb310221a2422a844f0c520fa43f29185128a10cc1d183a5105a2ef454d8925034e1d54033857d193d46161f486290f561f948c1c9332303251c4a2517d8d1a1154229917ca2ff4264373517d8142042a8bdd17708d145e61ac877aa2ef232c8bacaed04a920ae74b8276849f38fc744882b049d232643e887f91f22322415c87f105611a28b9c6d70d3145c640d881f1962208465789b1103a1a3434486c30d8e1b145de8c9f0d461c5c38a877922da11ac26d516f926e2522432c83510c945b640f881d08a6113c34c877b0d82095c15f516b86e21dea8b4c5af0ef1459e3e18e22a2cb329c3288b5ca2c718a40f95161a1a624ca8afc46b0ef145763448455089e068c01381a6a2b71a0c22a84490406043c10051598892110442883d4a2af0a4c5f851558d6e1cfa8a9c6b90945454634686890036003c272514f808e42ae4408839927e20e2444c889215612228a6c6a32297208440e8714a2930d1c12b82bca28f205c2e686410ce5128e22d84a2a267162c899511ba23607ca87cd0f90589448e33d881b224545162c2800d224a116426e5143888219ec11a41c383860032386c70d0d31444633991110b41450633991410ff51ffe33987ff2283254447d513f87ea091409481c503fd43e61a390f9058544f612283ef0826115a89dc6a104d144ce23584dca24f11642c286572266449c34884ef0bca12023b4c8210b221da289cc27d057936066be8d8108ad44de36b86db0d3144d64108768a26718ac3168480a263043c0a0512f916e10da896c74b0e59449e2c291270d2144ae22c847ea2131fec8848436a253095c1635127897e15a2892c45b09220032891c7410add00e601c8798a24320d4483511f8f5244764178934a23719cc433894711f92e6e5de840f173543a687481eaa23310dc16c88b7222f251c44951158d3a1202889c2450c76029c100511191fa443e4a388e8920720cc4818672a21b19dc2b448e58c4a1be4170850b112e2414472510b872610dc3ff9109916a25464a98950a20f13bc3055105928e228a881c2c5006e138a880c82d12661e9a87fc6c10d3143f62d78142a1f71afc34c50f98d5609aa6b9cd731ae2115a87bc24721c21a2422b50f583e60d9443490f3926e2292878c6b50d3143be34d8698a1db0fcc1a38456833f091c0cf50eb848608ba874c86d086e20cc45e4dc79b8e372422b50e786ce0a8413450e58d521a62871c2470bda0692870c2470349437e1218417045d00e634b86bf0d7a00e400650dd8d721a6286ac3e921a9436e35b8698a1b3117427a50d790021adc3d044e989d2141a24dc45b09351ffe40987fea1ab2054314843703e622dc869c94710cd434621b8929125622ea867c9471249433622c84c10935432e17580a8a1931aac34c48f192a623c2489c93f1225431e1b8826aa18b1af43cf50c38d0619ec0e5860ca183208440e881b18de31ac3798c60a17f1a343418027001a005485ec00f0a6942ee22984490042006c17e50b99c76121a85bc8f911a542d601280daa16709d4858c2531d2f425c440482b9056232a428c8511036208474b86b70e813a5e17f8e96a15f20ac4444e9790a2207440d87cd1042207c341867b0d6e1cfc3cc879b0c1614dc2d983750aae09e474b90ad9112122c855c82b11a942a6410881f0dca1b9c252828f2143121c13a8e3b91a623e44434dcf802a0032428c81d103621443e64aed905621fa56bc45d0d31227622e801b0a2e1202428c8511cd9220e147826690a31a0c33d860b08ba207c40e881b21421a4c3e783bb1d7e385c3bc877b10a20dd41bc8df50d7a1ac43ce8e971d6e16cc44e8883110e20a44698489091612a429b8e8309e2145c03b8d88913b113c22482ff060a09bc1668db7005a2b5c1b982ed113a1d2c75d4ad7827e429244ece1710421a0c22a844906e2095c17581ff1b9e36240ee8ad69107385c410868308aa112413a828f05260a5c71d8d5906e2004c0ff8dcf04ce0b2417682eb1d7636243a581dd15d92146349881d103e1dec1ac8e1706ae227444f8823104a21444418693103a207c3bd83590ef2165c3588eb704f209dc17f8293059a38ec17583711b12426c6e750a7804e0032852c10d00194286341867b0c16117434c90a104da208440f881b0d1a1a24229844f0f32171475f8e970d3a1a8c35486ab057e3adc75d8e8309b638ec3a5829309522f32851c30504f14286136881f1036113c22083910f35427e2548486a13b006c006509b83ba048284cc6931042207c34686890d6613743775097927e21da84ac3730ef5424e07e802501b9237e47c88dea12300c4006508f919e2372846c93f1185422e016800ca1130094006508789f211a2842c81f103a1dea467c941119d420e4a08882a103208440d83190e8141fe35f879aa0fb1a34344848d09b5) (ReplayFast.packedGroup 6 0x20b4470850b0106024c57e85af0405313e40d8821195e2074659846319461bcc10a803b08661a3422a8453021203240658c4f194e1d143928ecc99571a3410a803b0d121e0c27186c316ba11cc22f881b104232bc2318ca30af2207465986f30c4a204465580830a162384471882d106224944a5875508621f923c1cb5d08e6117c219881b104232bc40e8cb308c6328c3798d310af2189410a803b103e32c44088453089e13043c18ec50d8e2ef416382c50d820a3465580830a16461c470882d11fa19cc74e916585d602b274ec81b0d1a11542298109019e03348b24cab9036118c651821500761a3422a845302163a7451c4b5d90362084657881d1966118c65186f3042a00ec219868d0d12115422984dd0f0632ac5ae810b1b2228e40498e9d02762bf25aecb5d19571a2434185b096bb085401d86890d1a13743c184e50d86206c4108caf103a32cc2318ca30de6463a3c1c81b104232bc40e8cb308c6328c3798215007610cc33d845508a6113c2248441006200d4249823721ee37f46558b5d02a22a6a231c2150076208440f868d0d12118c3c1846b09ca462684c917d8d3a1b9a3c1c81b104232bc40f8cb108c62ef436383a3042a00ec219881d196626c4408868d0d121a0c22a844f1952174c31087ab126620b447487830dea30448be8a39007a2a6c0d390e1022a04342d0845f0a6a1374052918a8f07206c40f8cb1104232bc2318bbd0d8e10cc762853f8d3a2092231c215007610cc40d89b1103e207434686890d061154229844f089214fc23186c309ca138c16382c508d611b4237803719521e0c1b88dd5034e2a6c08c818515fa37f40ff88c382220032231c53f08661a343418ec50db6209423584630a69209640f881d0ef1118e219853f051e13dc10a803b094a1a24341859708d644cc7458463118623144118825110220ec8c485b1231f206c40f8cb1103a32cc4d88811002e461c006812d025631e457e839f2309462610a84a50866206c01880370922011c6de8e5d194e0304138453f842a00ec219881b104232bc40e8cb30d1a1a2434186f5233630448be8a390a7e14d427284dd0106029405386c315fa45c4654874f230f085401d881b103e32c44d8868908aa113c2e685db19562a6c24981a7024e00323a7c81d103632cc1f48629104232bc2c0833d0482207c658881108aa1d3a8b8c81d103632cc1f48629104232bc2c0833d0482207c658881108aa174c3a7c7ab126624d4416882f10ce212447f81f101ee19cc0d4820d016a450c5ae453f90362084657881d19661bd4608919b042a00ec40f8cb110221a243418455089e112422f846b1952174c310853f0d861eac499882d11d2168408a81a7153604648c4453f903a206c659846b103e11b44108caf042a00ec37a8c1108a6113c8b882c6842b10cc40d881f19622084657881d19661a343448453089e1d3c36186c7177a08546af84e5058e1bd437986ad1822328c12b846b0f05085640d8821195e207c658874f0d8e2ef4361881d196620448c7806700aa019402f8a9b147208fc2ed8581042a328c31286f31d3a020c07d884710962134416883110662384480892d0a161424339875108be14fc653907d0f393a7640d8821195e207465986f3086626c46c880932345085640d8821195e207c658874f0d8e2ef40328a3900ce2a6c02f8055232a463c21989b10d1a1a0c10a853508d611b474e9187182202448d1cafd2343456c006518790362084657881f19621b1c5de8433103a114c22482fd22e3095c3c14e9d903a206c659881f0866208465784530892364437a87831822095c17e4215903620846578581103e32c42ed823f103a32cc04180fb108e2124425882d105e20c4433889310be22ec480818b042a2bf40538c110dea0f9c16e4215829a207440d8cb3102219ec22a84410c520fa433981f1086e08540d4823316b91d3e219881b104232bc40e8cb30d1a1a24341874f0dea1bcc6088ca3233645c48c38535010602840538a3915fa090419e862907d23a74423882d10ce467e0f981150b61467685f81a2a337206c4108caf103a32cc37a8c11103e32c44d8868908aa113c1d183a5073e46545de8a9b18f245240d390e1026600cc8525171903e20748b88d5d23271a743bc51719036207c6588ca90ba6207465988110f5624e4418888f126a20bc4248821195e1d3c3798ca30dea3044219868d0d06114c224918f1d3a14d417e846d04960a743c1825717793a7604180a1147209048b8474f8866206c40f8cb1104232bc4088d5f1d8a132c26a918f0e9e249c4178935232a3a7465485d30f553a7640d881f196210cc6af91951d8a132c26a8e8b1d3a12942cb91930b9a12248ccc467232f4234466519587460e945de80671535464e2198d5f1d8a132c26a881b104232bc8c7874f124e20bc49a881f196220443d5474f8866206c4108caf10221a34341867b0eaa1d3c2bc85730b021c7c6518ca7147214d407e856ea31f0cec19e8bbd00ca28e28c5c0350019461e219881b104232bc40e8cb308d6328c3798d5f09aa3b128b8c58101f510ce351881b103e32c4410881d0d121a0c38a84330ba6175c2ed8ca9193e2a6c23585b1026e1dea219d187022a45c4378881b103e32c44108caf103a32cc408868d08aa114c8c58afd047a18a41f491850fca)) (q (ReplayFast.packedGroup 6 0x115422090bb06e6049408a812d025204340358ced163237e411980fd0c460fa488d8b77042636ea85dc219229a1124229829d05fa020c22782c7103e206c67c882119ea0afc0148dd719a21b146978e3f0bae003c4e3800d103a33ec4088c8f0efa0f8c1cf835f0f563744499812b105a2c6443391629d9b086440f881b19f2208467a829d08a6113c16382bf0052375c66886c51c7e453422482fd001e271c006810f1ba20dcc7388e9d86be323a6ebd14d0892114c10c82fd1036020c01d881f19f2208467a881100ca019c5248aa704820cf42c080fb0bb60e94447c88f10910a7610c914d1036271c40f8cf9103a33ec4108cf508a6113c61686f51d8a1b143638cd117ba32c4163806500be29240598b19015a468210cd14d1036207c67c881d19f6208467a829d003208645ee86c71bae30b413386f50d423b126ebc2eb053934c6355826884330a74041824b1036207c67c881d19f6208467a8811043233442be86c51a6230b412b825b210934c619b86f507ce0b843aa90cf1125086640d821900ca375c5244307805a042210cc29d0032020c125881f103633e440e8cfb0d1211542278dd71492086458c80b10c520fa412b8c8f073e34c408a8117060d34c611e90f4912324dc43442198d1a114c22a8109016a0a7400c80830496453440d881d19f6208467a88110d121a0c2278449013a30b419b86f507ce34c46af82e10d56224444a826b106e20c41b888711296069c6ea81ff0fca2a9c0c281a90cd237f410c822116ed375e071829d00324592659c4371172223e41789350f4d0a76125914d103e206c67c881d19f6208467a868d0d121a0c22a8453089e112414e86c30d8a1b1c6688bdd11162924120888f04b2095c12d8c8f07c632cc1018b191d3a138c16281a70d822a9c84081171bae1d2c6ea4e9d873e00ec0338aa70bb6045c0c68365220a2172659c81f103633e41cf881d19f60f8c4108cf50d8e2f743628cd1138e04541b288a3105a2174659803b00ce2a9c2ed818c99671b0c346868909ca16bc2404cb18d1a1a24229844f00aa440a657c0370589223e40d881f19f2208467a829d0d8a33443638bdd111629248a6881d19f61a0c22a8449185a1bd46c880910d562c641018371003a09aa445c68d08aa114c032810a853b3adc152881b195e323c350824b103e33e4410868308aa11241b88203163232c45ee86ed0dce1abc1d1881b103a33ec224868308aa080c58c83e90c5208f4344844f111e292414e803b007a0c1e0d38aa6853b208440d8cf50b020cec40e8cfb1022114c220829d11162234416882f128a212445c89270fca03e421b8753016a0c1c19490c0911f208440d8cf50676207c67c88110d1a1154229810b0076018c14e8aa7111e176c41889390f5532c640d8caf191e3adc8a6881d19f6208467a868d08aa114c12b825d057230b408580b314910a963508821103e1ad415286e6995f207c40e83591d6e1a843bd4cad88ca32ae4648250994f207c40e86a30ef5313e433894710b924a64188928987b00bc0844bbd874a461257ec5db2309097e2298449001a097c4d8c00f05f902ce0ed82d30dea02440598d908ddf208440f881d1036348468e8c3d0de6028467c46ed8dde1a4c37648d79aa235342548d5c89771eac25d89390e9f24ac46b443388a6113c15f82c504c3004c844424f9042207c13082570ddd0856627881b104232bc40f8cb1042a327c36285d70afa10cc40e8cb313622044344868308aa113c127869d0ef61d3c60883370dea0f9c3aa8925124e20b44178945126a1f943d586290c3618941d28afd195a328c54d813d227e46740d3474f849e1a7440f881d10420854372877b0d6a1bbc62784331036114c22784492292095c01d82fd0e9e2a6c09b83728e9f020c40d8821195e207c6588215193e1b142eb857d10220e943d58935105e1d3c11f884915fa027451c833d01f51d3e041881b104232bc40f8cb1042a327c36285d7103a32cc40891850e9e1bcc51c80a11945093e627859710362084657881f1962085464f86c50bae10cc40e8cb30d1a1a0c76286f50de630446518ca70a6a020c05080a714722bf43a783a3073e2ef463c8257049d329e40d8821195e20746598433103e32c410a8c9f0d8a3b143798ca30dea304462785d7089e11242d786a9194e020c05080a714722bf43a7877b07462ef412b8372994f206c4108caf103e32c410a8c9f0d8a374440e8cb308663b143798ca30dea30444d886890d061154229844f08920bf46c6820315fa077470d8ca71536069c0d18111217d329e125881b104232bc40f8cb1042a327c36285d710220e9408b87ab18f224e412b8831177a223c19d80430539313e40d8821195e207c6588215193e1b14219881d196626c46278ca72176304429f86f51d89329e354847e989f206c654853f0d061a34219881b103a32cc4108caf042a327c2318ca30a6a020c40f8cb10d8a26c4229844f08923b1437a8c11014202940538a3915fa45c41d183a5073e2ef454d8c7904ae0b1c0288b5d801a04941b944638de611847454215903e20743468689042a00ec2318783232613923c1c81f103a1aa43bc4463903620846578463194615e440e8cb30de6189410a803b10221a34344868308aa11245ae845f0f06138c3618cab189e28e419e8755124a) (ReplayFast.packedGroup 6 0x206c01c8b2d1042347c0008057103e1a3433d8453089e110415f8c3d00aa1a743728e4114a21abc04983290ade3654553cc6f0e4a341a527c00700020dc4355814100a209a214ec0391a46207c40e829d0a7f0dc4231c6ab0ef50a76000805708c602ac8a6829c88c7207440d881f1a42208468f868d0d1211542298c3d02122fdc01880c901961b1c26e8c6f0e8a341c37687251d8d0a7640e881b1042347c346845508a6112408582fd14a230fc04a86f71b2100e669180070002015c410881f10361a34344845508a6113c22484410072050c0a4829d06e2293c87b82bd006a00b40b5816909ba042410a853f154e453468e8ce508c63432527c00100ae114c224804b0156453465c82fd043100e669180070002015c40f881b0d1219ec01c8141149e00ac01385c7210a1a4c3cc42199042206c10c4a4f853a000440f881d0d1a1154229844f0892110487b8035005a05ac0b48109042a33d4344868d09ba207c40d844f21f22a9c6728bf5149e010446b4aa78d121a3426e882110360e6455388d716ba2fc40208a4a954f208440d881119c22f3c58a8cdb0de61b1c2e69184853b114c2278449088200a401990f68073348c003800100ae207c40d86890cf60dc43bb8137053a2a9c01b8033005e171c01c4b5d8d8a235c7448b1989563a6a57ec821103e1a2434684dd0dda206c6728aad17ea010c46b4aa79042207c346868908a6113c15e8aa722fe1392553c44f08a60af4410881f10361bb44e386f3154e33945568bf50d921be2553c44f08a60af44e38821103e1bb440d8811154e2f3c58a8aa507461b1c57e4aa7889e114c15e881b1022175c3628e3f1cb635741488ad9177a29fa4e3c821103e1bb440d8d1d15562fc467086cb0df3010c6ae429d8052009c22784410722207c40d802b0d1219ec2e3879c84331bcc37c8c3a80af208440f881d1036271c10c829d00ae02cc34e8b5d1a462a9c0068e410dda1b9c84c877b0ef2013c09e80aa954f2d7408a8aa70166020c14e86c3103e206c67c881d19f6204433d84550882043c086823316ee08ec0948b190c520fa40f98867105a24cc3d24129903e207409581290ef9390661e80ab1bfb1a7440f881d0a7e04f43bd4dd79042207c346868908a6113c15e84dd0d6a1b92691c5af0f052d7614e869d04322074224881f089e4252553c2191036015c4e3881f19f2113c22483a3074a0e7c5ee8aa7191e348c5ae4c3d8d1a1154229844f009a30f415e4dbd8f56228c4a389329a47207c40d8cf90d12113c1d28399154e0854028816921c133d634e877a99db113c22485af06e5292626a847c919311a419dc8c904a502ce02b8219229a206c4e3881d19f6208467a845308920bf461686f5067629240598b1922b6003465c805704324534410881b19ea207467d844908a60bf461686f5067629240598b19138e456c0068d911c82113c6af80e51b7a00bc15e8e5d05222f7265cce73089e110401480271cba0e446fe837904290cee10c914d1042206c67a881d19f6112422982fd185a1bd402b829d138e1a3433d84550882042c0838025001a456c58c833b021e043470f823316ee06b465c91591cba1ad4157884f862e0a2219dc81b229a208467a881d19f61124229821905fa30b437a8e41089e37546eb8e7280af0a7410c914d1036207467d882119ea207c341845508a6112419d884f05fa30b437a8d911abe00441018b190122292402b80590dd9213e19d829d0d86453440f881b19f2207467d882119ea20443448455089e020c00780171abe348c0d386f5154e30b42ed83a501361eac524893d067a160407d8377906a213a19dc29d0d86207c40d8cf9103a33ec4108cf510221a2422a844f00760ddc00b81a7154e176c1d2833b1492026c04c8c2d16321bd48c2433b90361154227803b0d120ddc00b81a7154e0a74229821906762f7415e86b5007e334436d881b138e1a621bbc03b089e114c10c881b06762f7415e8001229a207467d882119ea1a34341845508920bf40858c2d14921bd46c8809101ca2c646de8201062e0b2c0e080d8867700ec10c914d1036207467d882119ea1a34344845508a6113c224833b05fa042c6168a490dea00f47208d91154e093404881a7191e04e458c433b903e0a3c01d829d1042006c8c4429d9d3a42ec10c914d053a206c4e3844908a60bf400b800d022a207c67c882119ea33b45ee86c71a5e38fc19d83a30106207467d88110d1a115486781a903ea2c6405583e921d20ddc0148c3c86ef39c422784411cb60a441bb8d5d042a009c1c850cf903e206c67c882119ea33b45ee86c71ce2386c8678e5b10a2456476583c31971433e40f881b19f2208467a8ced17ba1b1c70d867b08aa1104019802f1bf208cc6dd820516ed42ee40f881b19f2208467a8ced17ba1b1c697833b07464534224845304320a7417e8083103a33ec33d84550882000c0038e9d022a043c0868e1b1bf208cc5bb820721aa2c6404e8123149201a45538ecd807a357274ec81f103633e44108cf519da2f743638e71043238fc22784491ba2375e1b98e9c99db086414e84531036207c67c882119ea113c1638dd719a21b147388ecd103e206c67c882119ea0a7410c8453089e0b1c15f80291bae33443628d2f0afa175c8a6844905fa003c4e3800d0106207467d88110cf6))) (q (q (ReplayFast.packedGroup 6 0x23b641988ec8927208440d868d08aa114c24b802b0926340c0848ce1149600fc05f8d38915f045440d881f104234740258aab074a176c11f8083103a347c408868d0d1219ec22a8453089e05340198027005a00d40c4810910ba217c525882d105e219c47088b911fe2d7459481f522862e2c0b486730c8e19443268d171a0634442b4856f09de05d42738057042a141c204845f086e13741978ce1138e31ac46b82bd0e761a84372416990362084346845308aa042452586890cf615d42bf857b1a06338402b85690a2e1372025c81b103e012c457816902d61e72457c04b1a5e057e40d881f02c2057c3ce4835906a22ba697cd2f1042206c4e6800c9153254c4544d2f8d1211542278017001e069a025c453089e112422090f7001e020c410881b103a347c4e6881f1a3a1a2422a844f03460454762800d00a2014c0b1804b004a2fc437681311716292c1d18d2f1bf236ec19c8211040a435470d81f516513b1622a844f0d12068c40e881f024e04943be4eaf8c1a1eec3f04e9d8de21f9274dc2c7108e00ec07d4e8b90221a343418867128a2d743f280830de214d273dc3a50f4e0634686c93b19f324144314ce58d9233e265cc02f00192d761f481f29633207c40e86a322d2207c40d868d0d12137472088d716ba339246bcb1911ae39ec2588e8896bb3904229844f19721a2434684dd1c8204c475b4825903e2092098c821103604c43628d0c8263208440d813119c12ab6344868d09ba206c5568e83138e2d745228e73179d3a0e229844f225139ce3638ecc9a47208440e86a30e2d2ef633980f710ee2402448c129001921de418884a82c71a2433d8455089e11040b190e1004a08da412c81d0d461de2377c871043914fe8b788ea894f007c240430b803e4452099c877104a1a8c253853f103a207c3be83711a4604cc008803b0072045402b881b0cf61154229844908820864169800d05fa043c0868129024a020c05582330dde2ef411d8e730de60c2c5578b2d1a1e17541d2818d0c4e217c44881ec9ce7208440e881b1a3e342c5948aab0c4a174c1f483a51ce3063462781f2861708ec02b8219103a206c40886f3155e2cb468785d5074a06340d6885b10c6332c41b883322b20b2444d893b21821eac198840d0e960c2a5dec821103a206c5c686f3171521de41286a31d75209625388248a7f207c40e86950ef1129e02b8821103a206c2538695139a273c38a86f31d75129e8a684a71ce21b046918133002200e402b881f103a206c22984491d760864169853f001a0bf4087810d025204b409380ab21021dec07e86ef0d3a1e6443b806f20fa13c45de84f91d052ef6220867b08aa08cc410881b1b663aac7578e131be208143a58b8a90ef015c0328e731779208e411887704a139ce220867b08aa08cc410881b1d6e37d470b8db70d8a08145c54ca7903e206c6534e71894e353471fc81f10361af43cd453f903e207429f4d4d903e206c227844107221af4653c5c50f312dde229844901560bf2253c0391a4604cc253805716ee42143498011103e206c344867b001a04345274b77825a097c57ec2191d75129e0088afd194d04ce02b8821103a04cc7208d4d1632129c3518714894f1a2434684dd177a390440f881d08a6113c5bb84a69633235c25a8b189a9b04cc72086890d1a137402b8821103e206c229844f1a9a39ec74484b119c233945de86c71d162f3c71f8ca69c831a2434684dd1042207c40e869d0dda45ac6eb4bbd9042207440d8ce70de63382099c13308b6390210cc821103a206c10c8bbd1a3d390634e8039103e20746cac77b0ef2357e09f8afc8df3042c525413388b600e402b8453089e1124220914d0df243dc0868d5f026600326afc81f103a1df409a800c894f1a3434484e51042207c40d84a71d8a34746708d0d8d962fc265cc81f103a2dda37cc81f103a114c22786f916ef14fc16346f98d1a1a24272881f103a206c4e384a70de634846738aaf17ee1b1437c4afd825a0032253c68d0d12139440f881b1d8a3a2c6af84b50262339201cc05710361a343448453089e348c01c84a716ee32e4272812f1b2a2bf401b82c5138e1bcc7628e8b1abe397414b84b5179d2bf601c8d95025e32e469184a716ee015c229844f1a1a2bf471fc371058d3656351829c9a1b002469184a7197200e40978b7700ae114c2278ca715fa0b1c162828121912bf6346868909ca206c4e38afd0de62d7476281318d8e2f3a097c81f103a04c4097877c955b1a3434484e51042207c40d8aab155a2d745524cf98082357265ccdfd00712dde40e881b0d1a1a2422a8453089e2ddc0188035021243845288aaf1bfa30f640e881b103e34844108d1f0d1a1a242728ce70d8a00fc6ae4b77903a206c40f8d211042347c346868909ba37f45ae8ce6894f00ac01384a70d26207c40d86890cf6293e2e38798894f00e414ec81f103a1dec09e87788073348c02b8821103e207440d80391a3e34845968579047a189c14e802b004e00945bb8bf707461b1c253869d149d129e40e881b0cf6110422a8237171a207c69088110d1a1a2426d8dbb1d123a6c6fc8ce70426129c5fac6730f56447447f4a4f96ee0a74527881d1036208401c8d1f0002015c40f845308921bb402780ab0e2a0bf465c8bbd8dee30fa5bbc29d149e00940158029103a) (ReplayFast.packedGroup 6 0x292c034806b10be0a3c252882f04ea212444380f5105215d446984868503206c4108c6b02d209f605a881b103e208468e804b15560e942ed823f010600ec07e818b1496217c197882f109203ca0b4c0c705d60b32063cd3f1bca208440d8453089e0af46f0829117e100e640d882100962aac4e6803904fa00c401680c90196340c3a280c71bda380429d8df1059a028427840c79036208401c804b155609f40638b8b005e00b4227844102d109f640d881f10423474346867b08aa114c22784410212009c014804f009a08dc09886ed171637e40b4c14f0722085201cc81b1042207c2298441149619c401c803b004a00a402a8ce10afe05a4361827d18d60ca4357869d0dc909f640d8821103e34740258aab074a176c11f808310220cbc41880fa82d3206c4108a4b0ce200e402a8ce10afe00a401d8453089e0afc125881b1042012c555823f0106207468f82eb18760f9c19a82d901f6224c4a38846807319c440d88211496012c555868d08a6113c249803919c200fc2bf816907c610cc16288d704fa0a0489185428867208440f881b08a6113c35786e50d4244e43a043e39a723544410881b0d1a19ec2b78d610a8a340a0b4c0071042206c4e6881f08a6113c0178433057a1a8406ac6b10dc900e633883e3103620845258039103e34740258aab074a176c11f88110d061154227844919621b0c0b480b5005e035468185751b6631ac0688b8b0ca236bc21683351876452464a81170f562ca449881ff106e06a43774daf903620840258aab047e020c6d74db3903620840258aab047e020c1978daf9b5e03da06ac169016a19c465886c3103620840258aab14960f8c40f8d1d074a176c11f80831022034c06a8b8b18d610341978daf01ee03cc3368185043e21c441b89310f5536be40d881f104234741d285db102220c688f884882d3206c410804b1556292c33884930d121a3426e8cb10dae000433d8453089e05a42a185692246145c13e80ad05d60af22a1c67110362084525881f1a3a012c55585db047e020c40e8d1f1022340c6eb8c6b0e8a03041978dbf1b5e03dc2a1853b109636cc41885171202015c31286729baf208440d8453088209f439f83288927001c00088211036207c33d845508a6113c2208035006200dc11b82c5057a2e2c35986a109261b94688912502a2340c05f8d9e8ce3206c4108a4b000e00040258aab047e020c5f8803d067219c44e38dd7105e212407d80f30aea02d4681912502d1375e01e881b103e208468e83a50bb608fc408868d0d12217c49a818b029a36f445784e29b7b001c0008821103619ec22a8441224a00c46818d39046e02fc5c54671903620845258bf10672012c555803d0002207c68e83a50bb608fc0418811004a00ac0398671111f223c07d46719036208440f868d0d1219ec2bd857500ae340c2b4856f0a2e136c357917c87c7206c4108a4b0072001c000881f1a3a012c55583a50bb608fc408868d0d1219ec1f186710af615d42bf80571a0633848928dbd17e200f40c68d3b10c6009441985691276145c45784da9b7b00040039125103a207c3448055196244cc36d877887c700e440d881f104234740258aab074a176c11f881108a6113c1978339066a31ac5f88c3b04fa0f8c0c68863106624ec17582bf115f1b0c3d44671903620845258039103e34740258aab074a176c0418453089e37f401d803f007a33845f88cb10d8619c415e83e31876207440d88211a3e0f9c125881f1a3a012c55583a50bb6020c40887ab126620b444982d887c700ec22784531036208401e8bf10ce20af4125803f19c232c4361881f1a3a0e942ed881107c6452464a8dbd06c919c6410881b0cf61154220802f006609f46cd823718d602f45c543e3903a206c4108d1f0d061154227844907d20f8c1ee8b29192a33240ff9149038200bc13e8b8b1b3602f463540399036207c4108d1d00962aac1d285db0106207468f89cd089e112408a803908620fa41f183e71652325461d81f5027a444c04e8057149615ec6fe803b007e00f46708bf11962452412b830b0db600dc6eb4039822a206c40f88211a3a012c55583a50bb6020c40e8d1f1022115401c86710c521894594805703ea029c04f8c3b14960cd44579143171608443d586c31bfa00fc01e8ce119622fc26fec23f031a03ec6eec85f126e2122108c23f126a24ec4178833109222e443180f7086e08440c448af806200940178dfd1a5d00e640d881f104234740258aab074a176c40888af007200c4012802f1a5e1b0c3d581151036207c4108d1d00962aac1d285db047e020c40e8d1f0d1219ec22a8441126624ec416883310ce218c5ae8189165207d41198b8b02a2171c6884d2f8d1a1a24229844f058a138c4e34039915e206c410804b15561a2433d8455088208dc5c580391bba05446978d109d8f1aa42954ddd822a206c40f88211a3a012c55583a50bb608fc041881d1a3e2044341867b1be2062442e882d10ce25145ae87e116521eec0fa860f1bba3b162fc8d168073206c410867b115e110422a82371716045440f8d1d00962aac1d285db047e207468f88110072145c7628d1102a2367c0c4885d10be20b44178e8b11722ca40fa80a7013e377461d8a4b04160cd421b4ec59036208433d844108aa08dc5c5804b15561a24697c4930b8d)) (q (ReplayFast.packedGroup 6 0x62c0c4803b0232042c6858a4b007a00fc5f88ce101d6092c12b8c3b012203b445784e481db0cd422f846b00ae15ec47240eb9022114c22788af058d016e40d882101ce325449989cd103e3474344845508a6113c224844100b6068c87b8125002204dc68585d301d60e8c5f88051001903ae40d881f10420c0c68e405b926600e440d881f10423474408868d08aa114c0758d110b9a016c525810b04fa01845f880e987461ea202dc81b103e208468e80eb1a22173447e8873103a347c314823d0072204409a842b07460e645f8821500b605940c78b8b0c9a19cc10f80ed01d234d209ac81b104203ac68889331036207c4108d1d0b9a0c0a02dc455089e1a240d3915d1036207c4108d1d0b9a23f440e8d1f0c5208f44e6881100ce016c670857f0ce619345c5815d001903ae40d882101ce325449988b7103a347c1f4823d0072207c68e88110d1a1154229816702c205b40b58b8b042a0e64204843701d6063c09b810b1a16292c2e98339066a1eac5f88c3b0d863a0a075c81b104221cc11e8039103e3474346868908aa114c22781a701d604d45258061020e09f437680b51ba236340ee8216826b208440d89cd06722fc402d800c81d7208440d806300ce292c19c8bf081cf22dc439885d103a206c4108d1f07d208f401c881f1a3a2044346845508a60e7c0258aab065a19ac2e685d30bae34446858ce1095a04d40b3816d171608542048437043e02d40838a4b01ce03aa09ac82110362734344845508a6113c2248441034643dc09a8053001912b63448455089e058409381a281cf208440d8689089e10b419c80e717e2087c0338b8b02ce4382075c81b1042207c68e832d0bae33842e68d110cd621740258aab073e22dc439881d1a3e0fa411e8039102235b40b3816d171608542048437043e0ce40758bf100ce34d2196c81b1042207c68e839f12660c0e40887a684fb01840318130818f206c41089cd00ae11f404980631495012e1cf823d0bb6045c0c44039903a206c4108d1f103e34740638c9500962aac1d285db010620443d38933105a219c07a8b29007207d413e40f5847e18a408b8b5c8073206c41080f5007227343418455089222440ff4295835e459a063c0c71042207c14a83030d6a45f2181c32d06061aa414a80f50ce10cb614a832d01ea1a34344844f0892139401d84ad06e61aac338c2eb04cd150e11f8e70895b206c40f88211a3a012c55585db047e204408a8e7a865b03d401c804b00de271a14ec81d1036208468f86290c422ca409e8d0a852b0a5408a881b1042207c68e804b15560e942ed823f103a347c4088453089e0dc409983030f4e39ec499803b105a0b1c34e829d165218a41f48e8a8607207c40e86a919da1de214ac81b1042113c224837304ae30ec14a881d1036208468f83e706062e2c063881f1a3a012c55583a50bb608fc408827b18d610341968cb2886724dc42f40f588a6113c2248019002e003c07a82c70d3a0dcc84243e38b621de207ac01b001e012c410881f0d1a1a2407a4303852a031c01c881b1042273433d8455089e1124220838f04660c04181800d213a00641b9881f103a1a2434185b10ef90c0e40d8821139a00e4220867b08aa0a54063838f04660c040d4881f1a3a012c55583a50bb608fc041881d1a3e20440b48b290c520fa40f891610f4d0c0600b810f00190a56063881b103e41fa0b7c8b9086d05a63418455089206fc0ff40c78072208440d89cd103e05a4063800d052a2e2c0b781710f390b7e1e18cc8852b206c410804b1556207c68e83a50bb62044880881d1036208468f8449018e05a401c89cd001a04443418455021a07fc59483e90c52012c555823f0106204433d8867128a07c43f081af0f76183468b40c7903620840258aab018e0a06410881b0d1219ec2278441072208540a98d111c7e171a13ec6890d061df43bd86a90b6105a6410804b103e1a343448453089e0064007801b057a03d64e3915109ba1acc8be40c784fa114c22080c7065203d4410881b0d721cfc2ab8df100fa367a063c03901ea206c40f88211a3a012c55583a50bb608fc0418453089e02d4063803b001e03f40c58a4b00d201ac42f84cb105e0afc42482eb01e60cd461d40c781ea208440d89cd018e05a4359828082d334fc6f288211036114c2278df9058a05a2140c6a10d3109f607a8de51036207c4108d1d00962aac1d2823f0106207468f881118d60a04700830506060c046cf827d018e092c1758c3b07ce4462140c82110361ae43a04169852e2fc207ac81b103e208468e804b15560e942ed823f102205a401d818b10c620cc49d88af1036207c4108d1d00962aac1d285db047e05a401d818b10be20bc47f885d105a224c433867b0882115407a82371716367c6f68de508a6113c6fc8281057e455c6f042819036207c4108d1d00962aac2ed823f0106207468f881104960bac61d83e705b20b7c19a82950432292c5f8805700ca027c6708b29095a18a40f8820d0ce505a640d88210cf6110422a80f5046e2e2c6cf8ded1bca012c3468453021234bc063816914961a8417f8329017e1abc85440f59bca37b4025828105fe03d469780c700321a84175831f04ce38041478275110a209c490872a81eb02d401c881b103e208468e804b15560e942ed823f010600ec00780fd0316) (q (ReplayFast.packedGroup 6 0x1124227814d21ee2aac34684550072042c0af8a4a827f206c410845308821124227805b029a43dc555868d08aa00e40858a4b027e057e670803f1ab104fe40f881d0d1a1a24341847309ca16c409f8cf481a7016c0a6881b10421a2433d84550882034c32186470c82340c5c58d11046e15642e340d38be2034a09ac67b029a110422a8237103e206c3448031149d034e06381a900b605340ed80391042206c4e6867b08aa114c224844121b2057c09a810f03a608dc06b80d30ab20b34006801d00222c6417e413580b6053401c882110361a2422a844f034635a409a8aaa82bf016c0a6882110362734344867b08aa113c224811503462aac08b8c9506e61aac34c80e7042a054c68884950b8d039e22784410d7e0e42063c05b029a208440e881b0cf6115422082331716031c68b81af01ce1f3471140e7903a206c4108d1f0892110407341359036207c4108d1d074a176c40e8d1f07d218a411e803910221a3422a845303de219c416885d11fa0634339803b01de1be2073c7bb0f860f5466440c780b6053440e881b1042347c1f48629047a1a2422a844f01ce04d455581a3022a07bc4368833129a031a09ac81b104219ec40e8d1f103e347440886830bb60e9430687bb07d218a43f080f5a2022512076c6b10d31039e40d8821088219ec02d814d08aa08cc0d58b8a818f0fa431488110d0619ec757405b903a206c4108d1f07d218a4408805b105a251474e80e700b620b443380391042206c4e6868d0d0614d409a8d6d018e42fc07580ed1a1611ac67040c7847a207440d88211a3e0fa4314805b105a219c0f98115007235b4063844f0892057c555837301ea325209ac1351036208401c844908a6031c17e8c3b0d1a039c4e6845501220b5c5258de1020e042c85f82cd059e044418b91591c5504d640d882100b620b44a2881d1a3e0fa431488110fc9039e06380391042206c229844900ae453417e8c3b0432025c6c840c780b620b44a2881d1036208468f83e90c52204474e813501ce016c41688e9103a206c4108d1f0c5200e44e6881f1a3a1a34344868308aa113c063853508be11ac68585d30b42045408c8aab0346073c85f40c781ce016c41686890d0605b406381330b61031e073813500b620b40b6847100262514433881d1036208468f83e90c52207c68e88110fc209f40638aab0bb6085a13ec7bb103a206c4108d1f07d218a411e8039089211040f881a907aa0b7c6bd421790362084408813508e2039c009803b047a207c68e80c715560e940c58863106624ec3d3416d80ae004c4a2881d1036208468f83e90c52207c68e88111a16174c3f2816d11d2219c314823d16ba14142d0416d9042206c4e681150232085a09ac0e70026016c416894511d2207440d88211a3e0fa43148039139a207c68e88110d1a1a0c67085d7026a342c3f286f104be14d402b8461043216843be825702d9097e356847e849f14c40b3c21900ad04d60738013103620844e68135022a05b40b38c95022e085e555915d001a073e22a844f022a1a240af81a282db039c00980391042206c4e6881f1a3a04c43768df91b1a009c0ee88c31c35059e09a811501ce004c125805b105a2514449881d1036208468f83e90c5200e44e688110d1a1a243418455089e112422082571876059c01287e10fca1eec3788219016614c400682cd059e0f5408881cf034613d4067806a82cf207440d88211a3e0fa401c868d08aa114c0838a4b01220cd416c413581ce1a3422984550072206c410881d1a3e18a411e805b105a219c5ae881f1a3a0fa4451824b02ca325409a8a4b020e00944a289cd10221f943788167049e095c12f8131025a37420b3c81d1036208468f83e900b620b44a2862910221f940738025103e3474451824b02ca325411e886703de06a40098039139a08640598e8b0d5a099c00682a3025a37248ac82ce826b208440d80e3012204d461d4165873e0d9209ac01304ae01b4039813722b9039e410881b00b620b40758d0b0d1a114c22a80390216292c4a28867103a347c1f4862910221a2422787e50de204d408a81a71556045c64a816501ce139423580570126086469a8257007a2fc20b2c81b104211542278689022a069c5558117192a1a3422980390216292c67089c701da095c0488c3a826b206c410868d08a6115401c810b1496207468f8629047a1a0c5ae8093016614d42358ce10b5e206c410868d08a6115401c810b14961a2422781a71a7600fc55540eb90362084346845308aa00e40858a4b128a23a4433881d1a3e0fa4314823d103e347440886830ba61f9437880eb16ba1684049845f0a6a02ca075c82110361a2422a844f022a046407540ed90362084346845308aa00e40858a4b103a347c1f48629047a1a2422781f31a6a045401f80eb834e2aaa073c2a510362084346845308aa00e40858a4b00b620b44708867103a347c1f48629047a1a0c33d80e708be11ac02b80930af607c46bb8507035221442738d990c1e3b12073c6a110362084346845308aa00e40858a4b00b620b44a28867103a347c1f48629103e2044344868309ba1acc37380e70122024c61d80b304ae14d464a86f12319039e11e86890d06467a02dc81d1036208468f83e9047a00e440f8d1d10221a34344845508a6217449980e7192a016c55585db074a) (ReplayFast.packedGroup 6 0x4ec0b28c3f15ca0fa411e862903e621b4419894d0fc21eec1ea860d0261059601c881d10363aec37a8b2d103a206c220867b08aa08cc01c86f5171a207c09986830d7a1e6c6a68e171bea06bc1028d191b6e182c277831701c104ee40f881d0d4620946af877a825f18a45ae81650fc902ce40f881d025e02cc09981cf0d5245a2059c12f0166116c410881d027604440f781f1039d034e410881d01a6015a0f8c81f103a113c224800d08ea00840edc3730ef904ee09781f108b6076c10a80e7027507c6410881d03df015c38d8afc83b70dd471f41cf8d1a1a0c691853482db08fc1d285db031234343d541678c520fa43f281ef02cb2534482886c82bf1acc272413f9042207c35986e6827b116c87f412f827203ae22d809681671124220813d07aa116c01c8851016603ac097816482771a34341815e825f208440e86930d821acc35c8717025d03ae428845b027e1b043598e5b0d8600e4428881f103a04e43bc877b02ce1a0c22484550402116c40d8453089e1104360916d1aee357c6e381dd01d504be7308e5b0e963972059c7bb08b604cc09d803900ae15e4341844908aa0804410881f103a206c408871b043204bc6c88b2b165a2b9405986250fba0cdc4f68945105a24943aa86c70d8a2b644458b1482cf116c346868302da214470486c10d321aa435181390a6a059c70f416d827a112422083d482cb1a34341813f02bf348c8728534827f04e434c40e981d22c9c58681bb159d03a60748b6d035e331a09ec45b059e04ee04b813988a6112435586a305f904d640e881b0f9d04c640e881b187e2d0461c8295182d04be70f8d9103ba375207ad0d10ea903ae59586c715b103a60da81ad171102ce049809515c9025e35e869880b7130c03540399036207c4108d1d089200e4341845500b62ca41018115025e2aac11f8097007620442ed8e7a812f025c01c881b1042016c594915b08921a0c22a8203103a273440f868d025e02cc074877d0b5e14d40758b1881d3206c410805b1652112401c868308aa080c059812f22b6273407480eb801a206c4108aab0d1a114c22a80390216292c249803517e2271c01e8dbc81d3208440d844900721a0c22a805b1652080c09e8d0b053a02cc40f8d1d025e2aac1d285db012e04544e688110d1a1a2458c853508be1aa42d0847f11d2138c41686c312661eaa059c81f103a04e409d877c812f206c410845500721a0c224805b165204cc101405b8072206c410868d08aa114c22784490882016c0a68097021643dc5258aab0166015c0498d35030a04cc6b440d38e3608646c840c788a6112474182570db6452c17e40b38d1a00e406386830a621bc440d881f1042347422984410892113c02d814d012e43dc55583a50bb6207468f83e90c52204407a4097818e207440d88211a3e0fa43148039103e3474408868d0d0600ec0698d0b01d62aac2ed83a5012e02cc09f8530812f08f440e881b1042347c31483e90076034c68580e9026a07c40758aab103e34742ed83a50262045c64a805b029a00e4346845508a611240498097149630ec083802502be0bf412b8281062e0a24073828682bf206c410881d1a3e18a41f4803b01a6342c0758aab103e34742ed83a5102204fe37880f581ea1f9209ac867105a24cc40d88210076034c68580eb1556207c68e85db074a0c0a098c23d026103ae07480c700b6053440e881b1042347c1f48629047a00e440f8d1d10221a34344868308aa114c2278449034604dc08a8c9503de21a4436882f106622944a681650fca092c37882fd049d03a6063805b029a208440d86830cf6115422080e881a7031c02d814d10362084341867b08aa110406980e9835208cc5c581af0c16345a069c81b103e208468e85d3103a347c063805b029a0fa4314823d00721a34344868308aa113c09a8aab034604540f78869105e23ac2d0845f0a5a04ca063c05b029a207440d88211a3e0fa4314881f1a3a1a2422a844f018e06a4075803b01a6342c09a8aab0346043c07441358ba608f41d281190263063462781ee81d3206c40f88211a3a034c68585d3103a347c07580c703520fa4314823d03b627344088115002207bc006814310ce0144029882d17e204c449980e881a703ac06388211036034c68b81a900b6207468f83e90c5208f401c88110d1a1a243418135027e16c408a813303de14d443686f1106625343f2413f829a208440d89cd0d1219ec22a844f088200540068025005608dc2e38b8b1a22054455585af034504d6303814d1042206c4e686890d061154227810f2186068c2d88b8b027e2aaa075c0c71042206c0698d170c0e06a402d814d139a1a243418453089e112422090f7155603ac6858135021e430c2d88b8b027f1aa40a7821501ce1a6209ac8211036031c0d480eb026a342a075c81b103e208468e845308821124227805b029a43dc55583a50bb61a3422a80390216292c40e8d1f07d218a411e88110d12046407581ef105a21a442e8933105e06343d588eb007e1b0c2d08ce108be139209ac81b1042114c2208449089e016c0a690f715561a3422a80390216292c4e686890cf604fc006815f02da00f45f88cb109261b5c2e381351a2205445c5416d90362084346845308aa00e40858a4b00b605343448d351b7a024c89980b282bf206c41084530882))))) (q (q (q (ReplayFast.packedGroup 6 0x207c6908455089e039c344812d034e2abc2ed83a50166112434180630406020c0ff8127139e00e4408868d09ca138c8a8845f001a071468c86bd0f4e1de43cc893308d612344a38cfb1a0e23842bc861909d104b6059844901ce1a0c22a8063040607fc0d48127103a206c40f8d21139e00e440886890cf6113c01d800f001a070c0b481c50222332c5c68d190346100c11d8647155e0e942ed87a70ef224c42d8895308be21c409b821b19ce054426181388167207440d881f1a4200e409980b3103a206c40f8d21007201540b140b390362074073915d155e207c690803908aa1a3434484530262339c65884e317ee00c4739810914a1018e073881d1036207c690803908aa1a3422980b322ba2abc0318131025a339c0858cb114a239cc5fb4063903a206c40f8d2101662cb401c802b02661a34344806309b504b640d881d01ce02cc8ae8aaf00021154346868908a604b40988ce709c604fc0188109015504c640d881d01ce4574557812d08be207c69083a50072204422a868d08a61b1409b8dd1007e061452883071bf104b640e881b08aa1a34344845309ca30f46738a5111ae00c408440b39036207440f8d2100721a3434481310166139409940b38262206c40e8b2d047a207c690803910221a34344803b025a0e942ed8eb70d8a1b1c6738bf709b601940598a5101060cf42c0888e82cb003c006412d903a206c40f8d2100722abc096806702c504b640d881d025904c640d881d026204b66738039103a206c40f812d1a4104c640d881d0262325c596881f1a4200e4346868900c6138c059801b027e02c4741816397ee1b1c75b413f824e207c40e915e80c7207440d881f1a42018c1d183a517ee019c55740638076207440d881f1a4200e44088063155e176c75b86c717ee019452887a70072160419e881d1036207c69085db047a24d449d8937120a212443180fb031a024c08c8cfb08d6343a09cc5c71a25018e01d823d024e207440d881f1a4200e4408806300ce29445fb833d0b021b1c3d289350ef224dc235884919f6024c07d41378afa1b142eb84ba8263049c40f881d22f1049e35586a901ce207440f86890d06113c22481258b62076a073c81d1036207c69080390d1a1a2409280e70262049c354869d09b604ce673812d8d8a3ada093c81d1036273c09380e7824a207440d84550d1a114c22780010276039c01b803100560af40848a5102ca1a7409f40e7825a206c40f86890cf6171c3ce80e70f3104b6092881d1036000409d881f08aa1a34229802d004e00d40848a51039e1a748b48e40824b207c40e812502721de409681250272207440d881f1a42273c22a868d08a616bc3bd8699026e1af4099802d004e041c7208aac8267207c40d86890cf6171c073879c825b049409c881d1036273c093c81f1b2904960998115103a206c40f8d21139e00e422a867b0882020c00b80a1014e2944596833d0b0207bc28b821702c600340868233171a05ac0938d0f0efa174c0928aaf074a30f401d8dfc824f00e42c0833d022a207440d881f1a4220440968127192e2abc1cf83e10bb608443d3416b8d3a03b20b1c13303de145c01c881b103a02845288581067a029c59680170106045440f8d21139e001c0b18aaf028608540a0416389ce00e42c08241103a206c40f8d210d1219ec0b18b8d03d6341c2778d190c3a06bc0f6886f1182241c8a38d13092e05ac2e341eb8072160419e8241103a206c0f580bf0ca206b407b8ccb108a254c47385490e4a0b24637421783de00e440d881d026602845288581067a029c5968083022a273c0d48301021e085c0b18b8d03a607ac2778d06842f043c09981ef0a2e00e440d881d014229442c0833d014e005c0418115103e34844e78aaf2262050c10ac3a50bb61ddc6fe803b007a00fc61e8bf722e6339a0f7c0391036207409980a114a2160419e80a7165a005c0418115103e34844e7881108aa19ec220821703de06a4180810f042a1b0c34e8219045e341c0f58b8d02c608dc557814d02d908be410881f0d1a19ec2b685690d5e1244372421988aa1a242278025006200b40d290fd1c8107ae12080bf0ca203dc422884b12a624ac438886b043a10a40f54215903a206c40f8d2100721154346867b08a6113c2208165039e00a40138025057e15a411b8bf71a0e2e3436380bf1b7507be10a81ee842f207c40e868d0d060bec1b8852b0b5e1df210ac81d1036086468c8115139e115433d84410d8608540068217171a08d4016823284331a0c33d860a842f00e42c0833d0482207440d88110d1a19ec30e81af03da384c4368867120a251c49688470ea603dc38f8541016a15b46834215903a206c22a86830cf61104086860b046634645c681af1c2d07be01c8581067a090408a881d1036207c69089cf08aa1a0c33d8453089e11040f7800d021a182c1198d19171a18740d781ed1c36219c36389471d362fda0f7c81d1036207c690803908aa1a3433d8453089e11040b281cf0052009c01282bf0ad22fdc68386c71b7608bc05f8b8c839f00e440e881b0d1a1a24229844f058e138c5fb8ce519cd059640e881b103e348401c84550d12114c2278037006a00ac15f81a517ee39cc557413b8d56431a098c45b01660c0400b81150106207440d88110d0619ec22a844908820034094810d0466) (ReplayFast.packedGroup 6 0x202419c92f122d20c64a0890a905f250441d482d927e2422339c9070ce520a64808672904f23fc339482591fa19ca407c8fb0ce510de45e84368fe322ec21b4081908202023d5c84301011e9622c909c843b08ec10e40f9848203e210fc23b043d052e124814a809f006c027425f8042097a099c459026504c622c81308277007409d40b3848202ca3c1c8192321129e22c84a6861711641854767865a329a3b2c5e522651d8e1d791488ea70064865472f803a439a085c24902150426124810883ff09140ff447d88b211f2083c249020d07f612281fc8403091410044f188ba13c211bc243046d08ce12182328e5720843b346f990421d92377c8210ec511ee22c847a89031164240447988b211e2250c45b0941127622d849c893f116c24f41a7848e069a0d0c2470341068e12381a289e711742794231848608c211ac24304691b5e40d880e8ce320743f841cf8492073a09cc459027119ae1fc91128c4b1aec840460f926e22322fac4370ce6448445f4579916a10da2b9c437118222fa2b8c22101b515ae35c85630062128a2a4c0fd0159141e07e80d889eb15c433c856a89d313e423244e192a6226a26fc8cf10f112ee22e816a895b007c0064497862e00bc070447388e60cb440f881b0d1219ec3cd87990b8e0e3c72b4495802a138a249c2f3059d124618b802f051911ce14a84731d8511fe2548475a332121a239c851026b0f4c09a4331903a206c198447188ba115634e869887c70dd42d982128433208410c83e30d961b1c66943e39042207c67f86c919a90e7e14b8276849f207c12742199042207c10c43318c0e1f3213ec015214d093e127827d174a1b145ce432d8d7e0a7640e881b053a1f3c1e988511cad0c1e17d88d0860742e413c42fb925e248216fd08311890b663798056854b208440f8cdd1a2a1b2c5f6429d9d860a563b58e6c849f208440f824e845f00b41174281925e248439741f39042207c40e81f284fb1b1c3648c56849f319c5d186cb18a908be08882210301086e088822103b108665f08be30d8a2f1210bc02d0442038210ac941123d084e85682788423004c00642038b66122a0f9cd1b17de1b2c66f41f1804a373a0f7c6970d26006c23e41ed8f7a33120f5c4a908c907a639387250071076e05f80c1168d01ce35e856e80e301cc0008070834b08f408c83a10319014602881a4839f16541a881088387137c34384e082db162c316869082c720643a9414b8b26041a0a2c2450405032606481c2827f0fa43f14139802a1a7c52441378296000c0a241338d4a11f2098c6a5090104b62ef865d0b0a1a42093c4610aee142a073c02d01b1035600e913a81a708f41f2809103e5031e4448276818b0c5c16840999956119a031c0170019013e28b80aa809b2414426404b903a206c40f8d210072204407380630d86012c8ae8aaf047e0e942ed87ab126a24dc42489270132020c062804d14a20cf42c0875301f61c7c01f803d19ce2fdc36b804f1a0e375c069404f8d1a19ec248856e809b208440f84550d1a114c084804f009a1bb2062c0990106207440d881f1a42039c025915d155e0e9403186c31022176c3d58935126e249c424823f007202d40598a510192032c6378d07066215cc392875281670cf42c080f68133207440d881f1a42039c025915d155e0e9403186c31022176c3d58935126e212411f803908aa1a24341844f0892080c596809914a20cf42c080b3018a02d4018802f01ee03e40488093007e00f461f8cfb19ce2fdc8a491330ef9031601c881b103a012c04c8a51067a204440f8d2101ce457455783a500c61b0c2ed87ab126a24dc49385810ea61c7c346867b08a6110406280c7006a00cc2b78329154d034e3928c6e818f031c0728d9b030a367a063cd69030a35b2062c81b103a012c04c8a51016600e42c0844901ce1a0c22a8203165a207c690915d155e0e9403186c31022176c3d5893b120a218c49a893711fe08fc33d84411a7234d469d818b03d20534339823704262e32059c039067a204440e881b103e3484073804b22ba2abc1d280630d86176c3d58935126e249c2c087530e3e212411f84550d1a19ec2298441007600ac0148027004a03e411b856f06522e3468380c518dd026622a868d08a6042c01281068097018c025809909aa049c073881d103e1a2434183e281331124073844f00c6012c410881f0dda0ae4093881d2129012e09380e7103a207c344868307c6207440d881f1a42115422780e70d12069c55785db074a018c36188110f5624ec4828863047e02cc0a6818b013224d449b88ff1266251c470868d0d06114c224845f01aa04b42358cfb0262080c0858b2d14a2012c01e8093192e2fdc06380d2826300e42bc881d1036273c40884550d0619ec2248083118607fc59686270ce6141c273860b1a3217d470b412d903a206c4e7809901aa204403186c308aa113c0738689034e2abc40f8d21016605340b681270d061124687848102322cb40ff811103e1035623987828167026440e881f01ce1a2403181270d0602cc26083e281671a24031867b0b8e207c40d86b10f31026640f8063024e208406a406381ce207440d881f1a42273c01c84550d121a0c227844900c607fc10180b3025a069c557813119ce1b146e88d5d007e06145288df90132230a098c81d1036)) (q (ReplayFast.packedGroup 6 0x33ca02bc57709f212da01ccebf199600e43a5869d0de61a3414a868317c21aa429586fd00ad00e614a881d103604d40f486a9037e11cc66586ab00721a7434682950d062f8429588210cf6182410c8e891d9613e43df8cee84331a0c14a867b0c120cb440d881f0f3200e43468be10a56208410c87bf1d2231547228cf117b21ddc36584648433208467e848d054907a614a8ea6837f1aa475f829517c2208440e868d0d0614ac0df805703d21c8467941bf8d3a1a3414a868317c214ac75f864f0a8214dc2398ccb0d561a5419686890cf6114c2278449088213e427e89cd1d123604018821922a2128c272800d01fa02b406d8b7702e206fa0f4cebf19961a3414a868317c214ac16c80390d561a74327854103d214dc239832d1042207440d8bd918ba2e8c24f84a510222c9c3de81351c892c9e34682950d062f842958821103e33c401c86890cf60a4c3bb8465139a0c5c72547778746231c41986ff0f7a0f9c1268c8d0eee33ac31085d30fc2460c3d34811852a00e437ec81d10361ef409a8eca8c9f3afc0f4853708e6332c3558295065a208440e8d2d1c6e33740258b270e42193c5d18bef093e12946708e7f1042207434682950d062f842958cf309fe140c40f8d1b074620442cb877708ce324c463824d10661bf2408c81d103e208468d88111a12174c673c90312761e9a670c2950d3e130c75582991aa933763548cdc84330cb424f8ba3043133766658ebf052a2f8434686830a56337416cc72105b1337601c8295103a206c3de8eb3026b04d43e64cd5806e0a2a586c453089e00ac5864c63821a018a593c04b104220745938c628663005c0fa810f02910a5614a833099a720cc37f476780660a22198cec3103e0cb440d879b0f321a2433d83310ece171c33d84410466114c22784490722334c6db807b1255334e2ac84968ecf1d9c2394ccb97c23aea664c291018d23a62d988e8998f00a40064caf96c62d540a98a6096db1efc5b64cab8a2e13c2653c03f1bf9325e01b84a0992b0bac00c826698df00d42e284a082c305840d148b7916e2092635c68d0cf6189418b856c98af00a462b4c69803e11f2633c9510ff5315e00982a300dd30e60098c38989f0cb4229844f189d315675984f91d21313e24f802b195d30fe1968473187b116c34c4be188e6116c5f04c3b852609d261cc2a304cd305e179852c826b1a0c33d8609026a182a5fbc27b0f352fc6857891097db0f4c2494be3805605922a1c1170a852f86351832d0d312e968bb84649747114c2208031006e0ca25cec29304ed2e361828274971700ac5aec01100192d06168881d10361a0c33d844908820f5430587cc965b0bcc1664b2b8d461a62594c48d0f312c9e3908c6896330f4c1684b1589de1822586c03705792bf6243883f11a92b961c7828c849f0a8c1274ad98a3a13c2127c0290511086612781e904312b3e2548aaf88ca465c243416988a6113c16382bf0052003c07e806b0156003406c812302d1211e41b8846837f06fc1194aad929a1f920fec1fd04020fd40a34aab846608d4553c02d21492946010847c949f0d1437c4a4b806e0a32524c421046927b603383b5034d273e35485a3097e006c89549cd9b4e36ac34849c7894a1ba24a9c0e101b6251e1a1810a928b004c13549419bf237dc22b493f8d5e1a6249bc5872269220e1698882926b08cc070493387e60cfc22b492f8d72127a496cd891b0e115a495ce171c2a115a493c58d22692486342868f048a092429580aa923f0d2c37c49178962121a485c587093d242625a84e8920f0d4406e4905856e24061b48d3091ff1e8c3bc48fd8d66127a47dc2ff04f123e600d847c91eb1aa423e48f3a12e235a475c36b0efd239e35a88e691d342dc24548e7855a0e0c14543138e961b42154c6b506260aa414448e583a609140fd869091c70054261912a91c312f424f48d98d66130424f48d785220942469c6b311a5215642a84369163215445848d389821282461c4590d3e1a62460c18f002201ba45fc7d70df522f61ba828f051522ee3eb870087a30f2c1e848078faa1f4c40387eb08ad22e61b482a11a61222e356888a8c7b163c08443d187a2115a1b6c36d04d50ff631e83fd028922de8c087e08a4b149424048b589561222459ce2f0be922be14c82509157129423248a58fd21f4a451c2ff11371d243a14899918e20cc380489585fe0a22449c45921c922463eb87490df5223e3568480911b1ab401084809117008413548898222422a43ac4a509ee11f2439c10f03ea075a438c4c3005601aa437c929105121b62d786a9094d08f6205910a825f08f40974869902a4612433c8171cf5059e11e8166834b17540d24051876a0142093c61f024d04fe40a813e90c70ebc87647a9902e1ea23fdc8130ff51ff640987fc8fef204c3fb47f990261fe2079c24101e51e9e40b87a68fbf20543ef40fb848203ea07bc24101ed1d5640c8754831b08fc0c64189847e06220c3c23f030d062e11f818a8fc320543f047e5902a1f923eec8150fb91f8e40a87e28ea320643a847ab91821eaa42fc8c11131216648288f490af241446c4855920a21d2429c8b310b121464598854907f22cc41f484d91f2215a425c8f910a520f647c883c909324ac471484392562252420c93711e520ee49b88aa906f251c470408192a6) (q (ReplayFast.packedGroup 6 0x176c0c58ddd01f13606002869506de1dec1fd826a9af7116c22e85850ad135de2bd861f104d35b61d4834104f60b126b4c3a50f4d358633382369abb009c0c041ef8a2e07ba17cc6310c190bd617a82f908ad356643f890e9217156427847698ed2242c89a4d558abe13c21c4c03307120a326a8c851119535362c981089a7f161c37745338d5a09a20a5c0290026052c1d883ab0a6609a262bc2eb059d052e034814b18ad34ee27284a09a5b34b469d85410a8a40f269dd0490a7a410a69cc62f0ce134d616782d105d20b8c697c31508ad34b67bd8f710a763dca68ec2eb1a39348e1d684569a431a840764d1f842a245268ec2cd059e1a2467b4d1b8d6e1ac42364d118c72344268cd1350e81345e17582ed0a693456211841905a12c5e20d8b169a2700843568cfa9a231d3c33883f1059d223e44784f09a1f1cfc686c7471a170d1489a425f8caa11dc2ef85dd04bd3426096865d04be177423b488f80421ab444784f314a2179432b862b0b0a11da683c4f121b2127c251816d8caa05b2682c74b0dfd340e3308a4899ef00641758c9519d233dc1354d0185fe0b3267fc00119f70b3c166826704d633c41f58cfa99ef0fac67b4cfd87a6075a67dc41519ef0d0422b4cf58c760512679c8c508cd33c613583af04cd33be00982b504cd33b600982b504d133ae25a846499d30bac00c8c95075e09aa431c03710c533962c8872a99bf004c1518cde864b00bc35d83250519338e20585f4996332c40234ce18c6611da66fc26707e609a266ec5c502f9333e01b84a28a671a4c145452f8a661a042974ccb8cc61b5a65bc3ef015132c641f88ca992712ac2324a4b8d82292a646c185009131b643586d298d71b8c1634bdb862e00bc35d8bdb0189317e16883ed05993176186834b0599315635d874682db177c0b64c4f8a5a1c6261fc2f117ef0f241674bf385e6124c05780ad07de071c00b81fe97df144c25f847697c31b0401b82d117b70a245ecc2cd08262e8e1d48b2896ef0b4459482cc82e710740b98b418cc208da59fc3190d762ce44298417046e0b34019828d05120e0c5944b398cca199c3a34b29868e0fb422b4b27850e2c5e20982d0961b00bc5544b0b8492091c0148013054601a2559c24904862aa618b80d882ff1af40bf4a67827616c2526c4f708d123ce148827511e62202523c291091621e446b448b8486091c4679083091609dc0a9815514b924ce1248243048e2aa44f180bf14cd23e634582490d0a091c0148069002a00442d848e591be161c395856709ea0d4433280d891bf161c39c83450e55220e25486d1090e21ae85b890e90c71b0424f485386320b420adc15b0916214c46a48578d6e20043cc482180060004467882f2106122402482770b66060c1ba817c903f105c32d81cd0465207607e800f03d202ac40dc3f903fd20463578454900f445c16e47bd85a20b341f6834905f91dde28a84f08e9f0fec38986708e9b17bc1dc81a68e470a5c3698bf104ed1c862ef85ed02f91bf62f781a28db700440078144853b005c0a0417f806a0a720bdc17b000e05fa365c6970d2a1b9a348c31916591a3629388f88d130b3420a82ce8d071abc3ab87428cf702c405583490211193e1568385051500e601c89328c4b00e440345d7807223921e8c03907a105b601c816c825b00e409645498072449a25cc03910c512de01c913c88ef00e434844578072115a239c00f005a06540b0446d8e561bbc1a2845385ce0b32227c4f70a6e13c2224c04b170d11060d78b0a86770cec233432d8da2220c37f42d98ab24362152c38f05150a762e284a2852b194c208914084b70bec486421990620c4a0f9cb1716ea06b465b416995662cfc0da8b3882c303f4035413587a60b3a094c87710d504960108266807300e461f405790fe119a025ccc5035a2c9201cc0390c4a0a7201cc6ab0096113c01c84530db60b1c23984c300ae0afc196881f10362fdc16640578072012c36d8be1089e114c163806500be32c409a8695103e20743448683089200345bb81290249012e01c829517c21a34341805704b6012c295869d02d1012e01c805704b611242298be108e62c3417e8695089e1a7c16381610095015e239829500720cb435581f3161a015c24f41f388a6113c34e82be83d3003c2a441bf91be21f20b4c039052a1a3433d816908e615b4627416997c2112422982fd089e0afc34a831702d10586180801500720a54196868d0d1219ec2278c4f094215b407e87a502c201aa02bcc6b0599012e01c8453089e0afc14a8473189e31ac5a040399996015c01c8ebf0e9607a427c869d0d523a2201cc039037e11cc196881f103a206c0258135165233a209ac29517c21a34341846d0a55012e01c804b1d7e015c39181bf08e60a545f08821103e207434686830cf61bb409a8d0519ee2fcc6368ce30ada14ac23b8ba3019e01b46728a4c826b00e414a8be1103a1a3434181351d8e333a09acebf1996015c3a5803900961c8c3a681bf08e6120c14a85d7026a215c49d86a9052a2f8440e868d0d0614ac5ed83a30f5104d65f0881d0d1a1a0c33d84b70972117c2958ce918be2f6c2b680cf0082291a02bc039037e11cc2418ccb052a2f841968821103e207440d868d0d06346c6808bef07461e6424686ed19be07cc2eb8eab0f5224e43a780571d8e) (ReplayFast.packedGroup 6 0x6fc1e9827100f209ee758876b1cd109c66cb876b1af109762268451057a393c6a98e931bde38d4138825c837f00bc0188007048a090c0e88001004a092405482d3005a13dc2f887531cd60f4c16480df0a6e09ec7498e331c9a353c46b81bf09d909ee2268451057a09ec3b58e6284f71dac7018e43148e358a138c291091621e212ece4f1aa6235c71a40b98492090c12280d901be000427780aa811b113422882c700520afa02bc249048a091c6de8057002e02344f489dd017204646e48a4084b310cc0b7408d811a02e602b80171b990236123808d048a29646de8057002e006422684471b922a8408e8373151d023602b800f002e00646de8003000202346a48185007a37a412e868b089a09143428451057a36ec569408d8002000c02b8019002e003c121824704e200f412c8119022e119c4629083011a34f40bb8375017209ec13c8d44811b015c00080030032005c0078259022e09c401e808d1a8a09ee124824304f61134121844713e9023612c80010006015c00c8017001e023408b811908ce232c576825507ca23148418271067200f41d0844d0486111c05c837b13eb02dc1b98b4c86f7349411c80f3009a10dc1bd82788173092412182ff0172036469b489f8d62373a12cc0010006015c00c8017001e09c401e808d089a091422382591a8d09ee5548d3684e302342268243048a11441238dd7157a2b4c15e82c70d6a09c413d817715f2053c05b84911b3909c61228243157a02342268249088e036457480bd1b4a09661b9835f15e1023622682490486091422882471a86061401e8ddf02ee023455e8ad3057a09ec06c825915d1023612382431a8606146ef8177007a11341248451022e02345d58b4d057a09ec06c8c4104b302f46d1408d889a111c1b940578492090c02b89f5048a2af4046825916ae33cc6ea8b3304f62d0c00080d90172359212ec247048628ea02bc0030486091402b83bb03a206dc6b7405784ba33cc6de8d7d0492091413889e904b204646bc8ddd00ae2282138c25d19e636f46be844d088e114421f8a671baa37446ba808d1b8e36fc1ba8d3304e2004c4408de11ae509766b380111a6636fc046825d1ba2227a51dc38f02ed227e6b380111a6636fc12c808d003a092451d8cb11af210fc228844d088e35cc1ab889f105e011c1478de4996300446998dbf011a36f46be801d000209141238359026e165c6f68cb108cd37b621f8451089a111c6b98249051e0a646c586b5051209341648a109bcb0a646c586b51b9f1a746e74de1a11a425c233811b04a5377608b83569bab0924123828f007a01c46994cf38492090c122824713ba29645318dd1011909760018243048a0eec0d681d11add0966046800106ea096414786bf051509660008003048e090c1ba81771ad609640468dbd1afa3754151801d04ba34cc6b3818500922a3c417811d19e537561238243011a36f46be844d0492111c228843f1ae6375469980111ace375c4ee8a631ba302dc6e88d649baf046408b833a9bab114422680010006091c121837502ee35ac12c8005007605ac1634dd180022aca12cc243048e2ccc0a78a72811b36f46be8003000211341248243088e114421f82471aea09640388d33011a359c00e8d73052228045998a7314ce37441388375029e05dc6b54dd1848a091c443888110fe425c23382530b2e0d6409b4a67800209241218a66811b0924123825900e234cc6ba8dbd022a008c0468a73052e362c35086b11b9f1eb43754dc98d161a142d8408d84b2092412380711a6636f408a868b0d0a04646e4803d0119372634582490d0a16c452042738492091c5da8a93007a28c212ccd750006000412182471b92359c12c837502ee35ac1bc8d7884b30a3c00082490486091c12c89dd14c609cc533c2ff017a03646b242739b7a35f4226844708a210fc5338d33002635cc1398887110221fc84b8467023a094a533c049215609c212cc28f1b7a35f4345844d088e1a14228843f0232045c19d8d7304b209745338c829b931134228801d00220af26dfc03b1b7a35f42268249048a114412389e914b200f45698dbf05fe371c1ba827b057a35d400e825d04e2359c57888870236015a6e3c247048a29641218abd000600040bb8af9029e35aa6dfc24504862af412489e9000203646df4dbd8006000422682490486091422882470042005400d801f1ace34cc6de89e9157a29640c2803d1ad62b4c0bb82bd04f6039c6dfcdc715d136f600a801b1a6636fc1478dbc9b7f005400d8d33003e359c0108003000211341248243088e11441238dbf030a045c6b5817706e628a45a68bab057a09ec0738c411b8f02f46b24dbf802a006c0108001089a09241218451048e27745398a63057a02dc5548d649b7b006c010801f1b7a36fc6b3843f08a211342238d73048e0dcc6bc835f151d36fe6b3844d0492111c08b803d06e628a26decd67089a111c1238a73022e0dcc5d54dbb823202362d88bc6811309241228089011a27a26dbc4b50952353a6d9c3ab051536be77f8f0709523c0a6d5c3af074e0a2a10dc221043604446d3c1d10c6205126cfc4cb0056127a6cdc69b127d366603780690bbe164c23b4d958a8a427a365c341068a1b2a0b1c33d0b02058a6c8c45b08ba1cd42c385669b1b1a543bc877f07ee0ebc22b4d89874a)))) (q (q (ReplayFast.packedGroup 6 0xefc220881501e206bc3ca8caf16c6173c2bcc827108216da078c8150486091c0bd82490472091455d89e715ee2c0c0a783970812173c2db8dfb11ee23c43ed88650af2203c078818a95ff090c1228b0682c707b434284470f7619c4121824502c62bfc583c1bb036a1f0c5664aff8f7619f421f86d70492091452b8b090f2a06bc4f385810aea2c1c39a8afe96130efc2ed83a50d0a111c3dd8671088220542fb85f30472339a52dc249048627cc19e8b6694af090c1228b69035e2c22220c243048a11023cac249048627cc2c0857516ce1cd45af43bf848609141238a57035e29820b1c7bb0d0a111c3388249048608e43478451048e058c89a8a5b077e2d9451e8cc5153a330c660881506ef0fa41d285db067a1e541bb88650ae6082c1038b1b816607740c443bf8492090c11c83bf078229a40d68b85170e27dc58d8b8294b7092411c8245048e2c145928b2313d6296c59083bf07822c6e40a83a50bb62b9e19e8cb28f2b24f43d341638f7619f421f81ed0dae1a142238671048609143618de507860efc1e08df102c6194659181ad1709058e53482490472091440b83a50bb61ea44988939127a22a449485731bea2fd40b181ad0ca2193410489eb16362c7c1bf832f0e7a1e5457341638e3e092412189f702c60cbc5c18737168d37d638f8249048637d40d689f702c615d45c1873516f537d638f8249048a27ac0b1857516421cd458d4df18d0a111c3dd8671048609146f48ded92fa05aa6f4c1ad0c522e1a534c243048a091c53481ad14b52fd640b83a50bb62fd26f2c71f0492090c11c8245048e2d9451e8cc5160a2a7466188150c520e942ed87a9127224ec494816319821cd465d86510aea240a42ac68f08a21b7c89a41ed848609140748685088e1eec3388b6b0f7e07b210fc14f072e215410f4b6b848609143e287c108911efe12182450f7e11062208b6a9bbb145c00d8cab09e6242c2a4847c9bb70cfc17e4dd58c5a229240dc631103534ee6c28d3a9ba319542e34dcf85820b1c1d484909b9319841194dc7814e33d26dfc349021536f62d185a908ed36ee28a84f29b4b0c7c1684d9da2a605b44974d85894216142514d7387e60dca6b2c4f30b0643626a9c7e70fa5351e25a8299115e1b4441888788e671ccc2c3872a9a8b0c6c18784568a4b006c292415f8cee19e4251815f093903261798b2d09261164293801b015a032405843bb85a60eec1674cff8d4e33fa5d1c41304d62e8c6984d43897e44aa69ec011214d34ce00790889a4b1ddc32b84f291871ac44614cf3863603f422b819700d122c61e78d150fa90f1601880da843b100c1e288b1043932c600180aa969b2d3403a807d1b092d366d880791ac92d0e12a8b0f9d2e09e257cc6e309b52bc6124824316192ba6574807500f635ba574cd6500ee3682554c80122a9299e35190da94cb01c40358013057d2736342868f0cfa1a2c4e68083001e139469b8a3b896a015a245c6bb06321d0a05cc243048e29940a98b788113092412190b480b702e402d845d0d1619f4226824904861a3c228824702d6122c03a8db511ba2c3451d82c509c63a54523808909de036c0168e531aae3ad42e38df3052e2f245398151166502261248245011228fc0428b0e948f355c2588eb494770924121805b08ba05ac05c848b00ea36d458688dd089a1144123802513ea036406d828f057e0bfc29b801300d6129474a90a11ca527d634582490d1e091c0348071002a136a46ec249048600c42ac80da811b00ac34582490d1e091c26d808d00e102e605c805b1b6a01ec70a86070be317c47604271894a01aa05cc0b900b5097674b825081730924122804f01061a2c3478e81017202ac485800f09ba3a540df8d5681730924122804f1d021d4c71c80b9062e394c12e827105a6117412184f709de029406d90890062355c46dce9509560dee1488cac84bb092412182450006001c12e80aa84f7383c2558d4084e309241218245015202bc000825d89de036a02dc05b1d4601f46da405b8492090c122805b06f60c7c06c80010156097403c807f1ade2c64138425d8492090c06c8031004a00bc00082d101ce097458c827a8be31dac735437b80b619f41248243048a1a3c2f8856701be036c000800701563a8c121824500f201fc6b7837b03a117c602d844d0492090c2238451087e00c406c8ab31d4601e403f892d089a092412182450d0a11441238753015e02ac5f982d30592000c007801b03a2350415e8e0d1c0e381470e829109f2280c53a803f195906fe255805680b7092412181bf01b614dc06c867d0d1e2acc18f85671d4601fc46e8249048a1d4c27b867d0d1e1a1412385f11c2a18247298e3907a604d424982d3014a13b429588db00b6425c46b8d5691bb01e4245c44d088e114421f892c837f13dc12482450be200040178025006200b40df89f5059e0b4416982ff063e122c7088e4f1aa601dc6c2875311e638d2245c44d04920914228807900fe376c6b78e071a82383c71087530a760af470284ed0522122c46e49f5889a0924121824508a2097403c807f1bb635bc7038d411c1e02a43a982c9057a381406f82910a6e122c46e84ec84bb092412182451c2201dc6c280a90ea60b4c16480df0a6e09724f4c7ad0ef50dee1e98249048a0b240548270837f001c122824303a2) (ReplayFast.packedGroup 6 0x4bc0ef824500961a8c4da8d530eea03a420880b31982194c3788575017e079419a8c150e1211243148903155907963f885f510ee079407b442f902e1bc443487a9198a24f43848573066a30520f1c2070c4204bc0ef8249147a091c54e824316ca26d402586f1047209143518d530eea03a440981e319820cf405985730cde17544a78cbd0fca1dbc66241e380961a8c4da8730825f077c1248a3d048e2a741218b65040e012c3788239048a10d41cb83a5073a1bcc3288c7d0f1203a432987710ee6112465e86290baa04643f2812f129a02440498903182a07cc2c0870b1981077e103804b085e10c41f281e307c2077c1f48c1518fa33143848cc10f2a092451e8581048e2a746fe85d50bb632f43b986508f2b305463e8249147a091c54e89b5089a114401d803d007e2f0465a8257226e0b1a07ac33d0b0203d23bac67d087e1bd686d86d6877f1604437878281df090c12282070096354c3ba8647035e260c37a80e90c8a204c12489f30c3a0efc11c82470ede1dc409b8b611696175408c839d01dd191e1038775077e012c6a986f10492090c11c8245048e25dc4f38abb0dea191c07488130f2a1dbc3b8813716022bbc30b85d5073a046c077cdd90bf2372c2cf840311de443c6b38865104a03bc0c647958486091455d84110c8e11043df861b0f2a1f723bac04b1aa6081c3788243048a06d40dd89710dea03a43e28645080a1dd456683dd0fbe1e5663389428eeb090c123824514a61dbc3b8813715862adc08d8dd88ec7090c1228b21035a2e0a398c68f08a21eb486d872a8deb1e145954651840e19446614449840e090c12284488ca3090c12286508de7081c121824519322d540d78af68dbb136c03545f78eae1abc3a045f38abe4362206c33d0ea1100e28e84f2878705440a78a3686ef20043ea4129825203ea13dce0d0d161a3c13d825989ba015a107c2b904cd08361d0825884171a743d686e484131a743d686e68097012c103c243048a0754226844708a210fc49541bd8e9644b468f86fe83131d2c5e6416382c61f0c3e08b8882c72db45b240f185fe0b42025c0f1037a012a078c04b0486091407881b3157503c60dc804b82c626d434784510096330437c88112269012e1238163153a03c466185db074a100c4da8245160a092451e824316ca113411c8451067a16041bb804b031202cc1f083e503be078c63e8c151bfa1dd401d803d1782095c3b190f1058d06264da8247153a092451e824316ca082c103840d081236246288c9902d600ec01e8d6d178102ce1048581067a17d421b81e103ca013467c80b3040a0622104c33d041e08341048437009a33e458d40f18806058c1238a9d048a092451e824316ca03c42fb83c307420e5c1ce8bc1193231f442a8789198203a42c08653048e2a741228b0504862d9411c87730ee232f402586230baa22da201c163136a090c122868f08a220644098cc101d21be489a873108a90f0e0b186210bee0f0c1238a9d048a2c141248a3d04862d940788239086e44bc67c91810be62f0401e81a5080632f22f9c1630c4217dc1e18249147a03c442a85f30b023302310c24316ca0914208840901d21e2464c45f7848a058c582824316ca0f841f48c7d0ee2012a2f9c247153a0914582824316ca08e421b912f19f246042018cbd0c46175408c85f5041206220f6ccf9009a17640f644038ede012c31487e08787092451e8339067a2f0442a8cc0877b090c1ce877316a509fe121894f0ede09fa1b2c243048a0ffc2028b5b0f1203a20d8c3a1067200f421b8259009a06c213fc7e1170d07b601f857f031a06c60ee80fa82c706c4534844d0492090c11c824508a2091c56389eb0806058c59281ed0ee21dbc57a8137163a0f5c1ce811b0baa34a412c8ad510aa2c8419e816f086643cc0c68365007600fc1258c6b1625096601e833904b206320f6c24502c62c941218ac7080625f4534868f08a22c8c0f6913516420f0c1ec83d7077a2b8c57a87750d3209fc56a86c71cdd09fe226845104ae0afc13f82d08787091412489eb067a176c1d28817047215cc49e8d6883db09146f6416384860914563840314d20f740b18b23074a176c40a8245049227ac078824304721a3c0f686c30f5224c449e89510ae60cd4197833d15c62bac590891f0e6e1c7c3fc80e883db2054122824913d608e43478451226a2b9c590416387ba20543eb8243048a2b1c201824913d629a407882390d1e11440b187d101d23b3c0f691351d922c843a5833d0ff225544ac91810ae61f841ce862115ea1dcc58e41ed81e23b3c122824913d6090c56381ed16421bcc37a81f315c60f0c6b1803f007a2c4c3718ad4878709243478685048e0f0c2f986e309aa42f403445f38492111c228824700e201ac15c89b0878700940138dc1040a380a0f6c245049227ac12388550dba2b54038803d1ac5058e3eb8243048a2b1c53480f1048e1e243c38afb02f6053c3e98e0281e3090c122824703da058c3c4878702f603c42f983c314d217dc0d68b1f15f605546f345f78486091c0bd8b5b1702054c6f345f38486091c34284470f7619c41248239048a1a3c2288b65147a33145828a9d197e326440a862907d2173c326839708121eb489a8cc1067a16042fa40f18f7619f421f86d70d0a111c33882430472091c2f985f715fe)) (q (ReplayFast.packedGroup 6 0xb3a05fc243048a06d40dd89710f761a8c3ba40b384860914103812f01d202cc05780ef036a091c0dd8a530bb609244f2881700961bc433e8239087e02fc21483ff08022ae455a80f502322b343f1894d120616040d88ac88233012c0598817040e02bc07781b50376090c123824514a6176c05f8429025e03a41ff8ab901ea046442f842d049227944b886f1027e2afc0c381690e1e07820c3c09505b904fe38982ce81eb090c12289710c3618645668abf0f261c3205fc243048a081c05980af01de06d412381bb14a60e942ed824913ca25c440b804b0de21a2c11c868f017e04fc0b483d90232186c30c8617159a2afc5618707159203d436186c5157a11ac38686bd09b504664a786f1048608e412286730fc60464566413f848a092412189e5047204fc339857b0b022afc3858ac8827f090c122813e817f02cc10380af01de06d41218247048a06ec52983a50492279440b804b0472061c0b480bf027f186c30c8acd0e262afa05fc207048a090c05780ef037608e40598817036a09244f2824714a60e940c381690bb625c402586f1089a114409f8acd023220a449487090e1e2b2419e83bf017e17d43618ab107ae2adc12b86990d7e0afa0c3c3d9066a15ca09fc0b3040e02bc07781b50486091c12281bb14a60e942ed824913ca205c02586f104720f743f18573129a0cf419a8903159205a42bd870b157d04be0598207015e03bc0da8243048e09140dd8a53074a176c12489e5102e012c37882390f8a1914202812f159a186c1ee87e3129a253c48185730af6160419a8abf15921c2c0b4412f81de101405786450f8a02cc10381b50486091c12281bb14a60e9412489e5102e012c11c812f0c322afc3838713159205a419e83d9221104be0258207015e03bc0da81bb0232101432287c50166090c123824514a6176c40b8239228104661228249048627942bd8581157e1c1c56440ef815e081c0d980ee81e704640c685a1221e2172077c207015e090c12281b9157502fe3638782816702fc0578207016606bc12181b516d2260c30e804b0de2091434784510d46354c3ba80ef01d2110432287bf07d21f944a1895101e610b452d87fd0dbe1c7c39540f38166081c05781b5035e090c5b480ef08820fa430e804b0de21f944a18951048a1a8c6a989830eea03a43df864501e610ac3fd40f38166081c05781b5035e090c5b480ef08820fa430e804b0de21f944a782450d46354c4c1877501d2204c11c857301e6102c37940f38486260c3c68b2a817f02bc10380b3035e090c0da8b691306091c530824913e6187402586f1089a08e4122843f16620e8419c803d0d46354c3ba80ef01d2110440987bf07d21f946b18949129e10cc2b981a508162d8437987731696045c0c3814d11f20e42059c0af040e191c121824514ae06ec56540af848a02bc5828207048606dc56340af840e012c3788249048602cc53481ad13ee04bc05780bf08560f041b286510bb6076c2248de9027e25244a5843310ee077c0c681dd00f603ca0efc207016606b4121824913ee29a409780af017e10ac02586f10782076c6f48449027e25340f68b71129624a42008b4707fe2d6c01d803d166e35b436186e10f061d8a0edc207016629a40d6812f015e02fc1218245080a03a42008b4707fe2d6c12489f707b6012c37881db0ec6077c0b4870f048626140f0c7930d31077e2c0809105ba225c88b804d124a03ec3aa803b007a1b0c6b68b3683b7090c4c2868f08a21c0c39b80ed0e5502be1248243040e02cc0d689f70096091440c88150ec62e1c383870916ea02bc0498d26825f09241218207016606b44fb804b0cfa091421f8335065e0cf40b48b470ec61c2409781b18e6e058e3e986d6825f09241218207016606b44fb833d0ec6012c122833502d21c2c5ba80930e1211243e881630926365a05fc243040e02cc0d683db14d208e412280bf0cde173c2ea85db17022dfc3288787077a03a42b9827f0ede2daa05fc243040e02cc0d68a6900961bc412280bf072e0e941ce8b5b0ca22d4c3c480e90ee211246f48b6b027e250c4a887fb0c961e3c5c040bf8492090c10380b3035a27dc1ed8a6900961bc43458239048a1a3c3f88573225e10dc42188491252253c8698cf903da2dc405f81b1025e076c2fa8de90c4e078431181f3031a2dfc383803b08d61d8c27286c301e9076e10380b3035a090c59b8b71049227dc1ed804b0de21a3c228866903be1d443b186e10e56078c22487e302c61cd439b81db16f5078e1248243040e02cc0d689f707b629a402586f1048a1c24383816916ea024417080d31bae142a0efc669016a090c10380b3035a261412489f700961bc433e82450d1e10fc38f854716f615b42b784e7091a123c5c0864b01d21b5c3e9870d16ea024c284412f847202cc1ed912f017e15cc4a787f1125221dc1248243040e06b44fb804b0de219f4122843f03ca03dc3348091012605a40f987130e1611243b187e3081a1eec0b1871f0dad02fe1248243040e02cc0d689f707b6012c37882450af616040f987630e1605a404888068167081c0258249048608e41228451048e26d45b28a9d147a077c09781e30ca2205c2ed86a31aa61dd407484110166330421786c3017e32ec3998698817f08e4103824316ca092451e8247153a078c32888170bb6) (q (ReplayFast.packedGroup 6 0x13c429b855f0d3a1aa435187d12026048c3caceff20ae416c4929058824713c42af869d0d521a8c29b8007000603f4055879502460584034905720b64164252828f11f11f4635186a90d3a25244a684f10a6e000c4a784ab090e233441c90970fa224f414c8840927b1a4c49e9030929f13c42af85371e123c2c6d78f07000e1a4c24387c111a20a3c14982fb112a3bc24a6c4f10a6e001c00180fd03d202ac3ca82d30246058403484a5051e1bf412849498d3a1a8c278855f0a6e001c3498949129740947749021204612ac3a5848711062344147829705f6400c44ac89522592526278855f0a6e001c00180fd01561e540918069204a4084811828f12871d2c441493d877a0c5c6e78929868e0b32492c4b1053223e6243886b06251f46001829111ae1f4402348f58f523e02478c4b5053232b2477c06b112f01a4252828f1959210602387d1115d1c0e38186fe8f531ea43548f7c8f531a4c34e86a31b6a3dd47c38f890ed612a47c687a909ee14440f58acf118a231c29b88cf106643643f884890c023e2c2d984410e961ebc37f879905a602fc16747a98d3a3e1c25486a31f123da427888970a6e3b6414c8841090d071600184f309e21e542c481090cf611140e287a891cf1a747c348bfa1b222de29b8ace912f1a8c354869d000e1a4c27984f10cae14dc44b88670ade3da47c38f891efa12a424388cd0f860a3c14986251ed9219e001810510ce048c055489789e213cc32b87950b1215bc124889708ee3dd43b58f8d0f5e181c42b85bd0225225e2fd886f9eea21a63b58f8c8f2b000c43280ad01560fe43ca4867800e000c082858500d5072e00384ef0396036a432c00309e60714055485f89de1f1a3fec0fd000613cc3fe881c836b03f4003800303692176255848690ab12c457e87e2909f407c03f8fcc90831f0c46641b582c206d4036483f8cea1a042b3419f833e01a2413c2d31a8d1f1e00387c69033334c463481785321f0209fc72d027e30ea40ac18514f9201e14982991de11ff631880aa8f8f03f43e3865b01b51fe62d086fe8f8f001c3e346c98dfe1b2412847f18d461a743f2c6931002343455447dd8e961ca43f987dc8fc712c43efc29919191f7627987cd09ee22fa3edc6a30d3a1a4c18f842f226a1d0a3e8c2d301c602b23e3c0fd2126036c3e2c42104651f063a584a90626220c487853710fe1f0427847c38952425c846882d04a207ac37b86d085bf12a414982df0b4202623e0c4f703d51efe18c828c8f2b07fc05387948f5307fc04f87958c6213ca0cfc19f034617b403647938bba16c23c8c6750cfe171a3c1c0a9015a18ec0ff477585ca0b3a3b1c68b0b8d14a629484768eab07d40a14751888211dc2a584f08e9f1a545f147358bfa11da398d0d909e21954316860c8e1f1554220463d815218f405846438a3a190c56c46e7848a092405443f587ea0fcc373844507ea0fcc08480a88d2320f443e46438cae1a4432186810add137e14984a904a6137c244470d8b1e14aa380c2550e021c0e419887a8dfb137c24346f388461e6a373c0b10b1e02a2370c0070d26191418c842f051a0b4436fc41308ad110628884408d8f0fbc0ff466f88ae0e1433746c590021f32346c029051519be155828a8cdb31dc5a48151151908c632d82308cd319a45a8814f152119a60aa815314bd194e21082368ca30d0c084464f85a602b2323c4230dad191618c8c5e8c87195c3488bf30b1215ba320c65d0add189e400879a8c4b0c6414446218aae43646ce84f08c3b18ac31984f28c37065c037461389521222308c017028d176e41f89108a9b153428884f08b430b4c68045818f46215a2b9d0d70892348c42b45478056132c25042df895230ec16f84668a170dd43cf44bd89560a4419d444985de2fda220c51b08ed10d6306804a886305b486c442f85ca0c44166421f847e087a11ec813047903ce2ea80f2841b0904106429584760a52216c45d155504661ca811882970a8c0a5442b848235da214c01b139910463558ba284bf116412f440d882a33da202c4591a11100625e8bee87ff012c31243e9847e219a0d6c6af035906362c1818c87bb145469243db821a34f21e0c315164d0efe5f08a4a82c3003c0b04167902a059a105c6b1041508263588208877b00bc42742c38d52007c2d7912a85830b0c22582c0874b0bb467f432597b60c921b2c6b10c9d0ce61218b3e84ff0c6462a4051848e0142097c033025d02fe20c80be84730fe46e342138cc63642103c6b31b3d07ce2128d6083db1b0464b41e58d4a1a320f1c3b90df9078631c874e83bf17b44f641db8d5a29420ddc03311cd06e6145828d05420a7c69741b7801a01ac0878111036b0ed40d141b389f22b3a0d8c3fb0c6a19c20d6c7570dcd0696355836f04c906362c288f4830f1514182821282d310f4225839082c7184c33a8610827f0bec442412f8d7e2b9208cc40f0b9e054c13780f583160e04454885a81df1a4c286847d01d3161427840bf8f96196436b40b38d7a333a057c4470d0a1f1c338404b8cfa090c122843f00961bc410380af01de06d40dd812f01d202fc05986690cda190c56080f5159a0f743f1894b1252058c12282490486279438f8735081a2b2207ac243048a081c09780e9015e03bc0dd81b5009602fc0598641158a1e444b886990e1e) (ReplayFast.packedGroup 6 0x1dc3ee8ac106be24c43e881110d521a8c7f58ff714a60b5c8ba47d18fa202047d687c115871dac7e44ac192621f4403b8abf957e043c0868fac957f3e440888f948fbb24c43e88ab502221f7255ac69d1f8524c604087d110ce24c478f81111e4a01ec78a8a371e6205760ae89ec927b40cc51b8f888fa31f4449e8ab18d5240ea556c0771fd529a63328232840714dc1014a51946e12bc78b494b939a0a4c44090970f2924f63e88081126223d403b80750d5214e67f58f7d0a7224ee51b902a92631aa47a048f58d3a1aa482b47d18fa223463ec815d11a201d47ba89ed146e40a2468c0811e711f46040876b0fa223d40ae88d091eb221c43e87d10ed6020447a89cd00ee01d440788170d46217c1af825505ae1f0483c48f5810223463ee869d0f8241d2463c69d1fe922fe34e8fa68fa302043e8815d10cf1a747a447d18ed602047a7869d0f823d243e88f2490cb3e7c0878fe290bf3d4c51b8f9c901f3d844f6880e902f043c7b0880f946e3f6a3fccf51146e3e4a3eec69d00ee3fd23ecc69d20951f4603d89ed1e2a28dc798425d8526097461d47c780ee3f7a3e0c6a30f531aac09a83d31632181c6ed83fb0fa5191603b8fe48c830fe416744af8d26001c25745cd869644d22dac50503d512be18c8645059a0a241a382fc81031aa404043a38f8e43620aec4a9216e21fc52841238c0e4362061c07b1fa1020634e80c30d56057435184830d26001c809900d2042408c812874b0102048c1d184f309e21f4429b865710ce252a1d1c10d1f623f343a58e390906001c00184f700f623d451b900306f20e8c6498ee901fa217c86c85370aba220c49e844087472314463908310661fe413c41238d3a1aac81084a90906044c54e814d024613dc0f588c5119e20c424484870d9a1b4432485cd07461e9c2db88591275020634e86ab2042409435190230e96020c27384830352043c04084f70fa22192040c4a903d6231446788311b2a122436686d1010217341d189310f4d057655880c30d461aac2418641016a28dc09184f702ba40ec82c905b20561d2c14985390b6a1e547d0810d1f7627341bc888711022214426882d12260bec0e586cf0ed612c425783e920ba3bfc0ac885f090a1f723cac35f04a516d643c887b210620cc3fc8c3a8a730a4c08781111f423eec1af90b11399057635584830c8202d409184f7146e2ac406186a30d3a07ac43f85390b6a057445f45b593da40d481988171de114e60f588c710662314467887f0952020c27381a902222b3c4f684890a6e020481a8e511caa40cc7da85b50c9243643a585390df6181c40787d9206d190655880c30d461a7435584830016001c3d487c12076416482d85450f2a2344180810d1fd63eec102864109e613c432b886790ce15ba320c6a320b2416c3a5869d09061444377876b20ba190411884ef16f9190686c8641156923465348fa106be120c43284f70ed6417444ac60715591f06349800b000e294c03d90af157e0c040868ff91fee3f8c7d68d950a8a1f044e688d1051e3f6c17d8894957f01ec3498007157e3fe47fb81130f820a3c14982a51fb52afe241886509ee2b3c2a28abf209d219627984f1038a219430181050add2afe29b854521b2181c55ec76b20f52aee34987af0f312ae61488ab79056094a558c0c30d3a1a8c355848320ae2ac455b87d10a221bbc27b9073146e40c455d84ef02ba070c78382c10956324c14888c5178a2f34841872504e9057627785110a3613dc00380fd10be057406d810d09b6196c55c84490c192aee34e86ab09061f4427b90d90a6e2aec4aa8f0695771aac24187d10d3a3ad486c855d088214dc51b903109ee412c003800301fa296c22488b1157204340cc842d1f86058406c8379094a0bfc1814ab981fa001c00181130f0611cc0ca82d3112d2ade34e8ff50d56120c03d87a8956b1a4c86c8d650ade198c3e6876d0f312ac6351869d021e3e9c825907115570d7c5558a5b155f13cc27b8aad826a0f4c16987d30fb71f5c38040c38d56120c06187db11e92aae3038a5a94d301ec7f548b789ee22da061c6ab018629a43558a9d80f63f32534c97714af4034474c76b204d030e5348a57018623a403d8fde91d315343b5807b085e1a8c34e8e0d1fda1b844748fd6818712a4529807b215e2a7470586e101863f5254ec54d0ed610bc351869d1ff6385437088e91fb5295e534869d14ad29a634e811112ee296c5348a91a07629f63b5905c94d312a452990af14c239ac3709029018727b461d90b70186121a530c76b1d823f2437089cd206d296e825876b20e9295e03d8ff494a712a446a88cb14a3121c22781ea92ef181c86c860712ed28f64e682930f86220251bc00712b127de34989f38abe369418f90d90f961d1a3edc54d0fb523a689a86930fca200429b874105fe0c7461d857311d2221a4f6c29310fa221c4f5c2510b4230ea4f3c6010add27361bc8b9c924b249486c49b581fa02a2370c693000e1b8418c89b1870a0a324c1c07b1fc925de58c83d30e7a1f524b8c5bd10ad0576003815c83970a4c189415d81fa424c0b080db0396108432d815d0465256655984918d260c5c24883bd17b203124aac4ab155d1f6e2af87da929f12a4775494d8bd61e7a4a4c317025d24f60cc828f00d124966d2831f1083207c070412391ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd5e5b088bd0f8205341ab8ae30ed602d4087824b00ea1a8c7a5906b1d7241e458284ef15fa0efa1abc0b5021e092c0a686f1160a0d5c735904509de0efc2aa8315046e01d44908f3886af1dac1af80b50d26001c1ab887f00ea1cd427b81c51d4641b48378f45077e1d2c09a844907a61dd4169866f1a8e3c120e2c10f0d26001c27984f10bfa180c303805b0a9611dc7a784c903891cd6349800b000e000c23284a5096a128424f865d0e6a15b4782868716a11cd632e854b112a3d3c76085b90e6a1c3a3e0cb61021e0534432859b1b9a1dac59184ef1f5615541df8a3d0f8122f68258af7117a2aac1dd4b61821e020481f905f1f460d7c3b586a320ce418c557c607155d2d7e2cd8b231ec12d6e3f28ff8960b1c7c5828ab495ff39ac8228aff1ee92d560878b539f4a2c8c7a94b518b1206de0db806c9697181c2794b49861a19ba4f5c29313d52d1e3518f78967f0f244524b3780ee3c4a598cd59039519be18a866e964f01f481e4b25822a044a57ec6070aaa0c5411b8afc96471a4c0038aba8d9342342328913212e1b22590c4a5099206d258fc0fd01552c7603d8f7096371c3c30085fb0ea12c4e0f981d4961f0b4c17f825c91770f4c09a87d305a622ea584c0071b4a0c7c2b181c901c11c3e86c870f09e513262dc84c909412aee2ac88dd1a0d28f618a82371243155c2aa854b157512be0018a3d124212ba583c379214513be86c84ef09e11fc634980070aae1884251868f0fe21cc2582c693000e28f42ab84510ed2122a581c0070ac636942b5831f01c2105c6e44925800e157c49247298d9a1ca43d187f30f311f9634980070aae1884251868f0fca1cc2277c4ef10c605b40594b018b72128257fc90b0ab2218c21880b295772bf430385fd0dae11dc2dc8aba95fb155427984410b722aec665813507a62bee11c81d495eb12c40c2829700912bbe33f86870a5620720d9c29704e9020635586a3010206cc8264ae38d464132040c08103664032040c6a901012b26442853b15830bec8964081810206cc81d46e18e9604fa040c08109f206cc3ec81eb159e21fc29d807913da3ce4735904f0dc240a2040c1b30102411255ad06d1d4628f48174a519f9a04447d841b38d5206ca49bc34b126d06ce35581b28a730f3c16841b38a7206cc80947dd82223eea29cc6a9036614e43ee8feb010201fc52847dd82221f72530cf9d021e3f6a29ccab514c22b043548115029a044c0d481b300fa14e2560c1b311e92ad60d98a610d522ad4087807f1fd52ad60d98ac094c306cc0408a518d52415251ec6e1095d23ee355901e917f2b2c0888ae28a07140c56548bd9fea043c7d348a18d462ad2433cff502223f0a407cff10f5704447df46739f4a04347df459b9f4a043c7f84599996e1e0a2bcc10f1f3106ce0d98ae50d46166403f81b3156a15e42cd835f0b3204540d9876b029a044c83c813505a6095403e8879127a420c4e6459b83660eea2bcc1b30af2043c2cc86a300fe3fda2ccc1b301021a8c8354579836624c21ddc6a30d3a41c20d9c1b300fe0eea234c5052136354423443bb8d560eea26fc0771e890eee34e87ab03660eec04084df203d13fe3f18299105e21e43ca435786be1a4c003887d06ae22f43ca44df86be045425481a901023a947508113029a203c81789ed05be137c85b887f0b32166c24381eb0c9213fc2bc43bb8102407c0d98081077604347df8673101f020451b87f980f63e0a3d5c08120d119ce51e902e83671aac0d986730102407c03c8ac48ce706cc33987ab09f21fe40f5807d10fe203a3fcc7ab00f21a7479347ab81023c8c577850505ae12a4656829300ea2bd2339c6f10ce61eac27c87f903d601f44658aed159e1e5403c853b0526294479847f98f5601e443347ab86be020457b8f4505ae45dc2da46738222043c33984f90f5607ac03e88c521063e444e6885e8f57043c03c869d1e3919ce08783bb81023e920d9c08103660eec7e584f90d3a02047e586931f9e12a403e8f5903d6231446784870ed614dc29d8fd31fa2200418f8746877704440d980810776407c27c81eb00fa2314841876b1f622bac813837911f62c62281c10f15910eee56681b38a06231c349800707760d7c339807d09f206cc0f5853b119621fc57689ed06ae1e5412a8375051e0b4c14582cd1eb60c7c7ee43bb8ce601f427c81eb10fe27b41dd467381023fc21ddc8170ff10d5e43e88a104aa0eec1ab4503917e1dac088810f0a0601f427c81eb159e2314465887f0a76420c57689ed10be0d7c12a82d3026a298483d45038ed612a4087808301023a947d28ea11d4641bc1af813516320b4c17f825510f221f4467908310fe12242438c3b03d6119c32485c9205e140c27f86730dc21eac6ca906c917f02045588af700fa043c45f835f0d3a296c7c38135163228dc16982ff206209541bc8b0e95ef1a748344af59ebe28dc7ec4aef8d3a3fca575d003146e3da23e8c07b1e4902063e8808115cf1aac8064ae58d561a8c8114ae38d563ec256ac6ab0d52404a040c7d101022b1403b8acb0fa2020435587c111d12b36355869d20412b2e3558fcc95931aac7cc4ac7918e043c45f4ac58d563cb2560c6a91f412ad67e281111fed2ac655a8111118d24c63518fa891a33ee40888fe28fa31f444688ab08fbb1aa47dd47d19262) (ReplayFast.packedGroup 6 0x93c1518c39051609a419f841b1b56115a331c7ad0f3115e63b58fc08ad736ac01c45038c7214d2259c7d711fd077e18b83be82e305c4492417f83be04bc259817f0cca2922234c90f0da10d5e03f8864838b04fc04bc00b012d04fe040813f06ae071423444af8abe0c7c3de80dc88d33ef40868fa2838b020409f8357038a3ef40888fee838b02040e28357207d0716234835701020712234c3570102217c28184af06ae020423487348a5301ec7c0446981020d5c3b5906706be06a408a8003052601ec3ca8f8110f221ec4fb8831106641943a581cb096a3c0c23484610dfe0b4c16b8bf70d9e3d0a234c1a9022a0d5c040846911923d0c27b87fc8a0701fc1ab808120bd12be040852906af0d5c09f88d106ae01fc03d84ae896705fc0ef80d7025d12462e2856a813307a4169809886af04fc1ab8abf06ae04fc55888a106ae04fc2bc880f09f2140c34984b3022231bc252807d08ca124443f89ec89671dac1ab813f0af2203c27c850306be198c7e4813507a60b4c12a870110f61f5c41987cf0dfe20043a584b28cc70d5c09f8fac8af31b0c378850306be0d5c09f8693000e1dac2bc81111c2a3fec3f285c502fe31bc2598537094a1d2c3948aed0f2a0954149829905a63f6c77082cd17ee2d222bcc13f1f5a2abc7e4450386ae04fc45f44b39f8e04447fc4171800e05c21abc07f06ae205a0efc38f0b8a077c637435789662c8c1ab813f00f62d4c0868f5689670d5c09f867282e3158c18f856b02e203821abc6ab035204540898503164612cc2bc83570a0612cc37886c30cc62c1403d8b230cdd198e591862180f63db22bccb230d26001c48e8e391a0e0efc1c785c518de155452481df8516077c0bd45038a06092c47d4503896604540d481130de21a4c0038ab5205e1c7c51b838f0b8a05fc3d08d850cc615b2259c6ab0a062c8c0d4811502261a4c003807b096636d445e88e71f16341c14985c518de1d2c29b8795094a2bb43944503835204540898693203e2bdc14987950b8a31bc43c84a500f620c47c181cb0ad641b209fc6ab0a06020409f901a8a071aac09f85030af23f3403f857912463f32281c13f15ca04fc3558931029a0454089850306f2188427c807d159a3da4492876b204a409c3a58b19026a0bfc16982790dfe244c44046219c721a4c003901f117a341c3108537204a2c1c182888515822b32498c13f15cd248e03d88bc92430c1489647298d2624444918728917b407c5918f688a0704fc281807d1241140e09f891d117a04fc0a6892100ea01ec56286ab0a0604545658a370d26001c71c901f1a0e0efc2aa8a3c924b2c2458149218d562baa48ec6ab200522f609f80810a531aac80d45218a4214a2248ce151ec212447ed48bb85a6341244ac0771e851fc603d8fee823f061408f47df896a32323e0c4b50fbd1b3e07e87828967001c1ddc6210aae016c86c413f827e0eec25986c980fe4112259c081207e2c8c1f4c07b1ee90eee09f81a9029a044c08a8693000e1b241bc83bb05262734443888100fe01ec03b884d105a1a8c3e088950fe21d2c0e586cf094a12d425984a10b660fa40ac47f18fe22c8c581906c8fe33e0c3f88f8a8f830a4c4e68881212e0944169888505f620b40a6808110be417c7c08f43059a249417f9065225a072c29b84b507463c0a364c13f0d9201fc3e047d98b7e158425147c18f821f6440bc07b12411f6603d87d9205e28dc7c147d983522c8c3f88f6d0cdf3e2c5918db509de15542a58537000e0efc17f912d0ed624747c6882d0cde3b6425a8299062519be18686930cde13241e487eb08ee17ec3e947c181021cd6816808100f61f02364c13f07770eec03f8af6877702040e28b2306af01ec47341c58d3a418209fc13f06ae05340038003118e044c70a8fe30e6a0a4c4e681150d46221c440888510fe425c17d825105a60b5c79282cd0ed60bfc7fd8449038a166c27c807d121211947b08ee1094a0c3c6798d45076a05820e2c6c31c2a02047f78693000e2d6c6838537225904fe1ab814d01021a4c003810f038a04fc27c83bb207e1f6403e8f7500f23ce44f6887f121211945908efa87770d5c0e2813f09f2043c1dd89cd12962204364876b05a604d47d543bb86ae0de4563835f0d3a296c58c813505fe0b4c5a141c5821e0eec498894b15c504fe040813f038a40fc257d04516463dd20e2c13f021e0d5c04084af16aa252c40b413f86ae02043498007038a40fc73590450fb2188482783050e9604fc29b8d06838b02d4087835701021dac2578817139a252c440859b1f5601d44898607038a13dc45d48178d3a22f2257cfa30d3a252c830435786ae29847ed8081205a40a434e86a30ed60d7c8189033206e2abc81784f900fa3db4584813515fa40d21abc357095e0534089807d102d12be1ab84af00fa1a8c49e4aab8d4641e242fc6a320c512be1ab807d095e28dc7ba44af80fa13e4273876b021e117c42f869d06be2aac378824b146e04d42578f871f162bf6169874b0e060952555ca371f191f0651b8f808e6b1a8c7fb435786ae3f8c1ab8735029a1dac3e08b2516bd1f063498ff11c2a3fec1df830d062a01d47928b1b08921ebc2dc892b070a1e7a39ac0811fdd0d5e34e87c116c20d5c57f873512431a8c44ad06b16463e2239ac76b06be28dc7c18aaf1f19)) (q (ReplayFast.packedGroup 6 0x1cc04680a50222355c71c8e15035e2c343fe40a585a602340528e391aae06be72981c511b5029671c8df30492090c5868e6b08be1a2c22684470d1e091c05281a9021e203c1b98d57038a3a540c2835f09ba12ac54740a59b6a029408a807b101d029622682490486111c123837300f635046e2818506be276405b8a5e811b001c00188ef1c7101ce03981af08ba2f1434c407388be1a3c3428d1700e606bc22e844708a21c4417e80a5001a1a740464bc5978a01cc22f868f0d0a345c22684510d621af404682bf13e92f1622f868f0d0a345c223845100e606bc22e8cc7001e0bf4388837b88ba43ea039c1af00b601ca0d7c45f015f1a3c3428c170a5501ce12182450096074c164845f0d1e1a1468b82d309ee01cc05282f3178a02bc69b807b1a8102be27b8243048a074c22e8bc521b202bc22e800d006e394c27b84bb035e0dec03d8da286f70dec25a8eb4835f381470c84b506f502be025867d0d1e11442b78811226a06bc35d8741015e1b14223843f07a92f1686c853708ba092412188dd161a157c5e2816b035d2f1634784510df2117c34584dd04162f6a039d0d90a6e090c122804b03a60b2422f868f0d0a345c16984f7089a0924223845105fa1c44385807311ba2c3415e8bc504122f6a5e2c451089a0af410481af88a2113415e868f08be1a2c26e8243048a2e8c5e28499195a2ccc5698bcb035e38125e2ce3d06f6396224cc299052e389a039c07321b214dc27b8ad709322f145ec80751b722b3c6d64bdb9ab62b3c6a74bd99b162b3c6c14073a1b21174121867d04921a3c06c8ad721b601ca5e2c67d0d1e1acc357856e93c3010c4f04bc188ba42225d1cdb71ab612ac74c48ef8492091c4774b9d8b4a16ac23b4b8b806a33720cdc01d0336051a5c4c3b712730d1c16246c78bd2068231bc6370d8d220e1458341051904c626d84e3002a04c2107c6a1041d210e01381768f4f1a9c13346f78d261c522e9c7890f9d0e6632c860886930e4435f8288820f165408342b185c60ac41334337879a0b4216ec3f908ae0d1c1a48068811f0a4c2548acf11061bdc2438475119a235484b882d215e094c369827707be0e642e9808f05ba24e43d342dd866e210c16e46f7959e1bdc44146df874e1b7a315c7e71aa61f3c32c862b0c152e1e41e887f0092119c0c18b858b2e051a5c1c38f00660a2a3efc39f052e42ac3ef42018282051c31b820082e305c4006466d8d661a62334c6690cd92e06315865908ed2dfe14890b296170c745854b7d8d7631743a04533804214ca5bdd0371fb617e481747398b0e1ce45274b778d6e1d0a5b8cb7102c52dd60078cc68c8319040e84b718c1a18b4278409d8692027417e4a6981b229a406e4287805e0a1a5b6c5950e55041e1a8810696d70b8c18682cc96d320e41488de100912d9e20d834508ad19ee0558589019619ea57ec69b15f9177631585dd0caa11da0b6c3a7075a1dea096c16d0a2604b486c4b65a25611f42ee8ce096c7145c23e470f867e1c3a46bc6b308a9168614888d70b4209d25b0c6650add2d7e35e90c896930dc4698482b8d4620aa31dcd650c7614d2565c4ab1991102635f8b48843f102410f423d8c9608f2563c029158d188e00c8aca81e7188c079429590260a52127c029049d1f763ee8fea8297112c0a544298d8610a24f4c69d13d12b0634e8ac086db00741b6491d8d4e24723ecc0310fb1132635e84c88f7f1aec3df41ad8d3606b20b0c02502c121c600a88708a8f1acc2a34af18d7a31ba192caf106492d6e1a783af05792d5628e8bf308052d4e22e90908e1f076421083288bfb17f4301870e8ea307d40e845fd8e1e17f43a84b5188ba0032592c45b21212c8618c86bb05112c2e188845695671a8c09e41df806e2acc0ef47cd8fce1f32190c6bf005e0c5c55989b106412c261498702960f0bb409d4b058aae454a265c4cb0dd5247e2c8891e92b300bc4ac4b0388ba1ad422a468d8d6a0abc34643bd88b62e2a190c3bd062e0c845bb4abb80622aea524c53b090d271e52489c695ff1f9c38e4afd8eae1b9257bc4d908e52bae1d7877e860f44b4183848695cf0bb43f38716938f233c8418487138e09d2563ccdf16160a8c61c82e3158d12ce3a584b30d992b962548293018d2b8e2ee879e959709a413582a105e90c861c5832105192b1e1e08456958b082c375834f0df12b063d687788c87190c2014abf8d622b5a4f5d0af13d52ad603e80751e6d0bc617883c7059d0d361a6810895631d5c374482b8fce20aa4e3c28f138d20ae3c0877b0c3a20aa557c2f30a3a1c62524c7490e5928f63f38780946f04fc22f8003123a0bb4342868f0dce313a49ec76b20dd24c603f87f8901f203c70a49258ed641e2491c76b1e19247600182ed19f510d621f8685088e0f5421a417f8d7a001c086811102fd23fe28c85fd09e520ae2f385b08e0720ac12846fb8e060942259c4b30df5239e41587949193197c36b46358f5a22f43bd86350b611f6e1ac87da86db0ba41b6424f9616093a196c74b065922fe18c83be917b1eb43bf443191ba1564218890a91430bac09d485f801605aa42cc2eb04d5205e42c88a6901f043c6e647fd80f636d23f2c07b1f151ef63d6826b0e6b1dfc0d8c1b10ef51ca63bf877b0fd216c2380c4571a8a1b3e1e682ca8cdf01ec7b4424f99be) (q (ReplayFast.packedGroup 6 0x16c05745f19d4611342238451087e01fc49540af811a1a2c33e82490486091434786850a5a02bc2eb80030151023639285f10ec60234708804b00fa3682046c6dd089a111c228843f0cd2023236ec05b00f21b723d3c6a315fd1d8e2f8804b00f601fc6d8475380222f02392c05b09e51c1616480d8843f114421f88dd043d1b762798ea28cd306bc496454187aa203a299c011198d14c618c82cc89331a743598ad6891b003c24688da891f092412180db00021b9a246c0730dcd0cf612482450ea509ce08b8aa0843f155c19441db8d7a224a044c2ed0f4d012e2268249048611441238b0d0096009404481db043e09cc2478a6484e7087c34982490486012c01280d9063e1a3c22881db0e560bfc0448537161a1a2c226824713ea1e5c14782bf002601ac25284db04e63ae417685150e3109ce1398275110e220485b882d090e3a7c1898e9884e7393472f83071cb1087e0ed82490096091c139821f10e20c0c19e83c5838a3a0219ec24904862c34123845b016e113421f83910112111c2288261077a0afc1b98071091a19a46e6835f1c710c0e05b8df284e7012c1248247043e116c43888dd0d3209cc001808d1cd201fc70542738096422409f8e64843f076c02580250492090c586868b089a1a3c228824713ea2a2c15f869900261ab436e41db8ffa015e22d88d68097087c22d88d70492090c10f88dd161a015c727805b00fe012c1e98e0683571af459540578492090c5868d57043e00c446e83c501b2036c29b80570932113422882c505fe06ac18182731cde39a4716825d05a601fc0ed4273816e11341248243087e091c1bc839114de2cbc4fe8151007e2eec2468272860702dc226844708a210fc4a08ddf1876097444082d31bce425c3738795002e370a0d5c0b70606126429982ff016e11341218245087e0cf46b8825d05a60e446bc813506f235bc59781ab15a10cf617f80791c6a0974169813500ee38420edc1351c15015e34784510e5611341628249048a1a143a9833d0a8214c43828057094a076c29984b51cfa01e46be47059aea01e47274541849209143a9868f0d0a0bb4353871904ce00842964057849209143a982ff08b6015c299cea900f2362a02bc249048a1d4c34784510e560a5c13a8887110a20f417d8c8d00ae44b475680791b25015e12482450ea61a2c34786850a6613942968ad31786150402b8d7d1b1e28dc00645418126011a299c249048a1d4c3478685004214cc356826705da374c2988d5f11190cf605b83039bde01e46b5421f9aae09241218b0d016e113412284470d1e114421f854114be2a2c3b18de30ffa0b144a0870509620a5c6ff872b14022b4c5e6874b1bf6087c6ef875305da35ac0488b90843f355c2a08451087e113405b84470ec61ff44a084b10492297c1218b0d058a378c14b8a010d1e2a2c382872b179a0cf41238a73166637fc69580b513da42dc1c88489090e0c0c3268725043e2dfc1ef825c8ffb2a2c0b547638a82355c3b18a470ff92a2e22e80090f2d291e25588c31d011ff62a08a470ec51c163478451063e200416690db0d6e1d0438291348ec7297c53187fd016e19f43b14a638492090c58680b7089a10fc1c84a5f8d161a3c27188c309b915066ab824904862c3405b844d087e0e44733805b00960f4c70780b71bd639341bc8249048a01fc03b8e931b061174027816b0a820c0a3cbc67d0492090c34780db0f2e0362510d14f04ed0966041868b0d1e006c12c4933902617d2477c001225502de05b8e6a91b70924122800f01551e5e18f856689331e5c24c8e588f2f0a4414b8e3c8e4702f40608b72886b1a9438e41bf8d161a3c24184dd037d0c0e345844d0d1e114427182c504e509c60168b50830f1454099417b852209d20bac67d086902de05b8d570ed63b040bd8111004e000c0ba8e1482f7009c345844d0486111c123884302f20dd41c7878f0b6617147298e9502f63a040c38013002238e41b98ae50e521a7475a41878492091c034806b051e1294063417b8492091c00a806900d6135413840b7816e044470a8007000605d6124824300f636d406c805b00ee012c6c382c90dcd02de3b58ec10076090c1238797001200cc01a802d1ca63a546da88db016e05ec1ba81751022215c75a8a470f461c8a0bacdb51d2a394c33e82490d1e114421f82471d7a0ca42b7854514422a2c01f8302816f1dac7608797001200cc729802d1b6a236c01a8e950cfa0924121868f08a210fc2d98175030e0d4c5bf8e390d56436c75e83290ade15145a280b71441236e347845105fe0c1475e86b7100220445338d18830f3a54729803b0d1611343478451030e3af486d88110d560afc2718a4704e51e5e121824702ee05e41ba838f0b6617143cb878f1ca6224c74a803b0d161a3c26e8e81159612ac71c80c70d560a3c14b86eb1d69203e02d804a8ffb090c12387fd1526298c0aa8aa28ffb1ff464e815116ad1ff60a9814f16dd1c4633e868f0ad2090c0528933194a053c5bc45418a822e8c73b454197463a142588d4884e311341248451048e0a3c1628271018d02962a08e93014a3a7a2a0c53d0a8a3ab21e2c2490486158c1e240b9848602e45ac41af8492091465840a58a7615046d6408d8cfa090c122868503a607441e9860880e70b4c27b824904861a3c342845f1a2e) (ReplayFast.packedGroup 6 0x10740e846818a8a0c1a0ffc1090d0207fa575c217040608ba3f0c68722190cce19983df086d14fe3f0853f0b3d12e61f584b88b07195c2c181ae95c70b8c68a816e92530d044944ad38cba15ca336c45b0cd9179e2f38ae28cc71ac433145c18b82155424e4a5f881a11ac30084f28a4b14940d741398a4e04e2475c6b714bd1ee63dc85a711d52abe5968aaf11be2b62469c8d311b2130432e8ad28ca307640e983ef19e90a16067865085070e9c16882cf162e00e2025c283050a012a554c01d1691249e34a892681130bb40448927859e0b341358cf1068224723afc8011552343c3af892695d3177458c4ae5876a0b1237ec4b10dfa22ba570c691008d2b7609a8b0f16312b4e00f847d2256160c2a44ad18e4234ea39cc7390dd9230601388c09597009c008818f157f01bc034859309b507f616782cd079a0f1c0fe4ab187a6369254bc50505ae2e92545c30d070605ba227d0b710fe121c227846494cb181c67e4a63895212d478141fd861a05ba0a1c1fd028527461a18d4c825310944e840d3869e0ea40b7409181a602440944a5f90021d0252ec1c121bd0e061ca826f070129562bf89e48afb15fc2be8a1306a230aa523c449081300a4204418b807e0e5c2ec818a83db1a1c2f081ed0add28ee1ea841505991256240849508f11ba62ef81ae867b104c19e439987e205ba08bc45d0731024e04981171da105e6004800b0cca19740bc46e58d2a1a5c37486e506820edc0b74a379bb62c624fec3ed13eb0f3c0b745618ba21184888415f89ba15840af49f1805a318a36cc6d90d31279605e832f01f1278e1dc85ef21c127463338232936f014c87141518c66162c0d7405b8b1e016a0a7c9b7029e29ec0aa8a6e829f053c0a88bba936f2cd452e8153165d253e08d857f073a329a4a6c24d128344bc496d11705c124ae16082c5068e04ea48ec3eb082a05ba27ec2d709fa24363a586fa8dff1d2c18986ff10662432025c41b00951cfe3ab873e91bb001c000825308ce0d645c241878eee1a946dd821f030d236e30383d30fa522fe278888f843e13ca438c2290442035c1688c5f07a92056357869b1561128e2df84a2901f3bd42548ef68ffb0a4c77684a91ddd1e5e773894f1dc91d8e25884b520711c965f2861f17a91c4629384808e0b17ec279470187da075a373c44508960dca36fcaeb057d1b7632b815e8d1f00b411081788d17020434c4685871e171402f464195fa35ec3414451878e190202fc6bd08b607b401b8cd5001a017c4a68d3b0dc61e7a155c45116a10a9e15382ab02dd13362c184cd08f90efe00e83be8cfb110c1d782008cd342b413a46238b0a164455445fd936e1a622b5c0050d31012e025856a8bbb012c585457380962d922a4c04b173915060258b668a43012c5c044ef8096177225cc04b0dbd04b6025812c85bb012c16e448f809617f2246c04b0c4511de025852088af012c45f445180962472226c04b0e01111e0258d1c8883012c27744098096102221fc04b163510a602584408823012c2b9440d809636f20dcc04b037110160258ddc85eb012c17a4401809636321e8c04b1a690e9602583a4878b012c6cc43c3809635121dfc04b08210cf60258b2884bf012c12f43038096103215ec04b080909ee0258d1284b3012c20042498096341a123c04b077d0916025888e8073012c01c424380960f4210fc04b0a9106fe02584b8835f012c23b416f8096115a045c04b016e022c10f40b78a1a13c2050c04b00621274045c5dd21b102161a58ce480e7204c205816e80b702846df404f88b21aa487d404b84860914025805b03a6013c0d781bf000e13cc3cb8b4c809f02dc33e804b0486091402d81d30d1606fc2e3800703aa0c0c124804f01b20b245318073048e022c043808515c2054c56e4073809e01cc13d85171b0d013e735804f04860914025805b03aa074c00380030ed60962045c247016e19f434581bf0b8e0c0c12483c30492090c12289e5011627c2123c0b70cfa090c34581bf0b8e0c0c1248247057a278c4ed815513a10af61228247010e021452a427b837e090c122804b00b6074c003879684b3012c1e98eb100fa01e40258249048609141e98d971b821c14054421f8d6643320dfc1db00e504963568124809f01cc1228249009e36d403a8d8682eb00545e040af8a2a1c52025c0730d52012a052c74b1029012e05280af088e10fc025854081731af456b40af80e60914124804f15d1029605b844d087e02bc1c8807308b21a2c33e817500961a6486d86bd0b8e02946da40af80e6116487d40a5814a19f4347856d0606091c05c871102aa054454b408d8d5a116486d4073837e016c05780731d02023427b8243048a074c86c83c50a6e3a545678eb4841f004c10741bf897602ba039c0af1d02023427b868f0d0a016c0df80730a6a2ba446e90d91c1e14dc56785f11c3101ce0df805b015e023474080730d161a3c041848d0dce350413d90d9059a087c360847109ca28ec70c41bf815e11740468e8100e601dc03d8669091a1b9c12c8d37085206fc6dc88d71b59096674080af0cd2123404680730dce0cf428e868b089a0924121868f08a2237424784dd04b2157c5d186f9161a0af43d686ec8cd301dc02d80af15d2237486c85370d0a1a3c0468535015e3a0427b8bd90be31a6c55f40af8be2)))) (q (q (ReplayFast.packedGroup 6 0x2e845038baf0b96204c120839307be17d411e86af0e4e195c5ef407388c202f407a8072818303045cd40f59026392473c8e871d1e2e645d38a0b060a12c404a8da91a9607a46bf40c18816101c5d340bd8476090474689ef13f2282c3938665140901ce23085d10c3e15dc31f8825221e1672026c63f17862f4c5018bad173e2f745db8bd517261744120857f07260f7c20388130bea08f435787270cae2f42013c63f0d260994222832b004e03d41ca804d00e6204c20580bd1832300c5098c270afa2fec2e8824104de046406086171852196c32b80df0e46308c2428f6a8183240c2fa88ad06b60df205ec40b102618fc30f80bd1422307c5fc82410af617243ff89030e4e22b460d83810cca055459d40bd8c3e0e542e8857708c202f42b0890301f217d408a81e7115a020c0f18145029a0e0456d40bd8482391c1378a0c80e70e5461b8bff184230b450b8c070b92101c137857708c2187c12081191c9244441b085f4809b18fc02680bd19a231840398c8e817b0e5405e846101ee09346238a2f080e09bc72480c081ef11842bb81191c6238bc13780f9012a289205ec61f072a29146438cdb18b209042bd83df049a1724203826f1c5217d2026c3950c7e204c205804d017a187c07b8a1d1452290c13783df049a17247ff8e250bea44bc280892c81ef187c1ca85d10aee118407b8a1904de046472380f905aa17d207bc3df049a22ca05eca3f1456287c039c24d04de0462026c40b10260e5431f8241018203dc2bf804100e6310c1378119009a0f9416a83d915e603ec63d884509c222a41848381016a02f40a68a5d169d01362bf85d1048218fc21b85f5009a185c52a8c8b0cb62d3a039c2410816204c1ca807281ef102c409839518fe01ce1ef824d00e50306120861f0af6025407c80c10b9232141ef894c818302542bd82411052240c43b8849066603dc2848c41016a030427384f5190103e630f85d101f103d607a8a2718f230046398c7718e20904409861f0aee02542e480f99052212409340f581ea303c6058c091822283c2e4861f0aee01044098241105221dc07d807501f103d61cd83df049a062c40980f51896312450d861f0aee11842e882410bea405c3fa9018831728e464f8ca30afe010404a8127108e03ea07ac813081e03d45188a330ba2187c2bb8461116503d62078813048201ce897911705b5009e0138ca9181a32846268a3518ea204c1ef824d012a103c120839b1281009e31f869304ca0e5407a8027180a32246488c45145a15dc04a840b04de010407d884512a222a43fd876b06f9009e07a83950c7e01cc6188c35184a2ff450a85cb1026102c2bb826f0482010408c820d03160d6c1f083d706fa2b7c60988ad0db60134481806d13ca18640138b3d103e30ca0c5c40b102618fc2fa823d0c321c9c6198657185d01ce1ef824d023209bc6328073144504667ff900509524002039c40b10260e54120804100e644bc307911705360b84137809518b503d61ca8c1d19b233345208c8307be204c205809504822532038c071031603d44f083a1041a046455043a1981a326c63a824d0f2d04661068cd919ae0464629420d8f2e1ff4779826f17fa093462240f58856216c41d803d01ea1e5c3fe8ef31e0209bc2308bfb049a310a07ac03d0baa03d46208bf918b2046c1ef88130816083207ac3a1080e09bc07a8eed1de63bbc0a986cd10d6184a41dc3a1047e21845088a1d1452291452183df080e054c039883b0701218602187970ffa3bcc780826f08c2287a42dc85b141e289c518824d00861e5a42dc5d5007a216c6388c091892327c08d83df081e204c106485b8f2e1ff4780846118e60934605442b88562a145468a9513b62a0454c8a931536103c1cd861f0aee09041ef85c9126510ae21589d513b2275c4ee89df049a09bc2308ffe88570e54120842b151e2a1c5518aa515062a7c20385c910260f7c30f87258af617d2215c0410f2e1ff47798f0104de1184544418b80e22d940c58a6b14fe29bc5368a7b14ea29cc4e983df1026102c1c985c90c3e15dc12085f483171754215818b171e2edc5d48bb5086702544a7442b8baa08fc4fd8a031416280408d861f0aee1184409911083170e5c2ea823f085615fc0c5815317d62e5c3928bb11026102c1ef85f488570e5c2ea823f17222eac5e18bcf07be187c2bd881319c5062e2bf803f03161e5c42d8861086622a443b80fb08562e6404a8bdc88570e5c2ea823f1026102c039842b06fe0d6c5d64b65972a2f945dc8be914f22f1c5038baf02a608fc1cb818b07be10cc0394a718d6e1f9c37749e194e227845204a71808200f455049ff977e29c401f89fe8edb1db434c46af8d5e186430f8be68d5f2f5c30b8bd28b2b16541a891350d5e1be25acc6790d0e171a5abc50d035d297e6558b63113a161452f4a3d8d4628f25a6c6bd15752ade1498ab68e7f1abc39f40b78a9602da5a4c3dd081a153c3bb4b4586e204ec5548b890efd23263cf879b0832232259ac883051a36ac48e429d83ea0a72048c3350121206e055881b01591c3600180a90e1a02c2599c6930efd128e35e84a2965f16142c980da9653153c27844cd8d3e128424f84cd0d3e2b4a58dc66501ae194a587c2211087063c4214b0d81020032585c02d0f490a162c4828495ff1ac43cf4afd8826) (ReplayFast.packedGroup 6 0x3e606d856501f100f63f5803c83831eb415f41818b1e11f20b3c5ef0f3d041e2f2877e81f718140d740f98aa606ba048cf11005e3cba020ca3d00821a8c3f3877907660242069c67f0d0e14b204fc34b0e5502461f982e702de0f3c3e782d1084600e2020c6a30fce1de43d387170b1a097c22e809f020e199c0208dd501f5010604f87a704be117408384250cce1a8c3f387170426034c3bc858d08b603e4004800b08b2001451e83b30de21eec1f5816f0ec20d3c1a283510536037403687af0f1208d40d7817d0352070430a874d022a01044bd897512fe25e42e883e70a7d01060b389bf139226844ca89670aea010404841078fce1f3c3e6862d0cb6073430540d3813e1f9c06987cf103e1f32069c09f04be002435187e70e2e1de451e83b3042604a40f980d304860d1448340d3813e1a8c3f387790f4e1c5c2c68dd50cce03ea04fc6a30fce1de43d387170b1a097c07c8009001628f41d98107013e174c1f584130a82034c1a441078b1a1f9c0c087890f9e12e43b0829481f31784083862d0caa06ba04fca3d0d461f9c3bc83b30f4e1c5c12f809f039e03e204fc45b08ba16343f38273013e1f3c152865704de159c3ac8242854b002407080db0686247204fc58d08ba1164316852d0012002c10986590f96036c305809f03a109ce00487cd1aa6084c1f5841901c2036c1a1816e839f116c2f08dd1020f1e1c3e640f98fce09cc560825f00121a5c3d386a30fce1c5c2c68779147a0ecc083834f01f21cac59a828d0e6e1f3a083c6a30fce1de43d387170b1a097c22d8459053600240028267020e073a07cc0050d461f9c38b892701f10a6e2f584da820f01b403781070bde11da0e7c25f08b2001422e87a70d461f9c38b858d0ef228f41d981cf053618b4296860b07ea02f41b9429b8f4e1a8c3f387170b1a1de451e83b30f9a354c1f5841902de0a563ac846c84e7097c34b88030f4109be3168657220d097e3d386a30fce1c5c2c6877916561b5486d846c8483195c2fd854b035d08fe5608891041508f6122850d0a26097c15e90d8847700d46c2420d95e21acc01a838f054a1b8c04a41e987160e140b741e7801e2c920c5c6a50a2a1ddc1ee818a83c7001c0018ad30941069e01883ba8317129c63485850a91060e353849306062cb20a4c31f059a016c06e4131806224ba093c679024d047601280fd14d10466254831281ef116c01b81c5001903d61bc87de81e7110c17781fc81831eb435886630f3e20141c840bd83ea02a204ac5c52189024e2a28b8d060a221417d872c810b20e484b908d0092060c46e407389821332038c7e70d5211f43d380850e29013606d87c501b9010e2108b40807f19dc33f8b14807b0f2c3e740278f5e07a41f8802708ba116408e80050d2a1dc40f3826b0012002c22d84db00e21dbc1068675009a19c408c806d015a0304098814707fa024c01e807300121a5c14580431312257c4c5896912e60e4c01f80f280e7083433a81e907e201343d880270ee211643b7811908b6136c002800b0012079c338807100da04c40a3845d023a02b41fe8093007a174406086f10d2a09ac34b87890f1e1504209828901ee0cac3ac88e5008626244c7898700e6257c04a80bc8087116422d80f500861ff478040438082010c4ad4131877204c2060c009000a01b433a83f10ce21dbc00587b1018204c64f181a70b86052451d81c1030212dc2a0845281830014056800900da1a54135800b08b2116c0a383fd012600f40c581e308c21e5c0208962807b00140058147001201b434a826b134e26644c68961018200f44b5411986a22db410681e9004e1a5c3d8880901ee104c20a87a10cba1d1a026c20d0c7e009c22c876f00e2116c26d81e908ba047400286950ee2079c13580090d2e1eec40187c90fce342c89a86ef1a1e0a2459c832b06a21c7c32e806d0476013409889b8809b0024002806d0d2e0a2434a823f023226642fe898d134a25844e089bb07be0e6c120857b0b92013208cc5d1023208f42bb857f12c508fe30f86171389046622c845b132e04644d1423d90261fdc14a895712ba0904481423b934e26ac4d489af130217442bb861f052908360d781e70fda342c16641e983ce0b3a0aac6050fa9047631c811c80e3079c3b8802700121a5434b83b7069e01c407b872b0646055414641e786961c2489a41e38316078c12689ab08c226a20f1c99d08c2266a0c5c99108c2263a08bc1170caa1e820aac3ad0ee2009c34a834f226a03dc384838b00e104c622c845b133a04644c8409380120014037897b137225b44e189ab132225940218092824f156c687411d8e0e14aa08cc24d01e903ee3d781ae81f30d3c15f40f7a26a1fbc0b74027804e1db207ac0f50f2e12d4255901c81eb3b9480a82971ffd03061268edd01822c4408d8a58818304741394095812a187c2bb894f024e29fc41b88130c96209205ecb9714f62ec42198a0880e708fc53b8a7914ea29ec23084851ce901c61db82c5128a0afa026c813081e192c2fa40278d261e8c3a487850f161adc35f86bd0f1a1cac377832b06960d141a8834f0de21c1c538877104ca1ebc3b787ed026212540d7863f00e2009c02680c100e62e445d58bc7179e2ed45e48a0107260f7c30f88130b92090439240738182013431f857700e62e545f28bb917d2)) (q (ReplayFast.packedGroup 6 0xb3417f86cb099a420c13a8279051e0dd410486eb0f36164440086f8899b231448a823e867713e42848597099a45ec3eb835913d106b63d680410fce0e2c2cb89e9094a0d6423a833b0a760a3c0d68ff88c171a7461e45fd842a271a185c5af061517e625a839b05320d645c343399ff61dac7f1425f8672097a0bec1771a0605f22fac4591a41019e1b8813b0586019c09b44a18d5a0dc42d7832b16890e8622c83da82cf005435e84c300560e842504137804216bc09b888c806b1af42e280351716059c69d45ef8956119a2f4c4d70eb61bb22f1c6ab088d174e1b38cec8ba312d41a745cb8512293c104438b8d621a6c56b87e70f5a082c1c589e90dd61d8425c83eb075e1e6c402816e8b870c1434044cf89a6133a2e0c5b30f4631b4309450389e6359428145bf8bd2179403545bb8caa1ba22d0c22501b516762fc8fe28b3312c485c81b28b2714a47f7458f9ec201dc78a458d8d52168c44e45859de23c1c1498ee88af71c742bd871a8b071114194457f8036206a2bec5870eed15ee34d88de8aef006c05843358a9e0cd2208c4110f4915c6001808108f9150659985410ef1159e01685708ac300c424e434f8e960d3a2adc65b0ca5060616c865b03022d4a1fbc1e10ce20fdc44545579f121d2c7c3454187ee19c2290c5ed02850e5668a83948a3f005466345198b16136a202c4050863006c5a8434f836602865f8853e809b02dc01882d90ab22aec4858431014219543038cab0d260d3c471804c899f133c0d7450f80060204895450b8d52042e00d8a5e809b01340858947087a24d2272c51316ad1306278824109e503a607484788267147c26780150265126e485862d05b10d3e01a8559069e143424e85bb035d11060f982a487af1acc6c2852109410efe28283bb90321192045c4bb07ae296c1dd802b07ae022c072cf0d0ed63bea045c08b0d72155c27884f7096a33ac4629083106203942ab844107ae069e81b876b205103960d988a30a7d022e2ab86b9034e022c56c84c10a8214542878f7d1e82415c1df80b3160a126c815802b094a3bfc27280e5052e17ac2858a20877f022c2a085b90b7e049e28c850f035d022e2ab90d90a82155c35c862d0116180c09380b704b20efc0d7412787ae2a42045c5410c5a0f5c35c81a70c1a1964093808b1fd601ec7be45418aae13c21ebc55707ad14fe14b86d08a5b0a4412943d788ba13c440883d70701148626381ae89831a6c22e90dc8117155c260869f011623bc46c408b8aae022a1c9c3930bba1ecc15d81ac872717dc404880b1af60e4c0b783b71029123614f82a10d5612341b7816e890314545a484808a130cac3ed8ac08a031fac3bd449f87f2029c51b866a842f35542f9855f0c5a085c24f822b0c19017602e85ed09c900e6187831b0072247416744f580fe01f478740ff82de0f0c01280ff14d113be040875289c3020434a8013198d056e102815a899b421c27c88988993181c0ec44bf90fa221c2d044ad801e2d421ccc4150731127e01680e0890b116c2e3447785de0b3a235c3fb0e26376a05fcb77017d1186655854f082110de2ef85c688671a8c3c0871d0b2e293206fc5f31aaa157c6d2831f103e0b3402d80de885b317489a442b8cde3f32202c08108091046040889d066632ac207c61d0bca0cd62ae81ae81031aa40404087810e0cd45de43f3897e2c020a3c5e302c104fe1da8db2810310440a38081085a04fc207807b0865051e3b58115010210b409f807b00fa1f740a6905d0226051c82a4081810204fc49d4081810204fc1f9842b082201fc3ee84331296103a040c081164604fc82a4081827e02048294433821e3faa216c13f1ef910ae09f8ad4884b2bb44f54411827e40ea207c13f1f41102e001859887e71a741f943fd882e03621f9c13f20ad0fc60f481b8875b345436b4147821e2d2c30383d3026a1f5411c83ac826f051c09b810f0cd50f9e225844305fa0f9651d82ce847f13e484384650b2e129411f43d98b2e01021ebc6b90797116c59543bf8b72126a1d9c5e50a410eb60888b1282bf0b4422483c282a3054423587650062057a1d2c7ad0d3a1ac410486eb0b2213721d0c3a115a6127a1d0c18d11c10e6e14c825282bf19e40af439588ba1bd21c9c6970c810e2e3158040870b1a7431a43818d6e1d7a0f6c5eb03d90df61748ae286e70edc49543618ec6203a050c559014105c6018817086b710bc2084231821a08c2191c17f0d09066e1b3819a853b043c14e403f807e0c8a1a8c695161902f600b80bc869f00d42e040898d4e02221a6c69f11a50d2e088868e8693002c34542ab874a0aaa1a1c371077d02be35280ae867b117486d4339861a2df2199c01b16c50ac600982b0849f004c127432b8d3a22f2192c3a9067904c62b18130864718b42c141518bca0542184c6bd0fb10c0e01584c885f70c9419c42e18f3e197c3cd42db861a114a032c59300ca0d3216ac45909590a56003800300e71acc0394181800e000c07080db052a06044a342bd96b213ba118c10f0006436432d8231103e10b418d82d0854b1e843cd879116b219842f081ae852b001c597895284e71aec00387bf063214c414489b1067a0b42137c3430d120ca212fc2c705820ea452542438cba197c3a342358b0e1d1a109c38d16b1073e32e81af0b72159a0e6c41b0de5) (q (ReplayFast.packedGroup 6 0xca2239c11106672d2c53280a70269087e00d821f066505267f0808b1fd1037e06f802d029111ae5768a5288a701d47ae442996962c6409a846b11b50e06258853e8293157c0a48d54843314546dd87771aaa2ca429b846d0b3202bc17f87c905a1080e61f816f0786114a067c51b019d07be255844e831307bc44940cf89ca1302065c0cb0702080c1f48687019e09b40d485710432005c23984bb017e11b421482c109660a440c485171956169429b847b094a19820c4c48320b2415c82d81c309620622259c58d1dfd10a622e8017154e112421483e888e7117400b8aa708920fa40ae85fb09763c1c214c4ef0f7203fa10cc57107d215fc214860120b212cc05f905720b60a4c4a587951f7621e410c84a5096211cc77f442988920fa433f826d02ba17ec25d8f071f4e003c01280fd103a0d7c036878309ee12941698ba481970e0410180cf07d219dc343867f085219ac00b903b0a2e32ac2688411099e14dc065904b1df6193c37e466b885206a42bf903a88530fa40ae85fb0cd63bec214904a8cd7412c0d48efb07d211746998af7022518062bf8fa0885313640cc816087d30fa427890d90c0210a21f4c55d066a10a438242038702033c1f4820289671174361866a87d3005c25d807b1f0e05742598f7c84070fa41c080cf090612ec03d8f531f0e0d7c149815d04a63df443c801b0a2e32ac0d9818d0406279c279466b91ea03b2333c16b20951986243864ba16e12fa2c0c5810da515fe00d8517195606342798411019615fa320c01b096706cc44943a388ba0e8c6994381819e117432080770cbe199c325801f03162a9c7a58f1f0c3a3d244e68881105a244c35485af0586129c25284f709660e047a6464b88ba3d0433085fb0c963b52333c6670cd63c6c1af8f490526252c3ca8f1f10f2420c13a82ff18be0b3444986a90c263d343378003090203bc7a582fd08da1d2c22589291ae62eca337c02d02ea2d4476a84b1104119ae30e8667897619867a0815d1e91197e03b8f388cb31a6c076464b89de03b2320c07700f63c5230ec45d0d3e03b22fdc4ab089e12fa24ec8b5232e17ba24dc6b70405096613782cc80db01ac036819d12520afa026c2d90c02126c2ac890b0062013412c849c88671f9c21945718806147456c8493165a0bcc3e4857a8aab005c5a843819aaa157c1c0452988ba2caa268c01b0a2e1a7c26844cf82ea133c2b844d1965213cc382847d0c0213440d7440f802a061a0d9c1b303df1a4c0f7801b0a2e223c65541b38d2607bc44e8cab01de103a05fc54d085e157c2f98da5063e44d405f8744819f06cc35e80ce81ff03fc1e185388a371554205c60121b10bde16b890c821700945ae40cfa07e22540d9851b081617ec349826d021613c482986b120c20a4c17b9063019e14a416081c314c601ec7c08d5520ca34fc0c4452988ba34cc29440cf8526042c82984f10352033c1288879210620c44e68fbd021a01ec7c08d55103a419453181ca85ef1f9c3d386f705ee1cca28dc89508161ac435b906105261a4c085851d20c6180421484f70bf641943d7874b0df60b4c224807b059e0b347c087cb0f920f0c3bc816d0f721e4c3ce440b89e6225427b869308ba100c085851b21b2418c82986b120c2102c16980cf00f60b347c082ff0e7634cc83285d11e05102e149825110f620cc682906500f617cc7c040cf83520b4c224807b059e0b347c083c3019e0cd43dc840a8bf300ac25641b388ba115422e86990c8206cc830845d010201ec7c080771e8634cc7818425122217e417f8b2d20c6072c53186a920a517e63548b2b20a6174483141b388ba1a6455d807b1f0e3dd403b8f150c3a3b644f681b305fe2cb4166855705a6351c4498f7c836702040d98b7f11020d7c84b8f530d52005c2fc8f7c8c8319040458abb0fc91906832845d00f63e044fb86988c7f0c7c1664625867217de0d685f70d6e3fe22fbc625035a3fc42fb863e8c3342dc48b45f79f9a17dc35f8fda8bef3fd429d808f05263fac30c8fe30bee3e543ca89ed084a21e403c90b71236420c79284871876129417f857103ca0b3427b88bb1fed18667fa808f1fd60a4c7f185f71f2a252c7d6807d00f218647b045f78b5e0b0c02084a50bee3fda31fc1ad0d7a3fba038c52700e118d627b84a50ae118ae25a8b31121111fe020859708fd189635881ac858f12ac42e8b69119904fe09f82c6885b200418c827f11d6161c21642a7862a0a9a30ec0810e9d18665858f24835b06b47f8807d06423d8230bc4d70b95132e15784ca8c2b00dc22d83190c4a1b643a041ad835a3f6a309c4590d52436a101d083119e200413b827506ea0bfc86b82030e8d06b644981ac8c1f3f9c3a58fe88c1b10343bc41b58a1e168c0da460b896217de29d88f889fb00943d24393821a0b520d6c1ad0671023e149808e8357116c0d5408f895214ec243808f1046233218ec01716490c4661f80090d3619b440087570e7e17dc18f831d06221f84372839322890f2e15d8068835b3fc40d68feb1f9a3fd41e58fef0952109446a88cb090e13ac0f543cb9fea3fc41e58ff709f213f47fc807d084a3d8446588ab026113f60e284f905261d2c27e807d0df63c947b082d303ce0b3477082ff0ba1142629d8ace835b3fc43d6869d1fd63f343058fef035a3fdc34c833b05a6) (ReplayFast.packedGroup 6 0x2b2c0b08611051e129428c8597013106fe15f867d07522c3a0b6c87f097d03ee05e819e8183013406040d7809a2b7403b85f681832b742b8405d80ba0d2a043c85f04ba021c06080d7026a0b4c58c82ff07a605b40df820704ba021c0608b19026a035c16982ff009a23cc78240d796320c6c1e98da5026a03ec10180d681f7004401282bb032e08fc03484d909ae03340e881d903ee03ea11fc0110576186a0dfcb1906361f9c101836b13d105b616a85af06160344020849f03a1035e34e831b0f5a089415d81bf0a020f0a060c8c301ae0304043825d009a04d41698b1905fe0f4c6d2816d06ee081e10388f31dfd081e479833b1e1105b602b869d16320c6c1e98bed05e21f9c0208d530406086c0b682bd0f6e2bfa06bc0c1010e097402683d31632081c0f8813505a60bfc6d2869d01ae0ddc1d983cb06be08fc82d853b04aa0f5c43c423f86be1a7417f825510f221f443d887f106608fc29d83d78bfa1a5c0b543cb89a23e821d9c3cb20a50dde09a82d316320bfc7d2835f04aa21e48418275051e089644f891f0411035e1e987e70082354c11287cf09ae0eca060c8c3010e013406080d7026a0b4c58c82ff11e63bd206bc13505a62c6417f88f31df201e4769833b17da3bf2060d03b009a097404380c1208a0f4c6d280d7209e04d4169853b08ea12941bb822596320c6c10182bb113d035e043813505a6165c02083768183021c09a82d316320bfc12e83d3018215d422d8031001a008c051822503ae07442ff80d707ae23f426285ba8aeb23cc77b40c1810e04d4169825d07a62c640268207207a40e42ba80c10f2617fc45240c182d61a5c34e813505a62c6413685fb01820cec3d690410f3e1f9c0b645fb84420d2c2288193078515d6020833b2081081e10381e701ae1144267453f86f2239a257c5c5045d0f2e19d906286ef0cec82642258c0a08940e9432f8c6616c2043c8c3009a17dc2fd825d0a7e01342fb807f016a3a9475083771e0a0a4425584bf095e42dc41e887f00ee217402480470bde11942ba86490baa187c0438bbd065e23ca1bbc0250c3a01dc7a28d3301fa112400783cb06ee1a5457780ff057601a43d983b10e51187661f80771e8a03f400782f30c030f2c3c145fb80fe41522f6c4ab05222dfc13a8359170e221a2f4c02501fa225c0b045a5809a15c603f85f68a7f01342fb807f009a015c82f43cb804a0ddc1e541f188b207c21bbc53f06ed0f2e224801701fa03fc0cb83ca869b00c41a6453f805a063c07e806912520aec14d44af8c9622d21bbc449005a03f43c182e50536064c1e5429b889227d40af425d809a0a6c2fb825d0222043c29f8377095e3e1c7a9894b1ead14fe1bb804d053614fc2fb437790be0976026829b0bee0ddc2b8825c8b1b2fb47c44571918615c22c2c7e713d115c61bb8571009a0a6c2fb825d963204d417f82d304ba3e1a2b8c57106ee3df4026829b0bee15fc09a8bed05a60cec7c4457f80f23c52260c3d309822c622b8c377009a3e0a1bbc04d053617dc1bb853f80fa14e656e906886ef01f41bb44d186763ea21bbc04d053617dc26883770a720d7c58c813517da0bfc169825510f2420c358827904ea0dd4147889f04121eb4313891e8a731344026829b0bee0f4c58c84490eea3e9443987510c0a1084329816f03220dac14e44d1809a01d403e8f44899f369c0ec44c190e61d44302865286ef013414d85f706ee12bc026829b0bee2b741bb804d00fa411a25dc36b066112be56e8f7686ef013414d85f706ee12ec2578b19026a0bfc16984cf09823de4461833b1edd130629e84c0899f04d426782d31186015c19d9038899f015c82044c190020f8a257c04d053617dc13684c1090634b458c813505fe0cfc257832889830ddc02b807d1ee112ee026829b0bee0ddc03e8bed08f701e478843fb87a62c64387813484fb116413e437788f6013414d85f707a62c6409a82ff05a612ec4798ef910020ddc3e785ff07f62ba43d68663057617a42dd889e89772c6409a833f05fe120c13683291a5a12be21183e38d620f8a23dc69d009a19b481e40978102025a215d0db20d908d640086b7046a23aa1f1c7ad0cc60f8c3cd44118bba14e40b743118d621a6c6cd856b062108fe11f907686a30b940b7429b809a24c210cc6a902cd062622d8be2817f09b4148858480db01fc03d8b36809b013413681890ae2408c10c83e90d0e10ac80d84bb204202fc812846d0e9601b477482c109620a5c5e6858d038501b680d83e90d0e009407e800f06a2104403685bf053617b403489290dbd10ae5a68219809a09b40c4847b085506260268f2d085201dc7e640cb921e14fa026c04d09820622026c0cb099e3fac0c4804d0b1a0fa2026c0cb0312133c7f58f250c3a3fd41498425122201340128175002a02042408ff7095e3fe4189887505ed01367fa804d1fde3b8406f84b104323fe40e58ff6899f062406585a5169a3fba260c6071696048c260842883131344065826d031211ec7b0418981961344136847b099e06247f544cf8ae23fdc22e84cf0afe3fba267c45d011607142fc8ff91dc20c142e884ce89a310a426845a588ba15fe0ae8ff5118e03b2268c0cb1e4a01d47b044cf91ae3fd2260c3d3163204d406b80a703a912ce0b58f7688f7181c09183d3163222c43ba87d50e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5a093c335024e13c21e5c545060a1662191c2e5059905fe35e817f15e217141c78ad083cf02d422d81e706461b0c3598acd0d310c8e1ec88e88577408c5968f2c83cf02d4801807d03be3da205ac057064602d402c80110ed6030603e8f8c816b0c8c00881e700fa01e435e876b1f1a3d3c35483090182273c05a41e78646004452d832303ce0044136876b14fa41ec0d5862b0795079e0f3826d05750c8e191843300b211a603e8f6c88670c8c81884e703ce3bc435e90350ed640dc0d59033112605943a5902b104e04d2191c457009e1dac273807d00fe0c8c31281df09ce079c2198f7d01663e340e280f7026a2c641e984358146010c0e842d5821e0b521f9c29908d10aee3b58ef100223c320b2c07f0c49026615d904507e6026415d802b08b605941fcc0791e710fde03e847a87e70aec81d82bb0056116c03c8f39038a059215dc21907e6079c1fb845b057608621fbc1c520a9086610c81e707ee0fe480f43f787ee079c7f8902f20aa071421a41b78b7e06da0f3c21903cd127e3b58f4e83cf00ac22d849f038a05940f382118ed601e47a741e783ce127c0e2802b08b6084402b83d8893f29f407581e700220204015845b0422404a24dc3c305a1079e0f380ea89031dac81b443583be10d2066c5470d1a1e3c06644358056091c191843483cf020424081e712b2124603c8f3089030204015845b02ca10ca21ac40908a2194c58d84a2886701f42bf43f9802224f21fbc3f701d50e260b7831507110fde03f904507ee40bc3b5906f002223ea1fbc9590ff10fce356816687b30174008902087af18b43188b1e879740cc838805d20f10ece03b8ff08727006442c40cd8d3a0332060c03101810dde16682cf082a160c51d42bd88b62d7a059c0370d820af4059435d80ea3d1a042c299096a0212185cfaf00223eca15ecd85057a34ea180c269127209aa06ac36701a90af633b856c857700ac1084071803601c213ac10f0981097635a8614847f22fc23e423b8d2615020f1c08103c508be1da867c843b1a942404137826e04ea103c0670941080e087875481d3143407441f78c720fda0a8c5e502a107b633b81ec837f195436e41b3800219ea0c2c6a315cd05c62708ac682bf006c0d9406780ce2aa20acc5150869055e03c84f482631af41f9412b821a210a08fc005124d02761fc809c81eb1afc5c1401184960042071c6a10f7903463558b44819b1acc265405d80220334008805d013701e4796405d81a201140088b2500621af422d900d0d8601340b280630f4a3ba47cc901301ea3ec403f85c515e217dc11d805c80b31ae422d81710ac604c418f80310e860374166859100b2026c6df40d18022406c06890130952038c008804d023e3694066411f87a615c2071d0250a762b3c23a84f907b2408a068c01120360344812801108b201140718ee9002a422406640e38a7601342cc80d785fe2c642b840d188be11640088ad521b503062a888e0816b103429240458022013480f804d008a043c2b84045816a004406680c1029a044c0228081002203440e28167202503461bc80112036004403c8f2d07a62c645f68da505fe408c8128ac904f101160228011019b01f47b4404580223e640088ee90182011405a801101ea404a022c0c10d8609b41608045016b004403f8a50808b0a5c05a87bb029a0de40c28113073e01fc443883d10962134646804502b2055c25280e30c9a143c2cb86c7023e0d7410e83d313fd0306008900c817f0dac4db40958f621dfa043d0db1e990046043804d002241a404a85a5021e09740088087009a04d41e98b1905a60bfc03c8f49002e07d44398bed0ea2057c2ff80d1019a23cc16a80ab1e0e14ac2c5819700d5025604a8011037e021c12e804d1f4e0d7c03f85f7026a0f4c58c82d31b4a0bfc8398b430a760dd41bc8fc310ce00b4110822f08a205dc2d983c30cd2064c05f4095812a0044043825d009a418422d803100fe17dc18080791e91025600881bf010e097402690611f4e0d7c03f85f7026a2c6416982ff16860dd41bc84af1f850046060809503ee04ac149808704ba01341368fbf1f4a00b406b905f0a7217dc1c9905500ee00442548f450582070c4c689f081af097402680c1012a3e940fb831d01ae3d1204ac04d04ba0a4c0df879510f203040958fbf040620c484181f711ce30ec56e837505fe17dc16680771e8a2c2c59682e520aa41ac14d87b10232025482f42039f7e41b424d849120bd07de095804d03ee030433941f7825606fc02680c103ee1eac2fb41f785261e5443d883310f220c484182930406025c82f827500ee0bfc7a282cd165a0b4c83581190396341431a90548257030409581bf139a221c43f8379156e0d6458482d311020a4c4a5808704ba01347d28539059a17dc17f831f00ee3d1418e905f040e07dc3e1843320d5081e00b906d0bda12c482a834f00e241aa095c1bf06f2252c12e804d0182166c03b8081156e0d6458482d31f4a2fdc16683c31e8a1ec43bd877f0fd21f9c09585af0e1901160c2804484070204005842a83ef41547a284fd1e0906fe0269045010e0304825414380fe234204cc08102cd00460088017005a03f40c7806b00d224a414d83a9075e1c8404c40118022063c0a18929037d050e0c780111596230433f85df0bca0d2c0a14099831e) (ReplayFast.packedGroup 6 0xdc01180331ea62c0c0a440f381ea008c01b807b00663e5458180f282cb3b842558fea81eb01ec21e4037806e008c0b2843d1ec203d402141659262008c03b807b006e3c5407ac6bf0692155201bc76b006e03d47aa807b1f2d03d6066835f006e008c24182191db63d8c03f80771f0a3c6432180a71efe07bc43e839b04a63e3c14783a4806f00dc7a9803700461afc07a89310bed03d62c7844906922b5c34e80f502933b647ab84ff1f0d00de0668023029201ec2fb8f951dc2010c35f803710fa07bc1a484311fd5052603d80231dc23fe47ca85451f5a17dc42a8b031fe903ce7708ff509fe3eb201bc35f0f2a095414782d307821d9c1458bf71515008e01b900d006e008c47440bf963a3f8201bc03701e640fa00bc0170b5e0b0c19880bf040504f61cd86910f8103ce01180370501018e03184f2819b0c6429887bf16420c9416840a788ba145c65580cf0a3e10c405384f30366195c0e388530319029e22e85171956033c28f843109e606cc32b82f880c7029c0e94037819a3dd401b80cd016500de24c80cd016600dc360845b0116412c827824704920bfc29b80f3080a05cc81d904d038a018c5ba8efa81e701d479c40cd804621a40b28023027a1dac01b86c104920334123828500ea3d3c10c8247061a0c5436080370492022c079848f02de19fc26381ed055a2d5439c413d8292008c0bf8a7d038a062409e421980f63fea0bfc92302fe01d424f8173124905fe0458abd0d8200dc1248537048e0bfc53e8a5b00c712d414c806282e71a8c55741498292059601184388293008c01b8405027b01d424f40ed80361a9438840a38d7e2caa02fc607169618ec0eb40238186008c02f8f71164e3dc4199807b1fc1017e011826f00be028c7b780ed00ae3dda076c0991dae3dcc7b286c108b61a645a384f911e20b4c09a81648147015c05140b380fa4112051c05f013200dc22d825d02fe02cc03d8625163204d41e98451086a003202fc05f16060ccc7ae80a31dae17e403b8f1081473ddc0458f7b1ede3d943608037049214dc12382ff053212d409e8b4700c744b412d831280bf2c0c02f80a300c5017e02f8ab30666260c3608037049214dc12382ff011601ec0a48fdf1dbe3f9c30784b5053244b412d86d0819f02046558517043e13ca011c0230187020400590fa814700dc5a88017066601d403d8f2080c706fc199808b018500d60df8f9a804708fc01b8035004604c40674023847e00dc01a86c100c6092412380230606102412083c90fd61f4a02fc6c1006e09242a582470a360c0c2048241167e06ba021c0750fa1008e123830d006e2d4402f8022806b08fc3608893047e00d40f38f82806b08fc0318219006a00dc22d807b048e00342fb830d004604d41e98449014603b40e8855b03ad00d610c803708b601ec22b8247001a17dc0598023026a0f4c05181d102e600d4021423f847e0ccc2c9423fa0be01f47c040ef803e224c35485af05862c0c077823f09c6144c290406384be018c235445188ae04d458c8ab300ae28dc059804308a1018e22d803700c6079c7a28f1506661f42235cf811e8611ac13a87f088d7005c0198b5100fa417a12fc079041a0ccc03a80771ec1083603a8f8282ff08340bf425d806e200418c8b2104ba097a1d2c6bf0b961a1c1d2440b8d7e020456b41278082169c2d6840b024d056635f8528813f056404f80ae888b11ac457443f8e9612a41df44398ed610e221ec6bf035910e683781e720a10f8e794807920150ed631680aa846708cc24b43898ed601fc837419f81fa003c0cf437781fa003c03442d9957a413a157d03f05031dac8334279a09640ec82685b51e71086e1578617113d077e5618fb8837f1c7c05b412f805212b207bc08121f502de52b80f703c602dc04c8b4d20263da40e2812e816f295c07b81e30132013405b821b1ff902de05b84c3037e218a07bd00d03be078c52b827904360604123830d01ee017e21f84490b72025c0f4805e84f3078c52b821b04df1b0444941dfa01a078c52b81df04370604026900283c700b480d41bf8d82116c26181e30a3d06060f3901e82a300c42ac8abb05b2242c398869316e215840a881bf113a11bc0c040f7804603dc7b380751e55063600d8cab031a15ba0f2c6310c11064614b860a827f10e409f405d8a222ca2016d025005a064480f805d14ad0646016900d0102002c25088e8805b00b40c88f69037701f480f41919ed2295c097c333153903d609780f5061a03b206bc40305e61474596826f17e500b68068a570376407c29d802d0642400c1bc83d901ae05de13c83e305022212016ca570376407c7d8802d1292400c1ec816504422c6409a845107860e1c0c88177076a08920ddc04d0642400a0c8cc3f005a0f4c58c822117da0f0c0bb8191043505f603c901e81db06ec35a838880bb020400590fb01da017209fc3771bb60bf4168843d07a9028625880a080bb408402e9002815b006c29381e505e62cb44e880ac81eb1afc1c7812f01ea00cc441813f02f90d2e0ca85bd069510e621c84450652317a257c6a90f5e1832199c3330851128e27890d90c061392250c04d21f6400a23dc4dd158910362d185a9081a102e19a840a85031fcc1404187800608740c3439f95b22cb428e82f30af50286050839e886712a42e1415f82be)) (q (ReplayFast.packedGroup 6 0x4ec00e82ab00aa03442d385ad00a20cd4003823109e2016c06d4017802e010a059c447027e02cc075814980f23d0a022cb070cda011209fc0b301d6417a059c447027e00345838aa9051e05240a5814f00f23d240598f4c829f41a4059906c82972aa4147813b05a6052c03c8f491e9612a427c86fe829741ac8348f450a0a12a437f41499e8201e482a413f801a120c1b88585008904e617a826680a32d44028820100bf0f4c02f412d93fa126a095c10d08ba0cf413883db002e08bc162405588ba0984277805481ff0db415885d302dd031e0958d94816712a435b880101660dd486b85c10f3502ce13b80c7110216cc4168580814723ac11a85cc80cf0664077404595520acc15c837101661a84358832b0f5a01142d388570a0220040b7879b071a0d0c6e883fe808b1ac419587ad0b4e14040b788050cc61e6c109847a803f043c2644017821e181c5a581231aca15bc332867503a607d429a400d802e0044033804d0146406c0c0804f00620d3400f8459001a011480740e98a6e226a051c0170022011c033c26d040d0156087836d0ba603fa029c5dd0e8d005e1368017160e019a01cc4e50a92066a00bc26d0146005c0c586a90b5e0b0c4368ad7113a03a409685131a22230c35e823b0d6e1e3407984e509c60e8401c813f05aa128c02a80530cca296c0ef8293029d010e021858e807316bc161886d0d5222740c58d110a2605d401284d3021e0cd41f3823101c200e43c041338cee15742514017802e04be49e9044825738ec5c640178586129430980a31186296c16c812b02720e840ef80170ed6273471d8132802f21b427b82c3094a414481f812f00f2167400b8f388273028c4618a5b05260b0c436858b0b5e1aa427185eb01e61dfc0f0835906d6094c43c9083171a21bc09bc039059904ae00f8115016a01f40958f7482672924833412f8a76121c84784ec82572c9405a835681ef0bfc57540cd845204aa051c0cd2046028c22c8a6703c5028e066804f058621b481180a30b1616bc354801f1a860c240d740cd84da1bc452b806780ce03dc0664017802e0b52066c13b155203341a38ae482130b8c1e6816e81ef16bc1618aa910da0dc437181f70ef9009e09c802681eb00940cf40f38cee12ba067c461019d03be0128376816b092c05a40d5801e0f5a066c371026d00060a58000817702bc80140b3856e0352057c321000102ae16181b4814f003c2f4404f809e3da2051c6a50a4616ac253409f8a6e0922027c0012006013c52b408580f606b2031c3c708ed013e02681ba808f184c01640238fce008a014c65b046d008e057857d013d0006000900d004600047b440238052008c000802d008e2c0c80f88010a7a1eb4027866320fe10f42d98375071e056c7d8404f900220443d6803d0012063483f4047804600040dd802d0d7614a42164029800223a2013c133004d00060428f750052021443480a3009e0214000802300c63e0c055804680c7120c22e81231696181c6b2856f0cca03dc031812f0ca1028e0518029800200a406640a381460522023cf8b00523e2427c8509008e3e1a051c45d0146013c042800100463e2c7c486bf16060d247c38557025e12a478a82d7077d013e042804f1ef902160538085000202ae17880aa814f029c07a40ab85b61afc0f4802905160a9c146406388ba018a053c159010b02140118001016601d479c80f3025d02163b580010046021403d807d00ea10f48378f45148e2c62042c76b0d7e01d41a48ad7025e010c3d48f4e80c7043c29940478d6a086a013c52705e611b438c400180023dd403e802700021afc2949044804f01f400090450002013c013903b1df6008c29882d3088a11740008666806f12ec0b74027809e00040118efb207641140138545209d009e827845d209a05ac042904a8003011c00080370046013c43484e709063b647be8135004e0b4c7c5853b10ba01e437e88cf1e2a3e1c266858c808f011c0008868808f000401b802302e63e0a01fc16b20e9000603e80bb127a00dc0118483008e1aec29882d300ea248c077847106320b4406680010a620bec1398f49085e190c2a680630b9a04240e3848b007e02aa023c45d124605ac22e8047121e1dac52d907b21f60a6425883131555011e03a8483216e20f40f780471e92029c82b40bb804600dc0bf8188808f0a6425880470176121a0c6c2a903d1062609a8b19062a0c3403a81890d6a11540048f4506ca11240b7418985a63c14077906882ff008c01b8173866603ce35f834881df1bf44578299096202ec5704037806e3f8c01b807b01de01fc7b940ef804600dc22e8ed70906013c7b780771e22190c7bc80ef1ef614c41698445096503be22e81ef121e05ac7bb82990231009e18c86bb100223ac13f85870ad2195c12186c50cc6009c3cc40858532250a01bc0851ec2021401b800901de3e2c35d876b16563e340b5842c81df24c40118085006e00240778f7d1db21afc0b584ab03de2cac7c3855707e50216011807b087a03cc04280371ff21aec29882d300121a647708feb088a231a079c037010a002407786a900fa10aa077c0f3006e001c01184830b5e1aa444e80ee810b03cc01b802302e601ec21e85451dc23fac581885d1fea0214466417380f610f42d786a9113a010a079c0f3029324c421e40f381e6) (q (ReplayFast.packedGroup 6 0x10a479880771fb5016e2409033205640c425480671f3a0d7c54b8f310892016c8159031095240cc54b8f310e9611741258fdb00f63db402e83e90dde032c7da80a703860b044038bcc814f19fc40e80fd001e065427b878305a6029a065cf9d029a04f40898d331de1019e125811500ce3f6c530833280cf12a403d8f6d00ee113c798890f07d204641478067100d01c681a8481019640b407188c300e21242071c53b01c640ac23f903081c714ec81580410b2e01e423a8f31094a2fb41c540d783ba0d7c09040cba05a139c125853b01961164461903320621aa403c8f31003601fc312813516320b4c17f807d0dfa0c1c7b68ef1094a03f401281b72255032e29d9033205613e403e850912aa3db48188ef10d621a7419d856b05a60b5c5fb81351e6203f430040c79e6202fe03a8f6c81732cb41cf851d08062b643178bf301ae03f414240b389aa227a050c0111521021e1f789b4808b0c9c20b80e6804342dc00bc37501ed00162f18087002e0014010826d012a01140a4849e810f005c0028021010e0256176827b059e0b340c2882b068a0da448e4087804209b40028017008a3ce403a8f74808b17c435582ed025609ec166814f061e23fc178844d06d21ec43bf82650b621e4c1d48677072a1e72010c00500421aac05c4021810e00840228005021a3d0c03b8fee810f02540438045000a008408680771fed02560438095008a001422e8d210d560cf4010810d014204dc02140a180ee3fe47fa81651dc203ac3a580ca810f3d2c0228095000a117469086ab010e3d24254874b089e170c4878f15070204dc76a409580423d040228005004204345564045808a00140108149016604fa022c49f01410086022826d000a008400b824504f608e428686ab067a05240968042808b02fc050402184f60ba417182450a2614344618021012a01140fb814101e605bc06384e4817f001413d82d3048a13dc46186ab067a1dac7a48f431e9a3d2c7a78d05012a245478a82150a8a2482050c6ab000a02e4002845d02d600140718157021a056c05f815b000a038c0ab80a1021a056432286ab02e60424095415b800a038c0ab810d02fe056c79a417f82ae04dc00280e30142043479c864502e700141b087c7089e243c03b860f07023b7a09bc6ab026d055e07181571e6a05cc03a8f7082e73cd400280b302b701dc7f0415781c602840ab8159029301d4437410985a6191408484a90291056679d8f3d1e7e3ccc2198f1082af038c0028f390166034603b8fe2816702cc16682cf06360c3c1e3816f06d21ec42318d390a0502ce35582e901a202ca0a7c2cd07ca0c3c0ab414980ee3f7c7f3860f077d038e81f800504f60b4c00b82450472143427b80a101c6025409681491e763cf479f8f110a8a0c140de414980ee114a096c3d30246181c5b081d4812b091428680210d56103409683690129038e002827b05d20b8c00b824504721434010826d03ee03cc2728045028205bc0718f39027f01dc19c40e38c06089c1e681d4818f009419a822d07860382022c2450a1a07dc079827b05d20b8c11e80210d560114271836922560df40b78773162e1e72050c0c7000902363b58faa800b0af400240558bb60e02022c6ab04d6015418040058bc6001201ec0fd004a15942d04005800a417c0a48005811a005c01e80e3008a04fc7a2800500ee01d47f881351f06089415b814e800b1aac49f8005120a02843d68d81082104fe01e808d002e038c022813f02b2056c26f8ff082b704d47a2906920d641b4169843e82b30564036863f063e028a0accb191e8a0c7c106415788860b140d2413f811a00f482a4137802604da071c12f007b023400b803d07f20844022c2ed008a0102068c36900ab1ec439a403d827e01e41fc808d0a5e055c27c803d1e9a14ec4aa8acf1daa01547a4403d89f2038c355876b1e9e436c40083d3000a26cc01e80d106aa10441b489a882af3d04046c0210112055c046906a82af02340108089027f01e47a5408d811a417c0468148825b04b4050c2e31252099a046c139027e3d1404685f520d10236046906d0e9601d47c1812f01420eca09bc2b1028204b2050c02108b222240a78fbf02820de40508f04825b04dc174812c827f01e409f4137826e09aa09fc1390bea04fc010814100fa3c54071876b1e9e053e09a814b85d202ca0a0c2b5120104fe0468f4d1e92064476a41399e7201e4822412b8562004c16682cf19de2474135410d87a6181c28187d2821301d47b740ff803204e2071c07901c503ae77081ef1fdd038e03f8f2481a72d6421b8572818f1aac19e405b969622dc0914055857208941074045808a1e9a028cfc91f1a22247fd404581a60cba00bc045002e0034548404591421aac583805101d6174c07f836d002e0074006837102762aa40718735051e296c02d87a305b20abc06384a910de1b4c02a890f1222077c43f90af04ee0de402240eb838a0ef2028c26d002e2c1c02840d185c6099c1a082ca80db01b40ab8ff0819b109c0ec81d1101a0792059c3c305a20424166405b8bba1adc4058053126e1d0202ac025021a063c0a082dd071a0332028c371155204ec355801d01c603441b981b0802f1aac00b404584f240fa00bc0b308ba04ec1718aa9003a0aac1b68447001a09b405c804521b604ac00b83711552) (ReplayFast.packedGroup 6 0x15da066c1510ab20e8a065c1e7205102f625c828281531aac1bd4095960e0252019c005009a0f6407a4025806600bc2678025046e19d40a2409d80f240ba043c14b04f5021681784fb001e060c798406b80ca01a6356844680cb01dc798406380e21882030c07f205d014e045805c808b436c02e4029801234ca012c1d700520742007c137205d002634a8447004a046422d806f004a04640048f6d00d203ea004c009089601a434a863f1b4a049c066813c8013009408c845b00de10bc22d8119004a018c037806908ba2dec0b18697035a003c041803b00120bbc62f8045059e0e6402783ef07d6272c054897d135a04fc314806500c226f44b785d9073a0432004c16f00121a5c2ee82d10282041420c898500a61d042c385070232002c22d845d1eda15a4102865d1aba3ed2031c06300d610bc2ee833702dd01ae0318025023201ac0b7810305ca02f4065406b823200941e682d1010e016c0274069804a046406d804f00d2016c224842f082101a603480db009e0094007805d0d2e0e1c08b862680d3036c0278449004a0464034805b085e10441dc83b101dd01a6012811901b6013c224806b00d2104402d40698012003c081892900d101ae012811901b63db422e8697010a036c21d80e7089600240058459001e2fb409a83d304ea074404e81fb00d201ac07583b70801039e87581f3046e0f4c0aa40db81ce036c07b40cb80b6032a077c4590d2a06740cb872881b7039c0c980da81cf021c191829a81b7009408c80090016116c077816112520a6c1c38721020e01be02d803d805a4002012c45b00de03e401280db002240240168da5085e00f40958193019a25c408340db81ce0c7c06d402581f201bc08e802501b703f434b800f01ce021c1c38193022e036c323879a81cf03f4849887101cd0116221808718bd009603780f901fa047400580250c7e36941778044804b0d2c012411d88ba0044051901e820f03bc0b0845908b61a5c400862315f21e6a06dc009045605e406d410598be0b4420b816e816302c443740f981f221bc07dc45d016301f4097406f801e02c408b844b0876002422d869700de1e7c1708791090a06742f380fa80df003c058811700121a541d383ab075201bc0838459001202c41d5800f075201bc034810508b6136c07b83a708ba1a5c08e829d02ad047622c8384822f002422c845b076e0ee43da87b3157d03ee20083c481ef116c34b80cd025a1e7c17085c7086e051a066c3b7077203ba058c1190012116c34b80f701f602c402780fd212603641118391054a2c6408c839101fa002c0078117019902c607d80f702320024005845b0d2e003c00880b101fa424c06c82230722045c15280cd8292332c217816e8163004407d81190016117434b800f016205a41c88afd083e104c20e81fb03ea076430486770caa068c3cc81c108b2002422d811c8163004407d80f708b61a5c0078441019a02c4191816e822f045c0fd83b4822f117434b81168163002c22e869703f207440e983ed016218b408bc1170c11033622d86970882004407d80f7001611741e680cc823b1eb455f40fb81ee0564004845b0d2e03f408e80d9024604a415240f782320024007808702b2018c2ee814f059e096407b80fa829f002c22d8697067e0b240b7841b0842108c0a74087801e0f0c1778087059d056622e869702af06b422e8930829f07343d081d90bc237420a4c1f90e0226d20a0c2d118be0b342098350827f26b44c9824d133d04f61798734826f13e4819412b825604b61d583a901dd04ae209800f096e05bc1f689b4824f03f400483eb024e24741fe816e824f0ec41d780ee8247002420d841d01b10486815902d095240c208cc6950d2e093c057410d87c2150a084c08b013103fe1508dab04c903e60028011009d03de20a8341065103d681780050022407a079c3170599011602283d481d717942d840e38d0e19e4272824481bf007c303897702220fea009c0190d5622e424680fe80030a8c2708171002609a400083a7062e0a1a06ec2a106d2099206bc01f08e610a206ac0050099032e0df9006802b005420740b987a200f61e489f4804b03f401282210ace00f407c855301aa175a051c0b901960044002802d0d6e013c6d283cf063e317c31f8483100223ac05187470eba159417e841106b61ecc3cd8387064a10dc44f40cb8022001401684e70d6e0d2418883d88173001400884e703020044002901a814f01f41ae403789ce004400286b7014e02343b580b9019601f403f807910d20c7c6d282df18be06b424f83cd0b2e10bc01b40cb9f56003482e40a78d6e029a05cc1e70501029e149879500fa21e484188cf1296139c008800500fe239c61d81ad06ea0bfc3b5886903ce077c5759066802b005410e4071863e369403880df0abe17cc10b8025108101c606f8d550abe17cc18f863f13e600943e5874501ba1c2c2ca401f9696181c09183d3163204d458d801f15f5019e15f80f480bb092c057805ba052010612580230082079c817404180461af455d824b0902025c1998f6d00f63f6a011d03500e240bc02d845d0cb2008c020902c8047120402d845d0cb2008a020c48100b602e41258429206240ac7988fdb008212a42cb807b08ce3db4465812710a2035c7ce405b80e240bc816845d02d61204125805b0a16)))) (q (q (ReplayFast.packedGroup 6 0x18f41fa813b0025007e0058003000e0c8403640018002000c00580070876110c67483d5018a01b2000c0030016001c056843b0542007c64a800100da00bc0798317050e0e0c5348dbf0cf21624119401f80160a84221800316d6001c4ac84e100da0bac00c863d04c60d9c009c1ff0f05000e355800b002602b40058135088610ec1e98c570e5e000c00f40138016009c0128013062a1b3a012c0330016009c0798007004a01e403e8f190ed60242019c00b004e00cc34980dd03f900ce005802700661aac07f4033801607f4013c00b004e00bc00f402785d6001c0138025804a029c7c2402780f201f478c80258ed62ad41fb8f72801740a40058483000e40bc03c807f00fa3cc47ed8f6d0bc6009c55884808017001c817800b019640b2005d02d00160094798400b800e40bc00c800b08d1009604e8007807a40a401e80071e6200942f180ba804b00cc01e824b004a035c2404033807a001c7988447006602ea012c03d1fb61aac05d806300b9001e01e9029007a02fc01e8007017601c402040038006009202dc0030f49014e0018cb8809b000c0f8404b80060c72022c00304f900fe001810a8073000c2fc4029800605d2011c003077900760018028800f000c01e803f1f3a008c819845d0496011400e80392056012c038826116a640d4778800703de12ac355890f123205ac1969030809700f405f4039807a40a40358fdb0072037c2404039800600f401f8f9d00d63f6c0718245026600e4043403f800600f408a803f017640a403b8fdb009640ac122827b04722994240404b800600f403b8fdb2052020c011845f00be1202022c03d004640cc27b8505048a40aa01fc083007a017403880c68047008c01e803f0176014c8164023807a40a4241803f017600f422e86a321b6008a01fc03d012a069a01ec0a9015d00ce22e8044804f008c01e401f85c60182007c49f1e71002e59280038006043c00f802700220ce400f8097019e003c00f8003001a009c019807f0022002c097815d02d6296a019c01114f9009e00f8005012e030c040800b0172001a00fc003022a030c530806f01762284032400f818640a4002900d0022000c006903b007e0454432810f029a002c03f807700f6411479c8f75019a036c81f40038186000c0078097000d003e00180c3003e3e74007902c803f000c00f903f001e3e7a00fc01100060abc046800f838a009a003d01b000a40b2001c03f029a044c040800b0006003c00f900d1f3e436c013904f000e412c047815d2089001e0138011209e020400586b10f5a43bc56b904d208a001c266853b06ea17f446480f0800f009c008904f0906001c822808f0a76412c1638efb00660bfc18282d11eea0f340e480d901c2040441f8ccb039e198a019c53b02ed007e00780030186002c00f808d0016030c01f8003001e0de400f80810066009c4a588e708be0a3c1488a5b1246227c10484d909ae0e1402586e721b61be2025c6b1001643ba019c00b0186000c00788e9003f00440198811016d003e00180c30102002c05d90db00b5000e06180051f3a40a4025803f029a044c0058d21018600148158003011240cc814803f09060534040800b20620484007890f1232120486d801f206a0214196400fa16e21fc24381eb0a6e13dc278800e809702040038003009a012c1358269053e018635f80ec80971afc003804b06de06e2025c0070d7e012c092829f06de07a2025c2570516012c144404d809a045401f814d0226007c240404da05e01a42484027822a0204005804d2076436c8278027209a0184039903f00ce230c8254067849602bc01f814d02d20dd481481150d860a4c3a58b0900aa024c16b8efb1eea3ce4096806680e7092c057803f029a04548148011004e413403081690016020486d904f000e000c03986bd0262059c3b48a5b03423bec16088070149009e005808121b6009a030c24b015e40a4008806114b60a4c0058081007e053486d904f00061d2c21281db13da244481f883d03962bd404984a51df63dd423e80ab09ee0bdc79c4027830e009c09c404d809a01be040800b008901863588295007e053404080030f5a0b84069879e809b0044548803f06f2239c148828f1296004452d80b3124500fe0378005009a044401f862501aa0ce201fc06f000a018401f80a18142404a01fc1c5007e40fc0378005201a002c03f904501b70574333403f838a01bc0028081001600fc86d81e2807f01bc0e280cf0ed6004401f807f025d00fe03780110016057401f40cf800a0abc008901a80df01840618081001640ac0e280cf21b601ba067c04d018604440738fda80c3013406d80c300c204447ed80cf00c9036e02680610222035406d833881d703ac0f140db81b6018406780d501df01dc24f40db80c2033c32f88d080c30134088806101b6001442740db80c202ec061804d022201ac7ed406181860134088824b0c4a0184008804d0222092c3128389009a044412586c90c490326008812e8173436c01640ad96d602e2026c04d000a03ba026c0af015a013406480af015a3ed405181de81930c2c2bc40ad809a050c7db40278102009c05680c901b503be040800b21f63ed2076c2e907e10136026840b1f690136002804d03bd03ae038804e81cf0204223806480ab01543f140db81da149c24982f30c6e) (ReplayFast.packedGroup 5 0x6ac16c8057169a00a452d886f0ed612d4182834f20f10096000802702da00040138011002e008401d8005035604bc05a904d121213a4843904b094a165c012832a804f005c0108001000a013c02c80b700963cb40be8017004200040028b4d009d005e0008005090612ac00b80eb009e00b480f831f0d6e18fc01385370e8600ac27d84f9057500ae3a482d30076117c002826d0776408c341870b2042070c16082971785009e0008005002e013c016863f090603ac80f84ab10ba233484684e920460bcc04d4017804e12ac000829100560b1c42e8955119a235430f8839212e42bc024852d04a209dc2ea839707be0d4c00b402b8002009c25585370056119427b84f1095600ac232801109d604ba015c2910956231446588cf105e420c5768489009209dc29682510b92192408d8153072e0d4c1ef85b7102e0d8a013c4ab0002009c24e84bd052217bc23a88c50c9220bc841804902f609dc2e78153072e101c1a985b706fe20d447b40278956120c000800501d6013c016901f063e1adc31f82d3004e3cb4596902309f20eec0748954804f0004002848301d605f2012c0af113e2d6c1054021819e000200fc0710005005e1b1859f11da229a00ac011003a3e3400a807d20dd005600880150c82417200ac0090022117c00a906f0072005c8334015803a0044060400f80f2003a009c1812021000e0008005016e000c00a81ab0002035400f80030356004a00fc3dd075a1ddc2a786a50a2a117459585f11692346c23c84950e32177c2f582e7166602f43ce40138002035415785f10025005600181ab000617c400080d5000e005415782d901ca21bc1e58a5a800f000406a8013055d000e001801f0002008406a800709320094013802990de296c826830503b6174454840278002001402780d510de296c82680e5060a1af4370802b013d009600080d505b1001e010800b00ae0004002804f06be03544378a5b05b20c14003402180062d3400fc00101aa0aba001c00300020014016801988ba005e0b5801380020354548815d14b5000e00080d50d52057c007800b0002001401680d508ba004c00181df02d6252c52d400380020014016804506be1aa40af800101aa1dac07789231ff612fc55c8b7f0042000a009c00b00020014016904d209e0b5c00b8fb90026034200bc00101aa11740b5904b0e9601d402a886f00523bea009c00101aa011477d8291097e01d44798703216e005c437400b8002001401a8011011a3e7a003c293216230ea001c86f00ea003a000c00b015e002c0038003000225642f1806c8003000c0058b6b000205c400f82eb003232541c9811f00a6)) (q (ReplayFast.packedGroup 4 0x3c0088a91001600040ed8021001a116400786a921b6000c82790450a76005477d88c3097e18648254015809a00a2005c019001e000400684590d52436c00580110ed601e424f801b002a039403e82910a7e014200cc001001a116435490db0006004e064800f80020014027800f001a06fc00f801700420164009401780020014023400f8002001400390128013022c0014007802e00040048019003a00440728009003a117c003800100120074008812f0002002400e8011001e009a00ec001000a00b48088ee30042008c0df4019802e002400080050032013c016802108b6007401f801f013100760008005002e3ba400cc00100220394004845f000e006400e8001002202c200cc0010022002422f80e5093e001c03c812e800f1174001816b0046001a004c02500560064004800100220842004c01900020094015801101ca1dac004816b006e41d200cc0250056117c017810900320082017c001004a00ac00880e480570004002804f00e200ac002901e8057000400280a311d100960008005004a013c7718071003a0f8a012c0010022009403880e5001f04bc00e800e804b0094010845f005600660008011003204ba015c0010022009a014c07d1ee9009e03e886e804b0004008810901c9005e0128027002e008404580010022) (q (ReplayFast.packedGroup 1 0xc03f80130001001e0018001000a003402d8007004200240188930800f001400b80050c82000c03f80c9000100160038001000a0282001c0070002) (ReplayFast.packedGroup 0 0x1000a003400380030352002400f80428013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35390 : (runProg 6 (evenMask 217) (s35390,get4 s35390 0) p35390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h41 h50 h57 h85 h89 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s35390 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R u123 Z3248 123),Z7492,(R u65 Z19 65)⟩,⟨Z721,Z4789,Z721,Z721⟩,⟨(R u32 Z1574 32),Z5431,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,Z6280,Z2335,Z2335⟩⟩,⟨⟨(R (R u5 Z218 5) u21 21),Z3498,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨Z972,Z4954,Z972,Z972⟩,⟨Z1763,Z5609,Z1763,Z1763⟩,⟨(R u112 Z2478 112),(R (R Z6542 u41 41) u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z386,Z3761,Z386,Z386⟩,⟨Z1155,Z5141,Z1155,Z1155⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨(R (R Z2759 u50 50) u53 53),Z6842,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z564,Z4204,Z564,Z564⟩,⟨(R Z1385 u59 59),Z5298,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u48 Z2050 48),Z6064,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 (R Z2997 u121 121) 122),(R (R Z7138 u41 41) u105 105),(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u112 (R u96 Z3310 96) 112),(R (R Z7546 u41 41) u105 105),(R u65 Z71 65)⟩,⟨Z761,Z4818,Z761,Z761⟩,⟨(R u96 Z1606 96),Z5472,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),Z6334,(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z289,Z3560,Z289,Z289⟩,⟨Z1017,Z5014,Z1017,Z1017⟩,⟨Z1815,Z5673,Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R (R Z6601 u41 41) u105 105),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3821,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1191,Z5183,Z1191,Z1191⟩,⟨Z1966,Z5872,Z1966,Z1966⟩,⟨Z2795,Z6932,Z2795,Z2795⟩⟩,⟨⟨Z613,Z4364,Z613,Z613⟩,⟨(R u32 Z1430 32),Z5333,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2162 u58 58),Z6110,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R (R Z7250 u41 41) u105 105),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z160,Z3361,(R Z7700 u89 89),Z160⟩,⟨(R u48 (R u32 Z797 32) 48),Z4861,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5511,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2402 48),Z6384,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z310,Z3620,Z310,Z310⟩,⟨Z1038,Z5065,Z1038,Z1038⟩,⟨Z1847,Z5743,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z6650 u41 41) u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z506,Z3868,Z506,Z506⟩,⟨(R u96 Z1232 96),Z5221,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1993,Z5970,Z1993,Z1993⟩,⟨(R Z2835 u117 117),(R (R Z6994 u41 41) u105 105),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z647,Z4588,Z647,Z647⟩,⟨Z1482,Z5368,Z1482,Z1482⟩,⟨Z2233,Z6166,Z2233,Z2233⟩,⟨Z3109,Z7376,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z184,Z3436,(R (R Z7776 u41 41) u105 105),Z184⟩,⟨Z927,Z4926,Z927,Z927⟩,⟨Z1723,Z5558,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6436,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3672,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1121,Z5096,Z1121,Z1121⟩,⟨Z1868,Z5785,Z1868,Z1868⟩,⟨Z2673,(R (R Z6786 u41 41) u105 105),Z2673,Z2673⟩⟩,⟨⟨Z542,Z4012,Z542,Z542⟩,⟨Z1324,Z5261,Z1324,Z1324⟩,⟨Z2021,Z6016,Z2021,Z2021⟩,⟨Z2879,(R (R Z7075 u41 41) u105 105),Z2879,Z2879⟩⟩,⟨⟨Z678,Z4744,Z678,Z678⟩,⟨(R u32 Z1531 32),Z5393,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),Z6240,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3181 u58 58),(R Z7435 u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 Z3254 123),(R Z7513 u89 89),(R u65 Z27 65)⟩,⟨Z737,Z4793,Z737,Z737⟩,⟨(R u32 Z1578 32),Z5444,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u105 105),Z6300,(R Z2342 u105 105),(R Z2342 u105 105)⟩⟩,⟨⟨(R u5 Z251 5),Z3506,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R Z985 u81 81),Z4970,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5618,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z6548,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z404,Z3793,Z404,Z404⟩,⟨(R Z1169 u21 21),Z5145,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1948,Z5848,Z1948,Z1948⟩,⟨Z2775,(R (R Z6864 u41 41) u105 105),Z2775,Z2775⟩⟩,⟨⟨Z588,Z4264,Z588,Z588⟩,⟨Z1403,Z5306,Z1403,Z1403⟩,⟨(R u112 Z2065 112),(R (R Z6076 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u123 Z3032 123),(R (R Z7153 u41 41) u105 105),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3326,(R (R (R Z7581 u41 41) u89 89) u105 105),(R u65 Z117 65)⟩,⟨Z767,Z4828,Z767,Z767⟩,⟨(R u32 Z1627 32),Z5476,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),Z6351,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R Z294 u69 69),Z3572,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1022,Z5030,Z1022,Z1022⟩,⟨Z1821,Z5692,Z1821,Z1821⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6606,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z491,Z3829,Z491,Z491⟩,⟨Z1199,Z5189,Z1199,Z1199⟩,⟨Z1970,Z5887,Z1970,Z1970⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6948 u89 89),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨(R u96 Z1444 96),Z5340,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u122 Z2179 122),Z6131,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3077 u59 59),(R (R Z7273 u41 41) u105 105),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3394,(R Z7708 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4875,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5522,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2406 48),Z6411,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z332,Z3639,Z332,Z332⟩,⟨(R u85 Z1070 85),Z5069,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1853,Z5749,Z1853,Z1853⟩,⟨Z2647,Z6670,Z2647,Z2647⟩⟩,⟨⟨Z510,Z3876,Z510,Z510⟩,⟨(R u96 Z1241 96),Z5235,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2001,Z5990,Z2001,Z2001⟩,⟨Z2840,(R (R Z7016 u41 41) u105 105),Z2840,Z2840⟩⟩,⟨⟨Z656,Z4644,Z656,Z656⟩,⟨(R u85 Z1501 85),Z5376,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2243 48),Z6184,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,(R (R Z7382 u41 41) u105 105),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z188,Z3454,(R (R Z7797 u41 41) u105 105),Z188⟩,⟨(R Z933 u81 81),Z4932,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5582,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6502 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z357,Z3708,Z357,Z357⟩,⟨(R u85 Z1126 85),Z5105,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1873,Z5794,Z1873,Z1873⟩,⟨Z2677,(R (R Z6799 u41 41) u105 105),Z2677,Z2677⟩⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,⟨(R u122 Z1348 122),Z5265,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2025,Z6036,Z2025,Z2025⟩,⟨Z2892,(R (R Z7088 u41 41) u105 105),Z2892,Z2892⟩⟩,⟨⟨Z689,Z4758,Z689,Z689⟩,⟨(R u32 Z1535 32),Z5402,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z6254,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 Z3190 122),(R Z7440 u89 89),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3264,(R Z7518 u89 89),(R u65 Z63 65)⟩,⟨Z741,Z4803,Z741,Z741⟩,⟨(R u32 Z1582 32),Z5453,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2346 u105 105),Z6318,(R Z2346 u105 105),(R Z2346 u105 105)⟩⟩,⟨⟨Z261,Z3527,Z261,Z261⟩,⟨Z992,Z4985,Z992,Z992⟩,⟨Z1798,Z5637,Z1798,Z1798⟩,⟨(R u112 Z2487 112),Z6568,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3800,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),Z5150,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨Z2779,(R Z6890 u89 89),Z2779,Z2779⟩⟩,⟨⟨Z594,Z4288,Z594,Z594⟩,⟨(R Z1407 u89 89),Z5317,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2073 112),Z6084,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 Z3042 123),(R (R Z7181 u41 41) u105 105),(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3335,(R (R Z7612 u41 41) u105 105),(R u65 Z127 65)⟩,⟨Z772,Z4839,Z772,Z772⟩,⟨(R u32 Z1633 32),Z5488,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),Z6363,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3595,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1027,Z5057,Z1027,Z1027⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨(R u123 (R u113 Z2603 113) 123),Z6626,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨(R u32 Z1210 32),Z5197,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,Z5934,Z1974,Z1974⟩,⟨Z2818,(R (R Z6964 u41 41) u105 105),Z2818,Z2818⟩⟩,⟨⟨(R u5 Z626 5),Z4512,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1451 96),Z5346,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2184 u105 105),Z6138,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u123 (R u122 Z3082 122) 123),(R (R Z7313 u41 41) u105 105),(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩⟩,⟨⟨⟨Z175,Z3412,(R (R (R Z7717 u41 41) u89 89) u105 105),Z175⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4903,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5537,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R (R Z6421 u41 41) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z343,Z3645,Z343,Z343⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5076,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1858,Z5760,Z1858,Z1858⟩,⟨(R (R Z2651 u50 50) u51 51),Z6714,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z519,Z3880,Z519,Z519⟩,⟨(R u96 Z1247 96),Z5241,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,Z5996,Z2010,Z2010⟩,⟨Z2864,Z7038,Z2864,Z2864⟩⟩,⟨⟨(R Z665 u69 69),Z4734,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1508,Z5382,Z1508,Z1508⟩,⟨(R u48 Z2253 48),Z6212,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3154 u121 121),Z7407,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z192,Z3460,(R (R Z7818 u41 41) u105 105),Z192⟩,⟨(R (R Z957 u3 3) u17 17),Z4941,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1752,Z5588,Z1752,Z1752⟩,⟨(R u48 Z2462 48),(R Z6512 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z372,Z3716,Z372,Z372⟩,⟨(R u85 Z1130 85),Z5117,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5811,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2734,(R (R Z6811 u41 41) u105 105),Z2734,Z2734⟩⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,⟨(R u122 Z1353 122),Z5272,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2029,Z6046,Z2029,Z2029⟩,⟨(R u122 Z2985 122),(R Z7119 u89 89),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z695,Z4769,Z695,Z695⟩,⟨(R u96 Z1549 96),Z5414,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z6264,Z2295,Z2295⟩,⟨Z3208,(R (R Z7461 u41 41) u105 105),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u48 (R u32 Z3284 32) 48),Z7530,(R u65 Z67 65)⟩,⟨Z746,Z4813,Z746,Z746⟩,⟨(R u96 Z1602 96),Z5464,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z6326,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z284,Z3534,Z284,Z284⟩,⟨Z1005,Z4996,Z1005,Z1005⟩,⟨Z1810,Z5658,Z1810,Z1810⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6578,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,⟨(R u85 Z1187 85),Z5164,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z1958,Z5868,Z1958,Z1958⟩,⟨(R Z2783 u117 117),Z6900,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z606,Z4332,Z606,Z606⟩,⟨(R u32 Z1420 32),Z5326,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2151,Z6100,Z2151,Z2151⟩,⟨(R u123 (R Z3046 u121 121) 123),(R (R Z7208 u41 41) u105 105),(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z139,Z3351,(R Z7688 u89 89),Z139⟩,⟨Z777,Z4848,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5502,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),(R (R Z6374 u41 41) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u5 Z303 5),Z3616,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1031,Z5061,Z1031,Z1031⟩,⟨Z1843,Z5724,Z1843,Z1843⟩,⟨(R u113 Z2613 113),(R (R Z6634 u41 41) u105 105),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z502,Z3862,Z502,Z502⟩,⟨(R u32 Z1218 32),Z5211,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1983,Z5960,Z1983,Z1983⟩,⟨Z2823,(R (R (R Z6985 u41 41) u89 89) u105 105),Z2823,Z2823⟩⟩,⟨⟨(R u5 Z633 5),Z4564,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1458 96),Z5356,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u123 Z2223 123),Z6146,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u122 Z3094 122),(R (R (R Z7346 u41 41) u89 89) u105 105),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨Z180,Z3430,(R (R Z7749 u41 41) u105 105),Z180⟩,⟨Z921,Z4911,Z921,Z921⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5550,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2430 112),Z6426,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3658,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1116 u21 21),Z5087,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1864,Z5773,Z1864,Z1864⟩,⟨Z2667,(R (R Z6741 u41 41) u105 105),Z2667,Z2667⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3886,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1307,Z5250,Z1307,Z1307⟩,⟨Z2016,(R (R Z6004 u41 41) u105 105),Z2016,Z2016⟩,⟨Z2870,Z7068,Z2870,Z2870⟩⟩,⟨⟨(R Z670 u69 69),Z4738,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1521 32),Z5386,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z6230,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3166,Z7415,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3489,(R (R Z7826 u41 41) u105 105),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4945,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1759,Z5597,Z1759,Z1759⟩,⟨(R u112 Z2474 112),Z6535,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z378,Z3756,Z378,Z378⟩,⟨Z1138,Z5128,Z1138,Z1138⟩,⟨Z1930,Z5815,Z1930,Z1930⟩,⟨Z2754,(R Z6831 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,⟨Z1374,Z5286,Z1374,Z1374⟩,⟨(R u48 Z2044 48),(R Z6058 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z7123 u89 89),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z705,Z4785,Z705,Z705⟩,⟨(R u96 Z1559 96),Z5421,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6272,Z2315,Z2315⟩,⟨(R Z3233 u59 59),(R (R Z7470 u41 41) u105 105),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u123 Z3249 123),(R (R Z7494 u41 41) u105 105),(R u65 Z21 65)⟩,⟨Z723,Z4790,Z723,Z723⟩,⟨(R u32 Z1575 32),Z5434,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z6290,Z2336,Z2336⟩⟩,⟨⟨Z247,Z3500,Z247,Z247⟩,⟨Z979,Z4956,Z979,Z979⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u112 Z2479 112),(R (R Z6544 u41 41) u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z391,Z3762,Z391,Z391⟩,⟨Z1166,Z5142,Z1166,Z1166⟩,⟨Z1941,Z5834,Z1941,Z1941⟩,⟨Z2771,(R (R Z6849 u41 41) u105 105),Z2771,Z2771⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨Z1394,Z5303,Z1394,Z1394⟩,⟨(R u112 Z2058 112),Z6066,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z2998 122),(R (R Z7145 u41 41) u105 105),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩⟩,⟨⟨⟨Z87,Z3318,(R (R Z7547 u41 41) u105 105),Z87⟩,⟨Z764,Z4819,Z764,Z764⟩,⟨(R u96 Z1607 96),Z5473,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z6348,(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z290,Z3564,Z290,Z290⟩,⟨Z1018,Z5015,Z1018,Z1018⟩,⟨Z1817,Z5679,Z1817,Z1817⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z6602 u41 41) u105 105),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,⟨Z1192,Z5184,Z1192,Z1192⟩,⟨Z1967,Z5874,Z1967,Z1967⟩,⟨Z2796,Z6938,Z2796,Z2796⟩⟩,⟨⟨Z614,Z4368,Z614,Z614⟩,⟨(R u32 Z1431 32),Z5336,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u122 Z2176 122),Z6114,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3052,(R (R Z7258 u41 41) u105 105),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z161,Z3370,(R Z7701 u89 89),Z161⟩,⟨(R u112 (R u96 Z813 96) 112),Z4862,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5512,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2403 48),Z6398,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u5 Z316 5),Z3632,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1039,Z5066,Z1039,Z1039⟩,⟨Z1848,Z5744,Z1848,Z1848⟩,⟨Z2628,(R (R Z6652 u41 41) u105 105),Z2628,Z2628⟩⟩,⟨⟨Z507,Z3873,Z507,Z507⟩,⟨(R u96 Z1235 96),Z5225,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1994,Z5974,Z1994,Z1994⟩,⟨(R Z2836 u117 117),(R (R Z7002 u41 41) u105 105),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z650,Z4596,Z650,Z650⟩,⟨Z1485,Z5373,Z1485,Z1485⟩,⟨(R u123 Z2234 123),Z6170,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3115,(R (R Z7377 u41 41) u105 105),Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z185,Z3437,(R (R Z7777 u41 41) u105 105),Z185⟩,⟨(R Z930 u81 81),Z4927,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5564,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2435 112),Z6446,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z353,Z3675,Z353,Z353⟩,⟨(R u85 Z1122 85),Z5097,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1869,Z5786,Z1869,Z1869⟩,⟨Z2674,(R Z6795 u89 89),Z2674,Z2674⟩⟩,⟨⟨Z543,Z4016,Z543,Z543⟩,⟨(R Z1330 u58 58),Z5262,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2022,Z6026,Z2022,Z2022⟩,⟨Z2887,Z7081,Z2887,Z2887⟩⟩,⟨⟨Z679,Z4745,Z679,Z679⟩,⟨(R u32 Z1532 32),Z5394,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),Z6242,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3182,(R (R (R Z7437 u41 41) u89 89) u105 105),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 Z3255 123),(R Z7514 u89 89),(R u65 Z32 65)⟩,⟨Z738,Z4798,Z738,Z738⟩,⟨(R u32 Z1579 32),Z5445,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2343 u105 105),(R Z6306 u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩⟩,⟨⟨(R u5 Z255 5),Z3509,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R Z986 u81 81),Z4971,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5620,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z6552,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z405,Z3794,Z405,Z405⟩,⟨(R Z1170 u21 21),Z5146,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1950,Z5849,Z1950,Z1950⟩,⟨Z2776,(R (R Z6865 u41 41) u105 105),Z2776,Z2776⟩⟩,⟨⟨Z590,Z4268,Z590,Z590⟩,⟨(R u123 Z1404 123),Z5309,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u112 Z2067 112),Z6078,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u123 Z3033 123),(R (R Z7154 u41 41) u105 105),(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,(R (R Z7590 u41 41) u105 105),(R u65 Z118 65)⟩,⟨Z768,Z4829,Z768,Z768⟩,⟨(R u32 Z1628 32),Z5477,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z6352,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3575,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1023,Z5053,Z1023,Z1023⟩,⟨Z1822,Z5697,Z1822,Z1822⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6608,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z492,Z3830,Z492,Z492⟩,⟨Z1201,Z5191,Z1201,Z1201⟩,⟨Z1971,Z5891,Z1971,Z1971⟩,⟨(R (R Z2809 u51 51) u53 53),Z6949,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u5 Z620 5),Z4444,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1445 96),Z5342,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2180,Z6132,Z2180,Z2180⟩,⟨(R Z3078 u58 58),(R (R Z7277 u41 41) u105 105),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩⟩,⟨⟨⟨Z172,Z3395,(R (R (R Z7712 u41 41) u89 89) u105 105),Z172⟩,⟨Z883,Z4900,Z883,Z883⟩,⟨(R u96 Z1652 96),Z5523,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2407 48),Z6412,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z333,Z3641,Z333,Z333⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5070,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1854,Z5752,Z1854,Z1854⟩,⟨Z2648,Z6672,Z2648,Z2648⟩⟩,⟨⟨Z511,Z3877,Z511,Z511⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,Z5991,Z2004,Z2004⟩,⟨Z2841,(R (R Z7017 u41 41) u105 105),Z2841,Z2841⟩⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨Z1502,Z5377,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z6202,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z7403,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z189,Z3455,(R (R Z7798 u41 41) u105 105),Z189⟩,⟨(R Z934 u81 81),Z4937,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1749,Z5583,Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R (R (R Z6506 u41 41) u89 89) u105 105),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z359,Z3710,Z359,Z359⟩,⟨(R u85 Z1127 85),Z5110,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u5 Z1875 5),Z5798,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨Z2678,Z6800,Z2678,Z2678⟩⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,⟨(R u122 Z1349 122),Z5266,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2026,Z6038,Z2026,Z2026⟩,⟨(R u57 (R u49 Z2911 49) 57),Z7098,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z692,Z4763,Z692,Z692⟩,⟨(R u96 Z1546 96),Z5407,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6258,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u122 Z3191 122),(R (R Z7446 u41 41) u105 105),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u48 (R u32 Z3274 32) 48),(R (R Z7524 u41 41) u105 105),(R u65 Z64 65)⟩,⟨Z742,Z4804,Z742,Z742⟩,⟨(R u96 Z1599 96),Z5457,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2347 u105 105),Z6320,(R Z2347 u105 105),(R Z2347 u105 105)⟩⟩,⟨⟨Z262,Z3528,Z262,Z262⟩,⟨Z993,Z4992,Z993,Z993⟩,⟨Z1800,Z5648,Z1800,Z1800⟩,⟨(R u113 Z2506 113),Z6570,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3810,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1181,Z5152,Z1181,Z1181⟩,⟨Z1955,Z5862,Z1955,Z1955⟩,⟨Z2780,Z6893,Z2780,Z2780⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨(R u32 Z1414 32),Z5318,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2074 112),Z6086,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3043 123),Z7189,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3337,(R (R Z7613 u41 41) u105 105),(R u65 Z128 65)⟩,⟨Z773,Z4840,Z773,Z773⟩,⟨(R u32 Z1636 32),Z5489,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2385 112),Z6366,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z299,Z3613,Z299,Z299⟩,⟨Z1028,Z5058,Z1028,Z1028⟩,⟨Z1832,Z5707,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6628,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨(R u32 Z1212 32),Z5198,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨Z2819,(R Z6982 u89 89),Z2819,Z2819⟩⟩,⟨⟨(R u5 Z627 5),Z4520,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1452 96),Z5348,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u123 Z3087 123),Z7324,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨Z176,Z3418,(R (R Z7734 u41 41) u105 105),Z176⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4904,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5544,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R (R Z6422 u41 41) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z344,Z3649,Z344,Z344⟩,⟨Z1095,Z5078,Z1095,Z1095⟩,⟨Z1859,Z5764,Z1859,Z1859⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6720 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,⟨(R u57 Z1258 57),Z5242,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2013,Z5998,Z2013,Z2013⟩,⟨Z2865,(R (R Z7046 u41 41) u105 105),Z2865,Z2865⟩⟩,⟨⟨(R Z666 u69 69),Z4735,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1512 85),Z5383,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2254 48),Z6214,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7410,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z193,Z3462,(R (R Z7819 u41 41) u105 105),Z193⟩,⟨(R (R Z958 u17 17) u51 51),Z4942,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1753,Z5589,Z1753,Z1753⟩,⟨(R u48 Z2471 48),(R Z6516 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z374,Z3719,Z374,Z374⟩,⟨(R u85 Z1131 85),Z5118,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5812,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2748,Z6812,Z2748,Z2748⟩⟩,⟨⟨Z557,Z4128,Z557,Z557⟩,⟨(R Z1354 u89 89),Z5277,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2038 48),Z6048,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u122 Z2988 122),(R Z7120 u89 89),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z697,Z4773,Z697,Z697⟩,⟨(R u96 Z1556 96),Z5415,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,(R (R Z6266 u41 41) u105 105),Z2305,Z2305⟩,⟨Z3211,Z7462,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u112 (R u96 Z3300 96) 112),(R (R Z7532 u41 41) u105 105),(R u65 Z68 65)⟩,⟨Z747,Z4814,Z747,Z747⟩,⟨(R u96 Z1603 96),Z5465,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z6328,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z285,Z3536,Z285,Z285⟩,⟨Z1010,Z5001,Z1010,Z1010⟩,⟨Z1812,Z5665,Z1812,Z1812⟩,⟨(R u113 Z2549 113),Z6580,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨(R u85 Z1188 85),Z5167,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1959,Z5869,Z1959,Z1959⟩,⟨(R Z2784 u117 117),(R (R Z6910 u41 41) u105 105),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z607,Z4336,Z607,Z607⟩,⟨(R u32 Z1424 32),Z5328,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2154,Z6104,Z2154,Z2154⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7211,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z141,Z3352,(R (R (R Z7690 u41 41) u89 89) u105 105),Z141⟩,⟨(R u48 (R u32 Z787 32) 48),Z4849,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5505,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),(R (R Z6376 u41 41) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R u5 Z304 5),Z3617,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1035,Z5062,Z1035,Z1035⟩,⟨Z1844,Z5727,Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R (R Z6636 u41 41) u105 105),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z503,Z3863,Z503,Z503⟩,⟨(R u32 Z1219 32),Z5212,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1989,Z5964,Z1989,Z1989⟩,⟨Z2832,(R Z6986 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z634,Z4568,Z634,Z634⟩,⟨Z1466,Z5357,Z1466,Z1466⟩,⟨Z2224,Z6148,Z2224,Z2224⟩,⟨Z3105,(R (R Z7355 u41 41) u105 105),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z181,Z3432,(R (R Z7750 u41 41) u105 105),Z181⟩,⟨Z922,Z4916,Z922,Z922⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5552,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),Z6428,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3661,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1117 u21 21),Z5088,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1865,Z5778,Z1865,Z1865⟩,⟨Z2670,Z6747,Z2670,Z2670⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3976,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1312,Z5253,Z1312,Z1312⟩,⟨Z2017,Z6006,Z2017,Z2017⟩,⟨Z2872,Z7069,Z2872,Z2872⟩⟩,⟨⟨Z671,Z4739,Z671,Z671⟩,⟨(R u32 Z1522 32),Z5388,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6234,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3167,(R (R Z7416 u41 41) u105 105),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3491,(R (R Z7829 u41 41) u105 105),(R u5 (R u1 Z205 1) 5)⟩,⟨Z967,Z4946,Z967,Z967⟩,⟨Z1760,Z5599,Z1760,Z1760⟩,⟨(R u112 Z2475 112),Z6536,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z379,Z3758,Z379,Z379⟩,⟨Z1140,Z5133,Z1140,Z1140⟩,⟨Z1931,Z5816,Z1931,Z1931⟩,⟨(R (R Z2755 u50 50) u53 53),(R (R (R Z6832 u41 41) u89 89) u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z561,Z4164,Z561,Z561⟩,⟨Z1377,Z5287,Z1377,Z1377⟩,⟨(R u48 Z2045 48),(R Z6060 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7124 u89 89),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z706,Z4786,Z706,Z706⟩,⟨(R u96 Z1560 96),Z5422,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨(R Z3234 u59 59),(R (R Z7473 u41 41) u105 105),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u123 Z3250 123),Z7495,(R u65 Z23 65)⟩,⟨Z735,Z4791,Z735,Z735⟩,⟨(R u32 Z1576 32),Z5436,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,Z6294,Z2337,Z2337⟩⟩,⟨⟨(R u5 Z249 5),Z3501,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨Z980,Z4967,Z980,Z980⟩,⟨Z1770,Z5611,Z1770,Z1770⟩,⟨(R u112 Z2480 112),Z6546,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z392,Z3763,Z392,Z392⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨Z1943,Z5835,Z1943,Z1943⟩,⟨Z2773,(R (R Z6856 u41 41) u105 105),Z2773,Z2773⟩⟩,⟨⟨Z567,Z4236,Z567,Z567⟩,⟨(R u123 Z1395 123),Z5304,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2061 112),Z6070,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 Z3030 123),Z7151,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R (R Z7548 u41 41) u105 105),(R u65 Z115 65)⟩,⟨Z765,Z4825,Z765,Z765⟩,⟨(R u96 Z1608 96),Z5474,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),Z6349,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z292,Z3566,Z292,Z292⟩,⟨Z1019,Z5020,Z1019,Z1019⟩,⟨Z1818,Z5681,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R (R Z6603 u41 41) u105 105),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z488,Z3827,Z488,Z488⟩,⟨Z1193,Z5185,Z1193,Z1193⟩,⟨Z1968,Z5875,Z1968,Z1968⟩,⟨Z2797,(R (R Z6939 u41 41) u105 105),Z2797,Z2797⟩⟩,⟨⟨Z616,Z4384,Z616,Z616⟩,⟨(R u32 Z1432 32),Z5337,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,(R Z6126 u89 89),Z2177,Z2177⟩,⟨(R (R Z3074 u58 58) u59 59),(R (R Z7265 u41 41) u105 105),(R (R Z3074 u58 58) u59 59),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3392,(R (R (R Z7705 u41 41) u89 89) u105 105),(R (R Z162 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4867,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5514,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2404 48),Z6400,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z320,Z3633,Z320,Z320⟩,⟨Z1040,Z5067,Z1040,Z1040⟩,⟨Z1850,Z5745,Z1850,Z1850⟩,⟨Z2645,Z6656,Z2645,Z2645⟩⟩,⟨⟨Z508,Z3874,Z508,Z508⟩,⟨(R u96 Z1236 96),Z5227,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,Z5978,Z1996,Z1996⟩,⟨(R Z2837 u117 117),(R (R Z7009 u41 41) u105 105),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z651,Z4604,Z651,Z651⟩,⟨(R Z1490 u21 21),Z5374,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u123 Z2235 123),Z6174,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3121,(R (R Z7378 u41 41) u105 105),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z186,Z3439,(R (R Z7778 u41 41) u105 105),Z186⟩,⟨(R Z931 u81 81),Z4929,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5571,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6494 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z354,Z3677,Z354,Z354⟩,⟨(R u85 Z1124 85),Z5101,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1870,Z5787,Z1870,Z1870⟩,⟨Z2675,Z6796,Z2675,Z2675⟩⟩,⟨⟨Z544,Z4024,Z544,Z544⟩,⟨(R Z1333 u58 58),Z5263,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2023,Z6030,Z2023,Z2023⟩,⟨Z2890,(R Z7084 u89 89),Z2890,Z2890⟩⟩,⟨⟨Z680,Z4751,Z680,Z680⟩,⟨(R u32 Z1533 32),Z5397,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),Z6244,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3184 u58 58),(R Z7438 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u123 Z3256 123),(R (R (R Z7515 u41 41) u89 89) u105 105),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z739,Z4799,Z739,Z739⟩,⟨(R u32 Z1580 32),Z5447,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2344 u105 105),Z6310,(R Z2344 u105 105),(R Z2344 u105 105)⟩⟩,⟨⟨(R u5 Z256 5),Z3510,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R Z988 u81 81),Z4979,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1796,Z5621,Z1796,Z1796⟩,⟨(R u112 Z2484 112),Z6553,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1175 85),Z5147,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1951,Z5851,Z1951,Z1951⟩,⟨Z2777,(R (R Z6868 u41 41) u105 105),Z2777,Z2777⟩⟩,⟨⟨Z591,Z4276,Z591,Z591⟩,⟨(R u123 Z1405 123),Z5312,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u112 Z2070 112),Z6080,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u123 Z3034 123),(R (R Z7157 u41 41) u105 105),(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3331,(R (R Z7598 u41 41) u105 105),(R u65 Z125 65)⟩,⟨Z770,Z4831,Z770,Z770⟩,⟨(R u32 Z1629 32),Z5480,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R Z6358 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3578,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1024,Z5055,Z1024,Z1024⟩,⟨Z1824,Z5701,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6614,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z495,Z3831,Z495,Z495⟩,⟨(R u32 Z1203 32),Z5192,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,Z5922,Z1972,Z1972⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6952 u41 41) u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z621,Z4452,Z621,Z621⟩,⟨(R u96 Z1446 96),Z5343,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u122 Z2181 122),Z6134,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u123 (R u122 Z3080 122) 123),(R (R Z7300 u41 41) u105 105),(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩⟩,⟨⟨⟨Z173,Z3397,(R (R (R Z7713 u41 41) u89 89) u105 105),Z173⟩,⟨Z894,Z4901,Z894,Z894⟩,⟨(R u96 Z1653 96),Z5525,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z6414,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z334,Z3642,Z334,Z334⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5071,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1856,Z5754,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z6676,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z512,Z3878,Z512,Z512⟩,⟨(R u96 Z1244 96),Z5237,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2006,Z5992,Z2006,Z2006⟩,⟨Z2843,(R (R Z7018 u41 41) u105 105),Z2843,Z2843⟩⟩,⟨⟨Z660,Z4720,Z660,Z660⟩,⟨(R u85 Z1506 85),Z5378,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2248 48),(R (R Z6206 u41 41) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7404 u41 41) u105 105),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z190,Z3456,(R (R Z7799 u41 41) u105 105),Z190⟩,⟨Z936,Z4939,Z936,Z936⟩,⟨Z1750,Z5584,Z1750,Z1750⟩,⟨(R u48 Z2458 48),(R (R (R Z6508 u41 41) u89 89) u105 105),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z360,Z3713,Z360,Z360⟩,⟨(R u85 Z1128 85),Z5111,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5801,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2679,Z6808,Z2679,Z2679⟩⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,⟨Z1350,Z5267,Z1350,Z1350⟩,⟨Z2027,Z6040,Z2027,Z2027⟩,⟨(R u122 Z2983 122),(R (R Z7100 u41 41) u105 105),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z693,Z4767,Z693,Z693⟩,⟨(R u96 Z1547 96),Z5408,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6260,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u122 Z3201 122),Z7452,(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R u48 (R u32 Z3280 32) 48),Z7525,(R u65 Z65 65)⟩,⟨Z743,Z4806,Z743,Z743⟩,⟨(R u96 Z1600 96),Z5459,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,(R (R Z6322 u41 41) u105 105),Z2348,Z2348⟩⟩,⟨⟨Z263,Z3531,Z263,Z263⟩,⟨Z996,Z4993,Z996,Z996⟩,⟨Z1808,Z5649,Z1808,Z1808⟩,⟨(R u113 Z2509 113),(R (R Z6574 u41 41) u105 105),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨(R u85 Z1185 85),Z5156,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1956,Z5863,Z1956,Z1956⟩,⟨(R Z2781 u117 117),(R (R Z6894 u41 41) u105 105),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z600,Z4308,Z600,Z600⟩,⟨(R u32 Z1418 32),Z5320,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2076 112),Z6088,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3044 123),(R (R Z7195 u41 41) u105 105),(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3339,(R (R Z7614 u41 41) u105 105),(R u65 Z129 65)⟩,⟨Z774,Z4842,Z774,Z774⟩,⟨(R u32 Z1638 32),Z5493,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),Z6370,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z300,Z3614,Z300,Z300⟩,⟨Z1029,Z5059,Z1029,Z1029⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R (R Z6630 u41 41) u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3860,Z500,Z500⟩,⟨(R u32 Z1215 32),Z5202,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨Z2821,(R Z6983 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z628,Z4536,Z628,Z628⟩,⟨(R u96 Z1456 96),Z5353,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2198,(R (R Z6142 u41 41) u105 105),Z2198,Z2198⟩,⟨(R u123 Z3088 123),(R (R Z7325 u41 41) u105 105),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨Z177,Z3420,(R (R Z7741 u41 41) u105 105),Z177⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4906,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5547,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R (R Z6423 u41 41) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z345,Z3651,Z345,Z345⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨Z1860,Z5765,Z1860,Z1860⟩,⟨Z2659,(R (R Z6724 u41 41) u105 105),Z2659,Z2659⟩⟩,⟨⟨Z531,Z3882,Z531,Z531⟩,⟨(R u57 Z1261 57),Z5247,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2014,Z6000,Z2014,Z2014⟩,⟨Z2866,Z7052,Z2866,Z2866⟩⟩,⟨⟨(R Z668 u69 69),Z4736,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1515 u89 89),Z5384,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),Z6216,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7412 u89 89),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3465,(R (R Z7822 u41 41) u105 105),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4943,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1756,Z5591,Z1756,Z1756⟩,⟨(R u112 Z2472 112),Z6533,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z375,Z3722,Z375,Z375⟩,⟨Z1133,Z5122,Z1133,Z1133⟩,⟨(R (R Z1923 u69 69) u117 117),Z5813,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2749,(R Z6829 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨(R u48 Z2039 48),Z6050,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u122 Z2990 122),(R (R (R Z7121 u41 41) u89 89) u105 105),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z702,Z4774,Z702,Z702⟩,⟨(R u96 Z1557 96),Z5416,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,(R (R Z6268 u41 41) u105 105),Z2310,Z2310⟩,⟨Z3226,(R (R Z7468 u41 41) u105 105),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u112 (R u96 Z3306 96) 112),Z7533,(R u65 Z69 65)⟩,⟨Z748,Z4816,Z748,Z748⟩,⟨(R u96 Z1604 96),Z5466,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z6330,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z287,Z3553,Z287,Z287⟩,⟨Z1015,Z5007,Z1015,Z1015⟩,⟨Z1813,Z5666,Z1813,Z1813⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6584,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z478,Z3818,Z478,Z478⟩,⟨(R u85 Z1189 85),Z5173,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1960,Z5870,Z1960,Z1960⟩,⟨(R Z2785 u117 117),Z6911,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z611,Z4344,Z611,Z611⟩,⟨(R u32 Z1425 32),Z5330,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2157 u41 41) u58 58),Z6106,(R (R Z2157 u41 41) u58 58),(R (R Z2157 u41 41) u58 58)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R (R Z7220 u41 41) u105 105),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z158,Z3357,(R Z7697 u89 89),Z158⟩,⟨(R u48 (R u32 Z793 32) 48),Z4854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5507,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6378,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z308,Z3618,Z308,Z308⟩,⟨Z1036,Z5063,Z1036,Z1036⟩,⟨Z1845,Z5733,Z1845,Z1845⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z6638 u41 41) u105 105),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,⟨(R u32 Z1221 32),Z5215,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,Z5966,Z1990,Z1990⟩,⟨Z2833,(R Z6987 u89 89),Z2833,Z2833⟩⟩,⟨⟨(R u5 Z638 5),Z4572,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨Z1472,Z5362,Z1472,Z1472⟩,⟨(R u123 Z2225 123),Z6152,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u57 Z3106 57),(R (R Z7363 u41 41) u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z182,Z3433,(R (R Z7753 u41 41) u105 105),Z182⟩,⟨Z923,Z4921,Z923,Z923⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5555,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),Z6432,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3663,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1119 u21 21),Z5090,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1866,Z5779,Z1866,Z1866⟩,⟨Z2671,Z6750,Z2671,Z2671⟩⟩,⟨⟨Z539,Z3984,Z539,Z539⟩,⟨Z1313,Z5257,Z1313,Z1313⟩,⟨Z2018,Z6008,Z2018,Z2018⟩,⟨Z2873,(R Z7071 u89 89),Z2873,Z2873⟩⟩,⟨⟨Z676,Z4741,Z676,Z676⟩,⟨(R u32 Z1523 32),Z5389,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6236,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3179 u58 58),Z7419,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3495,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z968,Z4948,Z968,Z968⟩,⟨Z1761,Z5603,Z1761,Z1761⟩,⟨(R u112 Z2476 112),Z6538,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z380,Z3759,Z380,Z380⟩,⟨Z1147,Z5137,Z1147,Z1147⟩,⟨Z1934,Z5828,Z1934,Z1934⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6834 u89 89),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z562,Z4172,Z562,Z562⟩,⟨(R Z1382 u59 59),Z5288,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u48 Z2047 48),Z6062,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7130 u41 41) u105 105),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z719,Z4787,Z719,Z719⟩,⟨(R u96 Z1561 96),Z5424,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6276,Z2330,Z2330⟩,⟨Z3235,(R Z7490 u89 89),Z3235,Z3235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3252,Z7497,(R u65 Z25 65)⟩,⟨Z736,Z4792,Z736,Z736⟩,⟨(R u32 Z1577 32),Z5442,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2341,Z6298,Z2341,Z2341⟩⟩,⟨⟨(R u5 Z250 5),Z3505,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R Z983 u81 81),Z4969,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5616,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6547,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z403,Z3764,Z403,Z403⟩,⟨Z1168,Z5144,Z1168,Z1168⟩,⟨Z1946,Z5837,Z1946,Z1946⟩,⟨Z2774,(R (R Z6863 u41 41) u105 105),Z2774,Z2774⟩⟩,⟨⟨Z586,Z4256,Z586,Z586⟩,⟨(R u123 Z1396 123),Z5305,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u112 Z2064 112),(R (R Z6074 u41 41) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 Z3031 123),(R (R Z7152 u41 41) u105 105),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R (R Z7551 u41 41) u105 105),(R u65 Z116 65)⟩,⟨Z766,Z4826,Z766,Z766⟩,⟨Z1624,Z5475,Z1624,Z1624⟩,⟨(R u48 Z2363 48),Z6350,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z293,Z3569,Z293,Z293⟩,⟨Z1021,Z5028,Z1021,Z1021⟩,⟨Z1820,Z5686,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R (R Z6604 u41 41) u105 105),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z489,Z3828,Z489,Z489⟩,⟨Z1194,Z5186,Z1194,Z1194⟩,⟨Z1969,Z5879,Z1969,Z1969⟩,⟨Z2807,Z6940,Z2807,Z2807⟩⟩,⟨⟨Z617,Z4432,Z617,Z617⟩,⟨(R u96 Z1440 96),Z5339,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u122 Z2178 122),Z6130,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z7272 u41 41) u105 105),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3393,(R Z7706 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4874,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5520,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z6409,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z331,Z3635,Z331,Z331⟩,⟨Z1041,Z5068,Z1041,Z1041⟩,⟨Z1852,Z5746,Z1852,Z1852⟩,⟨Z2646,Z6660,Z2646,Z2646⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1997,(R Z5986 u89 89),Z1997,Z1997⟩,⟨(R Z2839 u117 117),Z7015,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z654,Z4620,Z654,Z654⟩,⟨(R u85 Z1500 85),Z5375,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2237 u105 105),Z6182,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3135,(R (R Z7379 u41 41) u105 105),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z187,Z3452,(R (R Z7781 u41 41) u105 105),Z187⟩,⟨(R Z932 u81 81),Z4931,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5581,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6498 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z356,Z3680,Z356,Z356⟩,⟨(R u85 Z1125 85),Z5103,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨Z2676,Z6797,Z2676,Z2676⟩⟩,⟨⟨Z545,Z4044,Z545,Z545⟩,⟨Z1347,Z5264,Z1347,Z1347⟩,⟨Z2024,Z6034,Z2024,Z2024⟩,⟨Z2891,Z7085,Z2891,Z2891⟩⟩,⟨⟨Z688,Z4757,Z688,Z688⟩,⟨(R u32 Z1534 32),Z5398,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R Z6250 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3189 122),(R Z7439 u89 89),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3261,(R Z7516 u89 89),(R u65 Z62 65)⟩,⟨Z740,Z4801,Z740,Z740⟩,⟨(R u32 Z1581 32),Z5448,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,Z6314,Z2345,Z2345⟩⟩,⟨⟨(R u5 Z257 5),Z3512,(R u5 Z257 5),(R u5 Z257 5)⟩,⟨Z989,Z4981,Z989,Z989⟩,⟨Z1797,Z5624,Z1797,Z1797⟩,⟨(R u112 Z2485 112),Z6555,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1177 85),Z5148,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1953,Z5852,Z1953,Z1953⟩,⟨Z2778,Z6886,Z2778,Z2778⟩⟩,⟨⟨Z593,Z4280,Z593,Z593⟩,⟨(R u123 Z1406 123),Z5315,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u112 Z2071 112),Z6082,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u123 Z3035 123),Z7162,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3333,(R (R Z7605 u41 41) u105 105),(R u65 Z126 65)⟩,⟨Z771,Z4837,Z771,Z771⟩,⟨(R u32 Z1632 32),Z5481,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2377 112),Z6361,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3579,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1025,Z5056,Z1025,Z1025⟩,⟨Z1826,Z5704,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6616,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3854,Z497,Z497⟩,⟨(R u32 Z1209 32),Z5196,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1973,Z5930,Z1973,Z1973⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6960 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z622,Z4468,Z622,Z622⟩,⟨(R u96 Z1450 96),Z5345,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2182 122),Z6136,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u123 (R u122 Z3081 122) 123),Z7312,(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩⟩,⟨⟨⟨Z174,Z3399,(R (R (R Z7714 u41 41) u89 89) u105 105),Z174⟩,⟨(R (R Z904 u2 2) u17 17),Z4902,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1654 96),Z5531,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z6418,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z336,Z3644,Z336,Z336⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5072,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1857,Z5759,Z1857,Z1857⟩,⟨(R (R Z2650 u50 50) u51 51),Z6686,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z518,Z3879,Z518,Z518⟩,⟨(R u96 Z1245 96),Z5238,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z5994,Z2007,Z2007⟩,⟨Z2862,(R (R Z7021 u41 41) u105 105),Z2862,Z2862⟩⟩,⟨⟨Z663,Z4732,Z663,Z663⟩,⟨(R u85 Z1507 85),Z5381,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2249 48),(R (R Z6208 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7405,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩⟩,⟨⟨⟨Z191,Z3458,(R (R Z7802 u41 41) u105 105),Z191⟩,⟨Z941,Z4940,Z941,Z941⟩,⟨Z1751,Z5586,Z1751,Z1751⟩,⟨(R u48 Z2461 48),(R Z6510 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z366,Z3715,Z366,Z366⟩,⟨(R u85 Z1129 85),Z5116,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z5807,Z1899,Z1899⟩,⟨Z2680,Z6809,Z2680,Z2680⟩⟩,⟨⟨Z550,Z4104,Z550,Z550⟩,⟨(R u122 Z1351 122),Z5271,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2028,Z6042,Z2028,Z2028⟩,⟨(R u122 Z2984 122),(R Z7118 u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z694,Z4768,Z694,Z694⟩,⟨(R u96 Z1548 96),Z5413,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z6262,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u122 Z3202 122),(R (R Z7454 u41 41) u105 105),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u48 (R u32 Z3283 32) 48),Z7527,(R u65 Z66 65)⟩,⟨Z745,Z4812,Z745,Z745⟩,⟨(R u96 Z1601 96),Z5463,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R (R Z6324 u41 41) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z267,Z3533,Z267,Z267⟩,⟨Z999,Z4994,Z999,Z999⟩,⟨Z1809,Z5652,Z1809,Z1809⟩,⟨(R u113 Z2513 113),(R (R Z6576 u41 41) u105 105),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨(R u85 Z1186 85),Z5160,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1957,Z5865,Z1957,Z1957⟩,⟨(R Z2782 u117 117),Z6897,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z605,Z4312,Z605,Z605⟩,⟨(R u32 Z1419 32),Z5321,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2136,Z6098,Z2136,Z2136⟩,⟨(R u123 Z3045 123),Z7201,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3341,(R (R Z7617 u41 41) u105 105),(R u65 Z130 65)⟩,⟨Z775,Z4843,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5498,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6372,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u5 Z302 5),Z3615,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1030,Z5060,Z1030,Z1030⟩,⟨Z1839,Z5720,Z1839,Z1839⟩,⟨(R u123 (R u113 Z2612 113) 123),(R (R Z6632 u41 41) u105 105),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨(R u32 Z1216 32),Z5203,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨Z2822,(R Z6984 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R u5 Z632 5),Z4556,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1457 96),Z5354,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z6144 u41 41) u105 105),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u122 Z3093 122),(R Z7345 u89 89),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨Z179,Z3428,(R (R Z7748 u41 41) u105 105),Z179⟩,⟨Z920,Z4910,Z920,Z920⟩,⟨(R u96 Z1658 96),Z5548,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R (R Z6424 u41 41) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z346,Z3656,Z346,Z346⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨Z1863,Z5768,Z1863,Z1863⟩,⟨Z2664,(R Z6737 u89 89),Z2664,Z2664⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3885,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5248,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2015,(R (R Z6002 u41 41) u105 105),Z2015,Z2015⟩,⟨Z2867,(R (R Z7061 u41 41) u105 105),Z2867,Z2867⟩⟩,⟨⟨(R Z669 u69 69),Z4737,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1520 32),Z5385,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z6220,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3158,Z7413,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3488,(R (R Z7823 u41 41) u105 105),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4944,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1757,Z5592,Z1757,Z1757⟩,⟨(R u112 Z2473 112),Z6534,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z377,Z3724,Z377,Z377⟩,⟨Z1137,Z5127,Z1137,Z1137⟩,⟨Z1924,Z5814,Z1924,Z1924⟩,⟨Z2750,(R Z6830 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z559,Z4148,Z559,Z559⟩,⟨Z1371,Z5284,Z1371,Z1371⟩,⟨(R u48 Z2041 48),Z6052,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2992 122),(R Z7122 u89 89),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z704,Z4779,Z704,Z704⟩,⟨(R u96 Z1558 96),Z5417,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,Z6270,Z2311,Z2311⟩,⟨(R Z3232 u59 59),(R (R Z7469 u41 41) u105 105),(R Z3232 u59 59),(R Z3232 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R u112 (R u96 Z3309 96) 112),(R (R Z7539 u41 41) u105 105),(R u65 Z70 65)⟩,⟨Z749,Z4817,Z749,Z749⟩,⟨(R u96 Z1605 96),Z5467,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z6332,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z288,Z3555,Z288,Z288⟩,⟨Z1016,Z5012,Z1016,Z1016⟩,⟨Z1814,Z5671,Z1814,Z1814⟩,⟨(R u113 Z2551 113),Z6586,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3820,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u85 Z1190 85),Z5178,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1962,Z5871,Z1962,Z1962⟩,⟨Z2787,(R (R Z6925 u41 41) u105 105),Z2787,Z2787⟩⟩,⟨⟨Z612,Z4352,Z612,Z612⟩,⟨(R u32 Z1426 32),Z5331,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6108,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨(R u123 (R Z3049 u121 121) 123),(R (R (R Z7241 u41 41) u89 89) u105 105),(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩⟩,⟨⟨⟨Z159,Z3359,(R (R (R Z7698 u41 41) u89 89) u105 105),Z159⟩,⟨(R u48 (R u32 Z796 32) 48),Z4859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2401,Z6380,Z2401,Z2401⟩⟩,⟨⟨Z309,Z3619,Z309,Z309⟩,⟨Z1037,Z5064,Z1037,Z1037⟩,⟨Z1846,Z5738,Z1846,Z1846⟩,⟨(R u123 (R u113 Z2616 113) 123),(R (R Z6640 u41 41) u105 105),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z505,Z3866,Z505,Z505⟩,⟨(R u96 Z1229 96),Z5217,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1991,Z5968,Z1991,Z1991⟩,⟨(R Z2834 u117 117),(R Z6988 u89 89),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z645,Z4584,Z645,Z645⟩,⟨Z1476,Z5363,Z1476,Z1476⟩,⟨(R u123 Z2232 123),Z6156,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3108,(R (R Z7370 u41 41) u105 105),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z183,Z3434,(R (R Z7769 u41 41) u105 105),Z183⟩,⟨Z926,Z4924,Z926,Z926⟩,⟨Z1712,Z5557,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z6434,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3668,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1120 u21 21),Z5095,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1867,Z5784,Z1867,Z1867⟩,⟨Z2672,(R Z6782 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z541,Z3988,Z541,Z541⟩,⟨Z1315,Z5260,Z1315,Z1315⟩,⟨Z2019,Z6012,Z2019,Z2019⟩,⟨Z2876,Z7074,Z2876,Z2876⟩⟩,⟨⟨Z677,Z4742,Z677,Z677⟩,⟨(R u32 Z1530 32),Z5390,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6238,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3180 u58 58),(R Z7434 u89 89),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3496,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z969,Z4951,Z969,Z969⟩,⟨Z1762,Z5608,Z1762,Z1762⟩,⟨(R u112 Z2477 112),Z6540,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z385,Z3760,Z385,Z385⟩,⟨Z1148,Z5140,Z1148,Z1148⟩,⟨Z1936,Z5832,Z1936,Z1936⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6841 u41 41) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z563,Z4184,Z563,Z563⟩,⟨(R Z1383 u59 59),Z5293,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u48 Z2048 48),Z6063,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z7136,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z720,Z4788,Z720,Z720⟩,⟨(R u32 Z1573 32),Z5430,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2331,Z6278,Z2331,Z2331⟩,⟨(R Z3236 u59 59),Z7491,(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35390 ok35390)
