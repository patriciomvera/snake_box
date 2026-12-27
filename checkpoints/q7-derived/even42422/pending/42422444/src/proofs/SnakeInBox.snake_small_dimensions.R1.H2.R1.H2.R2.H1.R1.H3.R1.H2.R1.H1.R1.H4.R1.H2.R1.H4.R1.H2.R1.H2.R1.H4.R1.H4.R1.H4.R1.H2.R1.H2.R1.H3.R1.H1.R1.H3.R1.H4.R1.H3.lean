import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s43694 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 7305793443383040573466) (lf 1106053)) (node (lf 128104984289445) (lf 6420223625954293252120) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 9150503893848021368884) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810593) (lf 1157559255793827878) (lf 1810593) (lf 1810593))) (node (node (lf 13758734481) (lf 3162443) (lf 7748515307749944885286) (lf 13758734481)) (node (lf 16174686381) (lf 9298077833243826683932) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 9371900864724097204300) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389238829) (lf 693629111150739464) (lf 8389238829) (lf 8389238829))) (node (node (lf 14429905049) (lf 3473785) (lf 9003056058540317540434) (lf 14429905049)) (node (lf 1564859) (lf 9297942731852075089960) (lf 1564859) (lf 1564859)) (node (lf 134704738771141) (lf 1157536164036034568) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936101522781667380) (lf 945833992576466958) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1319065) (lf 8855148803294062952464) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 14832853147) (lf 747686059164614682) (lf 14832853147) (lf 14832853147)) (node (lf 16980467899) (lf 1071941381091704852) (lf 16980467899) (lf 16980467899)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 9002920919765170602010) (lf 13355786375)) (node (lf 19998916652) (lf 7527082313574408159256) (lf 19998916652) (lf 19998916652)) (node (lf 181425459003467) (lf 9298077847537477845046) (lf 181425459003467) (lf 181425459003467)) (node (lf 15638241477) (lf 1098986072023400516) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215997190170869775) (lf 3490139) (lf 8560235097389424853030) (lf 1215997190170869775)) (node (lf 16443187381) (lf 7600842271570151194654) (lf 16443187381) (lf 16443187381)) (node (lf 7583965263) (lf 9371909873022863589454) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 7748326140072920563720) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14563877001) (lf 878288798419763216) (lf 14563877001) (lf 14563877001)) (node (lf 16980091067) (lf 7896107275837910876200) (lf 16980091067) (lf 16980091067)) (node (lf 135804250415315) (lf 1157515273717448718) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298276040562678857908) (lf 7231862345302922264590) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 810742502202318980) (lf 8043555114444149587984) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670172896167502018) (lf 7379508373079091216430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241820701) (lf 1044923634571608090) (lf 6241820701) (lf 6241820701)) (node (lf 16980549821) (lf 1044926379994693652) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 92919001325703) (lf 3326251) (lf 8560036937906308562980) (lf 92919001325703)) (node (lf 7449600047) (lf 6346391615862070296604) (lf 7449600047) (lf 7449600047)) (node (lf 12249052440094493458500) (lf 9150566947541339553850) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9076870068535266164902) (lf 945866977925742625) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 8560199085085080240196) (lf 7600842263877932630150)) (node (lf 16577454263) (lf 9150422816960100646942) (lf 16577454263) (lf 16577454263)) (node (lf 16174948497) (lf 9372081014206750490710) (lf 16174948497) (lf 16174948497)) (node (lf 7584211049) (lf 7453232278088559411208) (lf 7584211049) (lf 7584211049))) (node (node (lf 837756402579759242) (lf 954875284275494988) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 8855401018067335692328) (lf 12819325111) (lf 12819325111)) (node (lf 8120901719) (lf 1071945231530573838) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672183) (lf 7748515294555805351950) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127004935774343) (lf 7600896307069098344464) (lf 127004935774343) (lf 127004935774343)) (node (lf 127007083520135) (lf 9371864819434403758126) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376087631) (lf 891802890870751265) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 1107994367903711252) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1171595) (lf 3547567) (lf 7748542328248197529636) (lf 1171595)) (node (lf 1450033) (lf 7379472334386467536924) (lf 1450033) (lf 1450033)) (node (lf 61029271330891) (lf 9150548940839411433544) (lf 61029271330891) (lf 61029271330891)) (node (lf 128108474212521) (lf 1108000964973576225) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559497) (lf 3441009) (lf 8781596043866528170054) (lf 114910844559497)) (node (lf 12416639145) (lf 9298239963929923944478) (lf 12416639145) (lf 12416639145)) (node (lf 119861130453186) (lf 141303753916449) (lf 119861130453186) (lf 119861130453186)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251))) (node (node (lf 52228882915343) (lf 6346382602065745772560) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 7896017206044386557996) (lf 1564833) (lf 1564833)) (node (lf 16711885001) (lf 108862456250388) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 8781596013080202592270) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727649128485) (lf 8855419019271705673744) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 9298140893534214635566) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587343) (lf 1157560355171254308) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 7231862351899992031258) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 8781532969282489057306) (lf 1597575)) (node (lf 128104984289417) (lf 7895963151853741735960) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 8855392017465150701620) (lf 128107668906121) (lf 128107668906121)) (node (lf 2105553) (lf 891820487016497220) (lf 2105553) (lf 2105553))) (node (node (lf 13758734493) (lf 3342667) (lf 9076680881059448520742) (lf 13758734493)) (node (lf 12550856885) (lf 9372026939125384740892) (lf 12550856885) (lf 12550856885)) (node (lf 131406606491847) (lf 8855419052257054507084) (lf 131406606491847) (lf 131406606491847)) (node (lf 200119438377004) (lf 891787497707831304) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 100066162573446) (lf 3375485) (lf 100066162573446) (lf 100066162573446)) (node (lf 4094124085) (lf 7822230227550390878248) (lf 4094124085) (lf 4094124085)) (node (lf 1098999269854716114) (lf 1071945231127920648) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641205973) (lf 1107963581577723918) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1315079681447624741) (lf 6420223621556246741008) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 9150512896649229615148) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070875) (lf 882790198017556506) (lf 14967070875) (lf 14967070875)) (node (lf 17114554555) (lf 882795691481792532) (lf 17114554555) (lf 17114554555)))) (node (node (node (lf 1368199) (lf 3227943) (lf 9002956948562189631514) (lf 1368199)) (node (lf 368677) (lf 8043618169236979400728) (lf 368677) (lf 368677)) (node (lf 120410416439435) (lf 9371900852629469298742) (lf 120410416439435) (lf 120410416439435)) (node (lf 15369543845) (lf 909835987185123398) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431691) (lf 3408225) (lf 8781695105466144456742) (lf 113809185431691)) (node (lf 134702591025317) (lf 9297942726354516951070) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 9298276019115222040654) (lf 5436448785) (lf 5436448785)) (node (lf 131407411798191) (lf 9076491713382424199176) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 32437673631771) (lf 954870333855924252) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 8855355982071061905448) (lf 12684992669) (lf 12684992669)) (node (lf 122609976631495) (lf 1157532865903755278) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440377399) (lf 8560027918612425900046) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1026919682631049348) (lf 7600842263873569800208) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172895966150788) (lf 7600896323561772761134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832853205) (lf 1157559254988521498) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227967) (lf 891820483057057812) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 92919001325701) (lf 3359031) (lf 7305793448880598712356) (lf 92919001325701)) (node (lf 97318524477583) (lf 7379409283991684235292) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 7600977402648716738632) (lf 13758980293) (lf 13758980293)) (node (lf 62129453998121) (lf 1157552661139882058) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 3178861) (lf 8560235113882099269700) (lf 1187857)) (node (lf 16577388711) (lf 7822320294045380313118) (lf 16577388711) (lf 16577388711)) (node (lf 63228026200147) (lf 9372081016405773746266) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584161873) (lf 9076545756577952743432) (lf 7584161873) (lf 7584161873))) (node (node (lf 981886983952621706) (lf 1144046259834699888) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 9372026945722454507560) (lf 12819292319) (lf 12819292319)) (node (lf 5973385241) (lf 1157559254183215118) (lf 5973385241) (lf 5973385241)) (node (lf 1144050661371723990) (lf 9076680867865308987406) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1035923583082487942) (lf 7822320286348798918672) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 9150512897748741242926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523604055) (lf 945846087204503585) (lf 8523604055) (lf 8523604055)) (node (lf 2105585) (lf 1098989367538040852) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13624270987) (lf 3293509) (lf 9076707901557701165092) (lf 13624270987)) (node (lf 7583703087) (lf 9297933718055750565916) (lf 7583703087) (lf 7583703087)) (node (lf 52232104501263) (lf 9372026963314640552008) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063176) (lf 1157559260223012968) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 679963) (lf 3539313) (lf 9076897071433748742214) (lf 679963)) (node (lf 12416622745) (lf 7379472340983537303592) (lf 12416622745) (lf 12416622745)) (node (lf 64327135158341) (lf 141296371138568) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306159701) (lf 8560235080896750436360) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613844549658) (lf 7379400270195359711248) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105533) (lf 7527172396562072010796) (lf 2105533) (lf 2105533)) (node (lf 51133398278219) (lf 115454224113684) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775456473) (lf 9003056021156922195982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 89464347826477860678582280) (lf 9298275985030361579536) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 9372026949020989390894) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 761937) (lf 1157532867514368038) (lf 761937) (lf 761937)) (node (lf 3244303) (lf 8560027925209495666714) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 11074084997) (lf 3408159) (lf 7748524308352129875994) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 7527046284777389129752) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560262138234951729288) (lf 9298239976024551850036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892581) (lf 945863679390810145) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453732490) (lf 3490127) (lf 8781541983078813581350) (lf 918828892453732490)) (node (lf 1523894) (lf 7379472335485979164702) (lf 1523894) (lf 1523894)) (node (lf 8781650092566125297862) (lf 9372026965513663807564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 1071931485487005704) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117659959279750) (lf 3506557) (lf 117659959279750) (lf 117659959279750)) (node (lf 4094074925) (lf 8855256902879259574312) (lf 4094074925) (lf 4094074925)) (node (lf 1761367) (lf 1157560353292206088) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 7305604285601620901902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 160532187676709) (lf 8855193839290336739344) (lf 160532187676709) (lf 160532187676709)) (node (lf 112713432342661) (lf 9150548925446248644652) (lf 112713432342661) (lf 112713432342661)) (node (lf 14698504347) (lf 891797397272313882) (lf 14698504347) (lf 14698504347)) (node (lf 139654889947322) (lf 1044925280483049492) (lf 139654889947322) (lf 139654889947322)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 9076843004048964386842) (lf 22541666230281)) (node (lf 12684992677) (lf 8043681219631762702360) (lf 12684992677) (lf 12684992677)) (node (lf 8634058123378647646346) (lf 9372062982216054931510) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638257863) (lf 945864782056669254) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198713999) (lf 3514795) (lf 9076870032243798425638) (lf 113811198713999)) (node (lf 65424767508519) (lf 8855247890182446678046) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027448525) (lf 9372026969911710318676) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 7453223270889304653832) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738724379) (lf 918841536971112478) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 7896134297435675148328) (lf 4228341791) (lf 4228341791)) (node (lf 14430134471) (lf 1157536164438687758) (lf 14430134471) (lf 14430134471)) (node (lf 69826975260759) (lf 7305658328797149446158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1324087980348211239) (lf 6862999522521609830416) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 8855337970971087274030) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832804045) (lf 1157560354500165658) (lf 14832804045) (lf 14832804045)) (node (lf 17114783983) (lf 1071964470836232212) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 110512261177481) (lf 3506491) (lf 9002893903664964468772) (lf 110512261177481)) (node (lf 131404458746023) (lf 8043492070646436053020) (lf 131404458746023) (lf 131404458746023)) (node (lf 990906280989769924) (lf 9298077857433082495048) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1621357445551554600) (lf 1157560357721391178) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072136) (lf 3162479) (lf 8781695121958818873412) (lf 82209907429036952849072136)) (node (lf 8120639543) (lf 9298059819944828796958) (lf 8120639543) (lf 8120639543)) (node (lf 6107619411) (lf 9372081032898448162936) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 8781532959386884407304) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478164982626875818004) (lf 6420151563962208682000) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516153) (lf 7379481350381815316524) (lf 516153) (lf 516153)) (node (lf 103972048106303450790821912) (lf 88521021014036) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1144050110474928310) (lf 9002902898769591320590) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 26940786663461) (lf 9371846788543219826704) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 9150539919346505515054) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523603999) (lf 1044925280483049505) (lf 8523603999) (lf 8523603999)) (node (lf 3318163) (lf 1098993765584617492) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11611119755) (lf 3227975) (lf 9076743930354720194596) (lf 11611119755)) (node (lf 7583703081) (lf 7379508363183486566428) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 8855365009061525962828) (lf 114912858300615) (lf 114912858300615)) (node (lf 9150666052579047833768) (lf 1157560360137310318) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3557007381) (lf 3162487) (lf 9076743951245441122378) (lf 3557007381)) (node (lf 16711622809) (lf 9371720700947792756776) (lf 16711622809) (lf 16711622809)) (node (lf 64327672045637) (lf 738665108095639560) (lf 64327672045637) (lf 64327672045637)) (node (lf 64329148440629) (lf 8781695088973470040072) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8191210140627843104910) (lf 8043483056850111528976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 9150485875051465343020) (lf 1450145) (lf 1450145)) (node (lf 50033349713947) (lf 130852689133588) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 9076897040647423164430) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 92919941079177) (lf 7379400274593406222360) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 9371765743541136310324) (lf 128106595147973) (lf 128106595147973)) (node (lf 1827037) (lf 1157536166049300518) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 7231871359099246788634) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 13221798021) (lf 3178789) (lf 9076689881661633511450) (lf 13221798021)) (node (lf 3959808045) (lf 7379481339386699038744) (lf 3959808045) (lf 3959808045)) (node (lf 50033081294923) (lf 8855337975369133785142) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892547) (lf 1044942876494856260) (lf 1892547) (lf 1892547))) (node (node (lf 25840603766799) (lf 3490133) (lf 8560199068592405823526) (lf 25840603766799)) (node (lf 11363464596172608667668) (lf 9371720695450234617886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8781650092566125265038) (lf 8855392031758801862734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 6125012661583527231496) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10330573028833030774804) (lf 3441023) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 65426781003847) (lf 725164211931660302) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982748852) (lf 8781343811501069385742) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125906229469349) (lf 6862963493724590800912) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 9298239971626505338924) (lf 125908377247941) (lf 125908377247941)) (node (lf 8389369947) (lf 945840589646340122) (lf 8389369947) (lf 8389369947)) (node (lf 8389566557) (lf 882796790993436692) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1188989886728896521) (lf 3162411) (lf 7231871364596804927524) (lf 1188989886728896521)) (node (lf 7449485359) (lf 7896134288639582126104) (lf 7449485359) (lf 7449485359)) (node (lf 5167996997) (lf 9298077849736501100602) (lf 5167996997) (lf 5167996997)) (node (lf 16040911015) (lf 1071965573770756166) (lf 16040911015) (lf 16040911015))) (node (node (lf 113811198697607) (lf 3228003) (lf 8781541999571487998020) (lf 113811198697607)) (node (lf 1515703) (lf 7600896314765679738910) (lf 1515703) (lf 1515703)) (node (lf 14027432137) (lf 9150666042126304673878) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762365821102) (lf 9002749773083725561864) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6107389979) (lf 927848737299611694) (lf 6107389979) (lf 6107389979)) (node (lf 8523341879) (lf 9371873823335123632168) (lf 8523341879) (lf 8523341879)) (node (lf 16577650887) (lf 1157540562485264398) (lf 16577650887) (lf 16577650887)) (node (lf 13798732086666477846614) (lf 8781397854696597929998) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 100617059377319) (lf 7896017190651223769104) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 7600977388355065577518) (lf 127007486189767) (lf 127007486189767)) (node (lf 14832738461) (lf 882795691481792545) (lf 14832738461) (lf 14832738461)) (node (lf 2105473) (lf 945864778902454292) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7379454313395251101828) (lf 3440961) (lf 8560181053094384680996) (lf 7379454313395251101828)) (node (lf 1071953480082833550) (lf 9371657643955939688476) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 44535523139599) (lf 9298086864632337252424) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789388489) (lf 1071972170840522834) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026940559) (lf 3309935) (lf 9076870048736472842308) (lf 14026940559)) (node (lf 3825541145) (lf 8855364983772758523934) (lf 3825541145) (lf 3825541145)) (node (lf 120410953392339) (lf 141300800765985) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731607728) (lf 7748524298456525225992) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14832345243) (lf 7822104113566684741648) (lf 14832345243) (lf 14832345243)) (node (lf 96718788214909369626001440) (lf 9297942734051098345516) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14564384921) (lf 91270269943828) (lf 14564384921) (lf 14564384921)) (node (lf 66528440295513) (lf 8781559984283183562766) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 26940786663433) (lf 8043708236831480463376) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745223) (lf 9298122879135705120814) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967070879) (lf 1157555957124677668) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 1099009158747635732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11611021445) (lf 3424585) (lf 9003083054849314373668) (lf 11611021445)) (node (lf 11879702673) (lf 7822320292945868685340) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 8043735291414593568844) (lf 114912858267791) (lf 114912858267791)) (node (lf 1925323) (lf 6124958618387998687240) (lf 1925323) (lf 1925323))) (node (node (lf 46731190542357) (lf 3375481) (lf 9003083075740035301450) (lf 46731190542357)) (node (lf 12685107355) (lf 7822203205952626606120) (lf 12685107355) (lf 12685107355)) (node (lf 134704738771155) (lf 1157532865501102088) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329169461) (lf 747675606019375118) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270361) (lf 7379409277394614468624) (lf 270361) (lf 270361)) (node (lf 1614019) (lf 7822338316140471222316) (lf 1614019) (lf 1614019)) (node (lf 121510733439179) (lf 738675003700289562) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114833131) (lf 891797393312530452) (lf 17114833131) (lf 17114833131))) (node (node (lf 101716168335497) (lf 7379409281792660979736) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 7896107282434980642868) (lf 128107668906183) (lf 128107668906183)) (node (lf 1826977) (lf 1071947978161569825) (lf 1826977) (lf 1826977)) (node (lf 3375385) (lf 8560036932408750424090) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1138821) (lf 3522841) (lf 7453367395972985421850) (lf 1138821)) (node (lf 101716168319113) (lf 7379454317788934766616) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 9371864822732938641460) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777873) (lf 1157560355305472038) (lf 1777873) (lf 1777873))) (node (node (lf 11611119749) (lf 3195211) (lf 8560172046994641551398) (lf 11611119749)) (node (lf 11879653521) (lf 9371864809538799108124) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 8855401037858544992332) (lf 131406606491851) (lf 131406606491851)) (node (lf 200119438671948) (lf 738665108095533064) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 12282224775) (lf 3506553) (lf 9076843034835289964626) (lf 12282224775)) (node (lf 12819325083) (lf 9371729708147047514152) (lf 12819325083) (lf 12819325083)) (node (lf 134705007206597) (lf 945844441561317384) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 1044913185855012878) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 9297870661063897497616) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245066955) (lf 1157516374034399258) (lf 122610245066955) (lf 122610245066955)) (node (lf 16980336827) (lf 1098962979258581012) (lf 16980336827) (lf 16980336827)))) (node (node (node (lf 1171591) (lf 3326245) (lf 9076707896060143026202) (lf 1171591)) (node (lf 19998916654) (lf 7822230218754297856024) (lf 19998916654) (lf 19998916654)) (node (lf 181425459019851) (lf 9371864823832450269238) (lf 181425459019851) (lf 181425459019851)) (node (lf 15638241445) (lf 1157559257807093828) (lf 15638241445) (lf 15638241445))) (node (node (lf 1216014783430656015) (lf 3539291) (lf 8781596026274342125606) (lf 1216014783430656015)) (node (lf 12685058213) (lf 8043564129339985739806) (lf 12685058213) (lf 12685058213)) (node (lf 5436465169) (lf 9150666037728258162766) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735759) (lf 8559982879317617229832) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 972878685320454280) (lf 981891930814890000) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 8043681228427855724584) (lf 12685058221) (lf 12685058221)) (node (lf 14564384979) (lf 747686058359308302) (lf 14564384979) (lf 14564384979)) (node (lf 2023543) (lf 7305649321597894688782) (lf 2023543) (lf 2023543))) (node (node (lf 1026919682631073957) (lf 9371720687753653223440) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7822338331541218279556) (lf 8043591159733843034158) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8389369933) (lf 1157552657918656538) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204125884) (lf 1071947978161569812) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 110512261111943) (lf 3359023) (lf 8781397866791225835556) (lf 110512261111943)) (node (lf 7449468943) (lf 6420178592157042720796) (lf 7449468943) (lf 7449468943)) (node (lf 114912724082885) (lf 9298140900131284402234) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 945866981079924810) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574581174410) (lf 3211625) (lf 8781560013969997512772) (lf 7600842271574581174410)) (node (lf 1499303) (lf 9297996769550045495326) (lf 1499303) (lf 1499303)) (node (lf 1728595) (lf 9150666044325327929434) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 7748380183268449107976) (lf 7584211025) (lf 7584211025))) (node (node (lf 981871590655615114) (lf 1117004870861127756) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 9150548923247225389096) (lf 12819325103) (lf 12819325103)) (node (lf 5973401625) (lf 1157555955648282638) (lf 5973401625) (lf 5973401625)) (node (lf 136905775308983) (lf 8560172033800502018062) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 127005875364007) (lf 7822257235954015617040) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 7896134300734210031662) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523604059) (lf 891802894830452772) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 945866977925742612) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1269899) (lf 3178821) (lf 8560199067492894195748) (lf 1269899)) (node (lf 3288719405) (lf 7527046286976412385308) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534031) (lf 9371909869724328706120) (lf 52232104534031) (lf 52232104534031)) (node (lf 136905372803273) (lf 1157560358258262098) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850312) (lf 3457393) (lf 9002956972751445442630) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 9372026940224896368670) (lf 12416639129) (lf 12416639129)) (node (lf 1744981) (lf 725157614459142152) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 8781559980984648679432) (lf 7986896979) (lf 7986896979))) (node (node (lf 52231030431771) (lf 6420169578360718196752) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105535) (lf 9371765739143089799212) (lf 2105535) (lf 2105535)) (node (lf 14564270233) (lf 141300532297748) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 9002956941965119864846) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 57727112224777) (lf 9371927853336512643088) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 9371927869829187059758) (lf 57730333745161) (lf 57730333745161)) (node (lf 14966972575) (lf 882796790993436705) (lf 14966972575) (lf 14966972575)) (node (lf 3211529) (lf 7305649328194964455450) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 9002893898167406329882) (lf 1597579)) (node (lf 128105521160329) (lf 9371702677753190219800) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 8043744285419708792884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1712289) (lf 1157533969039278148) (lf 1712289) (lf 1712289))) (node (node (lf 774704907479498884) (lf 3391821) (lf 7453376409769309945894) (lf 774704907479498884)) (node (lf 12483739828) (lf 9372080982320913285148) (lf 12483739828) (lf 12483739828)) (node (lf 122609439662223) (lf 9298140910026889052236) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 909801896485748744) (lf 1957999) (lf 1957999))) (node (node (lf 117658348617862) (lf 3391869) (lf 117658348617862) (lf 117658348617862)) (node (lf 4094124077) (lf 7896017203845363302440) (lf 4094124077) (lf 4094124077)) (node (lf 1098997070630109380) (lf 1157555955245629448) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905641205941) (lf 6051225688587089690638) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1315079681447624741) (lf 6641584550441164013584) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521466949) (lf 9298086849239174463532) (lf 178126521466949) (lf 178126521466949)) (node (lf 14698569931) (lf 1157532866709061658) (lf 14698569931) (lf 14698569931)) (node (lf 15772377275) (lf 891802890870751252) (lf 15772377275) (lf 15772377275)))) (node (node (node (lf 1630343) (lf 3260711) (lf 9076743924857162055706) (lf 1630343)) (node (lf 499757) (lf 7527172385566955733016) (lf 499757) (lf 499757)) (node (lf 8634058124478226456770) (lf 9371909859828724056118) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1099005867796758692) (lf 1157536168196784198) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 96216999387271) (lf 3440993) (lf 9003056034351061729318) (lf 96216999387271)) (node (lf 134702859460773) (lf 9371729702649489375262) (lf 134702859460773) (lf 134702859460773)) (node (lf 7583965257) (lf 9372062995410194464846) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452495) (lf 6125057697579801018376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 50029859676187) (lf 878296495940796446) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9150503887250951602216) (lf 16980091053) (lf 16980091053)) (node (lf 135804653068499) (lf 891801246435426318) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827109511255) (lf 8781388847497343172622) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8043618181331607306286) (lf 1630279) (lf 1630279)) (node (lf 14832853197) (lf 1107970178647597082) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893308969054) (lf 909834881834975252) (lf 14093889002893308969054) (lf 14093889002893308969054)))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 7748515306650433257508) (lf 110512261111941)) (node (lf 131403519221927) (lf 7526983236581629083676) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738507) (lf 7822338331533634011208) (lf 14832738507) (lf 14832738507)) (node (lf 66527500509225) (lf 1071967772794011722) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44531361898505) (lf 3244397) (lf 8781596042767016542276) (lf 44531361898505)) (node (lf 3825655861) (lf 8043681222930297585694) (lf 3825655861) (lf 3825655861)) (node (lf 6107603027) (lf 9298276037806919712880) (lf 6107603027) (lf 6107603027)) (node (lf 7584161841) (lf 7305793433487435923464) (lf 7584161841) (lf 7584161841))) (node (node (lf 33537051025429) (lf 1144052856904466556) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 9298275998224501112872) (lf 17114325175) (lf 17114325175)) (node (lf 8120901705) (lf 1107963581577830414) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371723958) (lf 7748524301755060109326) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1035927981128999046) (lf 8043681215233716191248) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466154191170060422) (lf 9298086850338686091310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376054815) (lf 945846092506480676) (lf 6376054815) (lf 6376054815)) (node (lf 3187075) (lf 1107996566926999572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624369291) (lf 3342661) (lf 8560235096289913225252) (lf 13624369291)) (node (lf 3288703017) (lf 7379481341585722294300) (lf 3288703017) (lf 3288703017)) (node (lf 61028197523471) (lf 9298276015816687157320) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579048063144) (lf 1157560359734657128) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1946361877) (lf 3178869) (lf 8560235117180634153034) (lf 1946361877)) (node (lf 16711622837) (lf 7822194198753371848744) (lf 16711622837) (lf 16711622837)) (node (lf 46734814781461) (lf 693629111620550664) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159669) (lf 8781596009781667708936) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10551960982613844549646) (lf 7526974222785304559632) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515697) (lf 7822320301741961707564) (lf 1515697) (lf 1515697)) (node (lf 51133398212635) (lf 115459526115348) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 9076842997451894620174) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 89464347826477860678565896) (lf 9372080975723843518480) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 9298276001523035996206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 729169) (lf 891803996489564198) (lf 729169) (lf 729169)) (node (lf 3293455) (lf 8781388854094412939290) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 13221568645) (lf 3440927) (lf 8560181047596826542106) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 7822194189957278826520) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443769480) (lf 9372026952319524274228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925349) (lf 945863684692525124) (lf 1925349) (lf 1925349))) (node (node (lf 918828892453683332) (lf 3277139) (lf 9002902911963730853926) (lf 918828892453683332)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 8191291231262545068174) (lf 9298276018015710412876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 1098953083653881864) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 9150404808059149271080) (lf 4094074909) (lf 4094074909)) (node (lf 65426915254355) (lf 88520215658510) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664330421) (lf 7453178238191565750286) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99517413531813) (lf 9371702673355143708688) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 8855419034664868462636) (lf 125908377215173) (lf 125908377215173)) (node (lf 8191345281055680184474) (lf 1157533966220705818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 138554170359994) (lf 1071946878649925652) (lf 138554170359994) (lf 138554170359994)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 9003083049351756234778) (lf 40133852274697)) (node (lf 103365905588388) (lf 9298059816646293913624) (lf 103365905588388) (lf 103365905588388)) (node (lf 8634058124478159274122) (lf 9372080996614564446262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 1157540566243360838) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3539297) (lf 9076897053841562697766) (lf 96217938911371)) (node (lf 65425170161703) (lf 9371765731446508404766) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448521) (lf 9372081013107238862932) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 7748371176069194350600) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3959676955) (lf 927848736225869854) (lf 3959676955) (lf 3959676955)) (node (lf 8523341883) (lf 8855364989270316662824) (lf 8523341883) (lf 8523341883)) (node (lf 16577650899) (lf 945833992576573454) (lf 16577650899) (lf 16577650899)) (node (lf 69826975260727) (lf 7453232281387094294542) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 161631296618535) (lf 7379508356586416799760) (lf 161631296618535) (lf 161631296618535)) (node (lf 179226167279687) (lf 9150485876150976970798) (lf 179226167279687) (lf 179226167279687)) (node (lf 16980353237) (lf 747687700647411745) (lf 16980353237) (lf 16980353237)) (node (lf 17114718431) (lf 1098986069003108372) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 9076680879959936892964) (lf 110512261243017)) (node (lf 131403384938639) (lf 8855148809891132719132) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 9371864833728054919240) (lf 1695823) (lf 1695823)) (node (lf 1621361843598065704) (lf 1044950573076250706) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10035389090458612408328) (lf 3211631) (lf 9003056050843736145988) (lf 10035389090458612408328)) (node (lf 3825639465) (lf 8855355976573503766558) (lf 3825639465) (lf 3825639465)) (node (lf 7718232147) (lf 10805583892) (lf 7718232147) (lf 7718232147)) (node (lf 132506789224625) (lf 9002893888271801679880) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478164998020239958042) (lf 6641512492847125954576) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499769) (lf 7527055302971760164908) (lf 499769) (lf 499769)) (node (lf 14564384981) (lf 90162369667092) (lf 14564384981) (lf 14564384981)) (node (lf 2039929) (lf 9076689875064563744782) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174565) (lf 8043699229632225706000) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 9298113871936450363438) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070935) (lf 1044925284308811812) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 1108000964973576212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13758603403) (lf 3260743) (lf 8781695104366632828964) (lf 13758603403)) (node (lf 7583703057) (lf 9371765730346996776988) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 9150512914241415659596) (lf 131405666967755) (lf 131405666967755)) (node (lf 9150666052578913616040) (lf 1157560360539963508) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5704491029) (lf 3211639) (lf 8781695125257353756746) (lf 5704491029)) (node (lf 1531963) (lf 6641611585233067819048) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 738678858701897736) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 9076870015751124008968) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1318945) (lf 9297861653864642740240) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 9298059827641410191404) (lf 2105521) (lf 2105521)) (node (lf 104575551798932480008470554) (lf 141303216979988) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812229816) (lf 738675003700232212) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104447402149) (lf 8043483061248158040088) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 8043618184630142189620) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827033) (lf 945847192018108454) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 7305658335394219212826) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 9597689991) (lf 3195173) (lf 7748542322750639390746) (lf 9597689991)) (node (lf 163831125229612) (lf 7527055291976643887128) (lf 163831125229612) (lf 163831125229612)) (node (lf 1486237360290627659) (lf 9150485880549023481910) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925315) (lf 1157552660737228868) (lf 1925315) (lf 1925315))) (node (node (lf 43432789811215) (lf 3424599) (lf 8781559997477323096102) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 6641611579735509680158) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092016033906830) (lf 8855401038958056620110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541343790) (lf 7231817306008113594376) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10330573028833030774792) (lf 3473791) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107741) (lf 7527172394363048755240) (lf 8389107741) (lf 8389107741)) (node (lf 65427317907527) (lf 693632416597884942) (lf 65427317907527) (lf 65427317907527)) (node (lf 1135043461982617780) (lf 9002704740385986658318) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 125905424130181) (lf 7379472327789397770256) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289221) (lf 9372026947921477763116) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241869853) (lf 945844442769276954) (lf 6241869853) (lf 6241869853)) (node (lf 8389566525) (lf 891803990382395412) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1188989886728962057) (lf 3195179) (lf 7305658340891777351716) (lf 1188989886728962057)) (node (lf 4228243495) (lf 9298086838244058185752) (lf 4228243495) (lf 4228243495)) (node (lf 6241755211) (lf 8043708259921224646714) (lf 6241755211) (lf 6241755211)) (node (lf 16577781959) (lf 1157555959406379078) (lf 16577781959) (lf 16577781959))) (node (node (lf 113811198828687) (lf 3260771) (lf 9002902928456405270596) (lf 113811198828687)) (node (lf 16577405111) (lf 7822257243650597011486) (lf 16577405111) (lf 16577405111)) (node (lf 16174948557) (lf 9298239994716249522262) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762097385646) (lf 9076536749378697986056) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 102815008792731) (lf 1144021519950659638) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 7896161319033439420456) (lf 4228243487) (lf 4228243487)) (node (lf 9076798002144061571270) (lf 1044913185855119374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086666477846582) (lf 9002758783581515202574) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 96218610196615) (lf 9371756716550672252944) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 7822338317239982850094) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980353181) (lf 882795697723179044) (lf 16980353181) (lf 16980353181)) (node (lf 1056895) (lf 1044943972181000212) (lf 1056895) (lf 1056895)))) (node (node (node (lf 7379454317793297612932) (lf 3473729) (lf 8781541981979301953572) (lf 7379454317793297612932)) (node (lf 1071961176731410574) (lf 6420223628153316507676) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 52232104534087) (lf 9371873840927309676616) (lf 52232104534087) (lf 52232104534087)) (node (lf 132506789388457) (lf 1071972168693039186) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 97316511015049) (lf 3342703) (lf 9076897070334237114436) (lf 97316511015049)) (node (lf 8120639529) (lf 9298086841542593069086) (lf 8120639529) (lf 8120639529)) (node (lf 981902380739748034) (lf 141302814277665) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9445818464106941382832) (lf 8781541966586139164680) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990895282853224602) (lf 7895891089861657165840) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 9371729710346070769708) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 141298384551956) (lf 14564368585) (lf 14564368585)) (node (lf 66528440295481) (lf 9002920913168100835342) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 31338833174537) (lf 8855364976076177129488) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259986953) (lf 9371909855430677545006) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038159) (lf 1098968476816801825) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 1108016358136594452) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13758505093) (lf 3457353) (lf 9076897052742051069988) (lf 13758505093)) (node (lf 16174686383) (lf 8043681221830785957916) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 8855392030659290234956) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389533773) (lf 7305550239107557474312) (lf 8389533773) (lf 8389533773))) (node (node (lf 46732801155093) (lf 3408249) (lf 9076870052035007725642) (lf 46732801155093)) (node (lf 1548475) (lf 7895990182247599030312) (lf 1548475) (lf 1548475)) (node (lf 121510330785989) (lf 891801246032773128) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724936103172250681428) (lf 882783596853755918) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 270353) (lf 7600770206279531741200) (lf 270353) (lf 270353)) (node (lf 1630403) (lf 8043699245025388494892) (lf 1630403) (lf 1630403)) (node (lf 14832853203) (lf 738678859909857306) (lf 14832853203) (lf 14832853203)) (node (lf 17114833115) (lf 909811792090447892) (lf 17114833115) (lf 17114833115))) (node (node (lf 128105521160359) (lf 7895918115857467949080) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 9371846808334429126708) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810649) (lf 1071947981584711718) (lf 1810649) (lf 1810649)) (node (lf 3408153) (lf 8781397861293667696666) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1597573) (lf 3375389) (lf 7748515301152875118618) (lf 1597573)) (node (lf 128105521160357) (lf 7600815246673852039192) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 8855364995867386429492) (lf 128106595131529) (lf 128106595131529)) (node (lf 2105561) (lf 891820483057057825) (lf 2105561) (lf 2105561))) (node (node (lf 13758603397) (lf 3244363) (lf 8781532975879558823974) (lf 13758603397)) (node (lf 16174686377) (lf 9298140883638609985564) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 9150548943038434689100) (lf 122609439694991) (lf 122609439694991)) (node (lf 200119438671916) (lf 747672307484491784) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 14429905055) (lf 3187075) (lf 9003083080138081812562) (lf 14429905055)) (node (lf 1532059) (lf 7379508369780556333096) (lf 1532059) (lf 1532059)) (node (lf 9003002018649834406084) (lf 1044923633363648520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 1071934784021889038) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 9371657637358869921808) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 7896134299634698403884) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070931) (lf 882790193923629082) (lf 14967070931) (lf 14967070931)) (node (lf 17114685659) (lf 1107970178647539732) (lf 17114685659) (lf 17114685659)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 8560235090792355086362) (lf 11208351879)) (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 7896134305132256542774) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443547845) (lf 1107993271278157892) (lf 16443547845) (lf 16443547845))) (node (node (lf 1216014783430770703) (lf 3318163) (lf 9002956955159259398182) (lf 1216014783430770703)) (node (lf 16443220149) (lf 8855220868584682405918) (lf 16443220149) (lf 16443220149)) (node (lf 5436448841) (lf 9298239990318203011150) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735727) (lf 8781343808202534502408) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9298059825442386935848) (lf 12685058205) (lf 12685058205)) (node (lf 135804250415303) (lf 1157516373229092878) (lf 135804250415303) (lf 135804250415303)) (node (lf 69827109511283) (lf 7453223274187839537166) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1026915284316102788) (lf 6641611572038928285712) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412634141899923931268) (lf 7896026214343152943150) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241755165) (lf 1071945232335880218) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 1098969576328445972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92918464454789) (lf 3391797) (lf 9002758795676143108132) (lf 92918464454789)) (node (lf 61026049777679) (lf 6641539521041959993372) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027432139) (lf 9371927876426256826426) (lf 14027432139) (lf 14027432139)) (node (lf 66528037642313) (lf 1157540566511796298) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574581174406) (lf 3309929) (lf 9002920942854914785348) (lf 7600842271574581174406)) (node (lf 16577388711) (lf 9371783745845017919518) (lf 16577388711) (lf 16577388711)) (node (lf 50033618231379) (lf 9298239996915272777818) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210993) (lf 8560036922513145774088) (lf 7584210993) (lf 7584210993))) (node (node (lf 981886983952629915) (lf 1144026468625399884) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 9150666016837537234984) (lf 12819325087) (lf 12819325087)) (node (lf 5973385289) (lf 1098956382188871694) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 8781532962685419290638) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819750800968704134) (lf 8043618164838932889616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8486466157489772093634) (lf 8043708253324154880046) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6376087583) (lf 1157533966891794468) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 1044946171204288532) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1663115) (lf 3195205) (lf 8781559996377811468324) (lf 1663115)) (node (lf 3288719401) (lf 7822194192156302082076) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556239) (lf 9150666034429723279432) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905372803241) (lf 1071984265468428392) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 221205) (lf 3482023) (lf 9076743949046417866822) (lf 221205)) (node (lf 16711622839) (lf 9372080983420424912926) (lf 16711622839) (lf 16711622839)) (node (lf 48933972369477) (lf 1157503178686709768) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 9002920909869565952008) (lf 2007157) (lf 2007157))) (node (node (lf 10551816850933027127310) (lf 6641530507245635469328) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548465) (lf 7527109346167288709164) (lf 1548465) (lf 1548465)) (node (lf 16711884953) (lf 111061479538708) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 9076743918260092289038) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57728185999369) (lf 9298239956233342550032) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485877828) (lf 9150666020136072118318) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 778273) (lf 882796797234806822) (lf 778273) (lf 778273)) (node (lf 3293449) (lf 7453223280784909303834) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 106661890015364) (lf 3490077) (lf 9076680874462378754074) (lf 106661890015364)) (node (lf 6789194545579406164104) (lf 6641602569237720039448) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7969930299079227113608) (lf 8855419039062914973748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445732885817342951584) (lf 909834887673495620) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918820095555354756) (lf 3359055) (lf 7748524314949199642662) (lf 918820095555354756)) (node (lf 1491124) (lf 6420223629252828135454) (lf 1491124) (lf 1491124)) (node (lf 131405532684431) (lf 9150666036628746534988) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 945830694041583624) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117659959279768) (lf 3416479) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124061) (lf 9371756729744811786280) (lf 4094124061) (lf 4094124061)) (node (lf 1098999269653364932) (lf 1098953083653988360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641074869) (lf 6125012664882062114830) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 160531650773029) (lf 7379454313390888255504) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747322053) (lf 9371873825534146887724) (lf 117111747322053) (lf 117111747322053)) (node (lf 120410684874907) (lf 891797393312587802) (lf 120410684874907) (lf 120410684874907)) (node (lf 139654890078426) (lf 909817289648668692) (lf 139654890078426) (lf 139654890078426)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 8781695098869074690074) (lf 13356032135)) (node (lf 4094009381) (lf 7822320290746845429784) (lf 4094009381) (lf 4094009381)) (node (lf 8043708269824413548682) (lf 9150666024534118629430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040927463) (lf 945864778902454305) (lf 16040927463) (lf 16040927463))) (node (node (lf 113809185431687) (lf 3473761) (lf 9076843010646034153510) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 7379508364282998194206) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436416017) (lf 9372081009808703979598) (lf 5436416017) (lf 5436416017)) (node (lf 140203773452463) (lf 7231862342004387381256) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3959660571) (lf 878297595452440606) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 9298077839840896450600) (lf 16980091037) (lf 16980091037)) (node (lf 14967038163) (lf 1157533965415399438) (lf 14967038163) (lf 14967038163)) (node (lf 69827109511223) (lf 9002749776382260445198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 30239724216359) (lf 7895990169053459496976) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 7600959373956556062766) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353243) (lf 1107974029354909722) (lf 16980353243) (lf 16980353243)) (node (lf 14093889002893308837950) (lf 945863679390810132) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 8560172045895129923620) (lf 92919001391241)) (node (lf 131403519221903) (lf 7600770212876601507868) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432133) (lf 8855355999663247949896) (lf 14027432133) (lf 14027432133)) (node (lf 1621361844068098120) (lf 1157555959674814538) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 10035244966473436872712) (lf 3309933) (lf 9002956971651933814852) (lf 10035244966473436872712)) (node (lf 3825655849) (lf 8855337962174994251806) (lf 3825655849) (lf 3825655849)) (node (lf 7718215763) (lf 9372063014101892137072) (lf 7718215763) (lf 7718215763)) (node (lf 111225898279995991730552880) (lf 7453367386077380771848) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 51129237069845) (lf 6198790635077291409424) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 9372062974519473537064) (lf 12819226783) (lf 12819226783)) (node (lf 5973286937) (lf 1107963582316724238) (lf 5973286937) (lf 5973286937)) (node (lf 1144050661371592886) (lf 8560181040999756775438) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1035927981531652230) (lf 9150485859658302554128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466157489704943750) (lf 9371873826633658515502) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523604047) (lf 945846090358997028) (lf 8523604047) (lf 8523604047)) (node (lf 3219847) (lf 1044950569250865172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11611021451) (lf 3162439) (lf 8781596025174830497828) (lf 11611021451)) (node (lf 3288702993) (lf 7600842270470639566876) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 9372062992111659581512) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855486620552901755048) (lf 1099009161767583854) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3556974613) (lf 3277173) (lf 8781596046065551425610) (lf 3556974613)) (node (lf 12416524441) (lf 8855211866882985787432) (lf 12416524441) (lf 12416524441)) (node (lf 64327135158293) (lf 725164211529007112) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 9002956938666584981512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579279) (lf 7600761199080276983824) (lf 10671579279) (lf 10671579279)) (node (lf 1515681) (lf 7896107278036934131756) (lf 1515681) (lf 1515681)) (node (lf 52232909905995) (lf 141301337702420) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905641238745) (lf 9003083042754686468110) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97318121824421) (lf 5829873772398985314328) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 9372062977818008420398) (lf 114912455614661) (lf 114912455614661)) (node (lf 729121) (lf 1157533967026012198) (lf 729121) (lf 729121)) (node (lf 3375377) (lf 9002749782979330211866) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1351813) (lf 3490079) (lf 8781541976481743814682) (lf 1351813)) (node (lf 8560118009301034123400) (lf 7895981166252251250712) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443753096) (lf 9372080995515052818484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876163) (lf 945863682545041476) (lf 1876163) (lf 1876163))) (node (node (lf 918828892453732484) (lf 3293523) (lf 9076689888258703278118) (lf 918828892453732484)) (node (lf 64325524299813) (lf 8043555122140730982430) (lf 64325524299813) (lf 64325524299813)) (node (lf 8781587041621250719886) (lf 9372062994310682837068) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740367253582) (lf 1107960283042840584) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 48929945329673) (lf 3383707) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 9371765736944066543656) (lf 8389107765) (lf 8389107765)) (node (lf 65426915254343) (lf 141296773791758) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 7748326143371455447054) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125905692598437) (lf 6420241635954756255760) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 9298140892434703007788) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241869909) (lf 909815645750247450) (lf 6241869909) (lf 6241869909)) (node (lf 139653681987770) (lf 1098968476816801812) (lf 139653681987770) (lf 139653681987770)))) (node (node (node (lf 40134926016521) (lf 3506473) (lf 9076870025646728658970) (lf 40134926016521)) (node (lf 1433647) (lf 9371846792941266337816) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8043681238323460374586) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1044943976006484038) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198697611) (lf 3162467) (lf 7748524331441874059332) (lf 113811198697611)) (node (lf 1396149973103861798) (lf 7379535385880762466334) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948559) (lf 9150566962934502342742) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 8560027915313891016712) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6107160603) (lf 1080971123556745246) (lf 6107160603) (lf 6107160603)) (node (lf 4228309039) (lf 9150512894450206359592) (lf 4228309039) (lf 4228309039)) (node (lf 135804653068487) (lf 945844441963970574) (lf 135804653068487) (lf 135804653068487)) (node (lf 65428660084791) (lf 7748380186566983991310) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 161631833489447) (lf 7527082309176361648144) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167328839) (lf 9298059828740921819182) (lf 179226167328839) (lf 179226167328839)) (node (lf 14832803997) (lf 747687708901818404) (lf 14832803997) (lf 14832803997)) (node (lf 17114718399) (lf 1107993268392067092) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 6198790635083801870468) (lf 3375425) (lf 7453376408669798318116) (lf 6198790635083801870468)) (node (lf 855780697969049742) (lf 9150296715071022415900) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523139655) (lf 8855365006862502707272) (lf 44535523139655) (lf 44535523139655)) (node (lf 128108608430249) (lf 1157552661676752978) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731956873) (lf 3244399) (lf 9076843027138708570180) (lf 9731956873)) (node (lf 3825639449) (lf 9298077834343338311710) (lf 3825639449) (lf 3825639449)) (node (lf 7718264915) (lf 88521021857818) (lf 7718264915) (lf 7718264915)) (node (lf 1153054011731804368) (lf 9076680864566774104072) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10478164998020239958036) (lf 6862873421732043227152) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 499761) (lf 7600842279266732589100) (lf 499761) (lf 499761)) (node (lf 14564384969) (lf 90170758299668) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393833) (lf 7748542316153569624078) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 22542605918217) (lf 9298077826646756917264) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 8855401021365870575662) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070927) (lf 1157552658589745188) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 1071984262045827092) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13758734475) (lf 3293511) (lf 9003056033251550101540) (lf 13758734475)) (node (lf 11879702701) (lf 8043618171436002656284) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 9298086866831360507980) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958123) (lf 639585915219591176) (lf 1958123) (lf 1958123))) (node (node (lf 5704687637) (lf 3252619) (lf 9003056054142271029322) (lf 5704687637)) (node (lf 4094124059) (lf 7379481348182792060968) (lf 4094124059) (lf 4094124059)) (node (lf 102762974726248130400518164) (lf 738665114336788488) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867061) (lf 693632409685622798) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 270367) (lf 6346391609265000529936) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 9371846803936382615596) (lf 2105505) (lf 2105505)) (node (lf 12765570287955625000986) (lf 141303619682324) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 9445854497302006923448) (lf 747682203089190932) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97318121824393) (lf 6420178589958019465240) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035271) (lf 7527172400960118521908) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827025) (lf 1157540564095877158) (lf 1827025) (lf 1827025)) (node (lf 3490065) (lf 7453232287984164061210) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1122439) (lf 3227941) (lf 8560199061995336056858) (lf 1122439)) (node (lf 163831125229612) (lf 7600842268271616311320) (lf 163831125229612) (lf 163831125229612)) (node (lf 181424653697099) (lf 9371846809433940754486) (lf 181424653697099) (lf 181424653697099)) (node (lf 128658297356482) (lf 1071964474259128388) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 43433863553039) (lf 3211609) (lf 9002920926362240368678) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 6862972508620426952734) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465229) (lf 9150548944137946316878) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740299874350) (lf 7305604282303086018568) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84628054252200188107194376) (lf 3506559) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 7600959370658021179432) (lf 12685107381) (lf 12685107381)) (node (lf 12618104422856315822162) (lf 1157509776159227918) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1117027413064843444) (lf 9076491716680959082510) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 125906229502117) (lf 7822194185559232315408) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 9298276000423524368428) (lf 125907840311429) (lf 125907840311429)) (node (lf 6241820749) (lf 945840592800858138) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025498824769596) (lf 909818389160312852) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 92918464454791) (lf 3244331) (lf 7453232293481722200100) (lf 92918464454791)) (node (lf 3154436111) (lf 9372026936926361485336) (lf 3154436111) (lf 3154436111)) (node (lf 5436448837) (lf 8043735281518988918842) (lf 5436448837) (lf 5436448837)) (node (lf 16577781927) (lf 1157559257941311558) (lf 16577781927) (lf 16577781927))) (node (node (lf 6420178585566483398790) (lf 3309923) (lf 9076689904751377694788) (lf 6420178585566483398790)) (node (lf 12819292327) (lf 8043618172535514284062) (lf 12819292327) (lf 12819292327)) (node (lf 16174948553) (lf 9298276023513268551766) (lf 16174948553) (lf 16174948553)) (node (lf 9372022478413690945710) (lf 7231871349203642138632) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120409073901723) (lf 981891933633462330) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 8855392010868080934952) (lf 8523341871) (lf 8523341871)) (node (lf 1777753) (lf 1044923633766301710) (lf 1777753) (lf 1777753)) (node (lf 13798705064518622036022) (lf 9076545759876487626766) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 127005338443943) (lf 9371765723749927010320) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 8855355985369596788782) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826911) (lf 882795695575695396) (lf 1826911) (lf 1826911)) (node (lf 1056893) (lf 1071965570347876372) (lf 1056893) (lf 1056893)))) (node (node (node (lf 7379454317793767399558) (lf 3506497) (lf 9002902910864219226148) (lf 7379454317793767399558)) (node (lf 8781505959783715618958) (lf 7379454319987958022172) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556295) (lf 9371900862525073948744) (lf 61028197556295) (lf 61028197556295)) (node (lf 136904835899593) (lf 1157555960211685458) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456905) (lf 3375473) (lf 7748542346939895201862) (lf 11879456905)) (node (lf 8120639513) (lf 9298140884738121613342) (lf 8120639513) (lf 8120639513)) (node (lf 117661972979906) (lf 141303216980001) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153054011328954544) (lf 9002902895471056437256) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 1302559) (lf 9371630615761105649680) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 7379508371979579588652) (lf 1564857) (lf 1564857)) (node (lf 16711885013) (lf 107762944606228) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077785) (lf 9076707889463073259534) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57728185999399) (lf 7896161305839299887120) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 8855419035764380090414) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114587351) (lf 1098968477689872420) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 1108019656671526932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11611119761) (lf 3490121) (lf 7305793449980110340134) (lf 11611119761)) (node (lf 11879686313) (lf 9150485866255372320796) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9150539935839179931724) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389533741) (lf 7748272096877392019464) (lf 8389533741) (lf 8389533741))) (node (node (lf 46732801187861) (lf 3424633) (lf 9076897073632771997770) (lf 46732801187861)) (node (lf 12685107355) (lf 8855220874082240544808) (lf 12685107355) (lf 12685107355)) (node (lf 134705007206611) (lf 1157533965012746248) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936103172250681396) (lf 891790796242714638) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1319071) (lf 7822131135164449013776) (lf 1319071) (lf 1319071)) (node (lf 1663171) (lf 8855355984270085161004) (lf 1663171) (lf 1663171)) (node (lf 121510733439131) (lf 1157515274522755098) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114833083) (lf 945840589646282772) (lf 17114833083) (lf 17114833083))) (node (node (lf 128104447402121) (lf 8043492068447412797464) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 7822338320538517733428) (lf 128106595147913) (lf 128106595147913)) (node (lf 1810641) (lf 1071947979437228070) (lf 1810641) (lf 1810641)) (node (lf 3424537) (lf 9002758790178584969242) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1138823) (lf 3391773) (lf 8560172040397571784730) (lf 1138823)) (node (lf 128104447385737) (lf 7822176175558769311768) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 9298086853637220974644) (lf 128107132035209) (lf 128107132035209)) (node (lf 1777825) (lf 891820489163980868) (lf 1777825) (lf 1777825))) (node (node (lf 13758734469) (lf 3293515) (lf 9002893904764476096550) (lf 13758734469)) (node (lf 16174686353) (lf 9371927859933582409756) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 9298122895628379537484) (lf 131405532717199) (lf 131405532717199)) (node (lf 200118633070636) (lf 882780298318872584) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 14429905031) (lf 3219847) (lf 14429905031) (lf 14429905031)) (node (lf 1548349) (lf 7600869298665473605672) (lf 1548349) (lf 1548349)) (node (lf 990910679573217476) (lf 1157552656710696968) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 139104933028021) (lf 1098956382188765198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29140078370853) (lf 6346436645261274316816) (lf 29140078370853) (lf 29140078370853)) (node (lf 178125984563269) (lf 8855364991469339918380) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967070923) (lf 882794047985975322) (lf 14967070923) (lf 14967070923)) (node (lf 17114685627) (lf 747687700647411732) (lf 17114685627) (lf 17114685627)))) (node (node (node (lf 13355835527) (lf 3211559) (lf 8781596019677272358938) (lf 13355835527)) (node (lf 401453) (lf 7379535382582227583000) (lf 401453) (lf 401453)) (node (lf 129207314784459) (lf 9150512902146787754038) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443547813) (lf 1157560357318737988) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 3375457) (lf 9076743931454231822374) (lf 87420906365067)) (node (lf 16443154597) (lf 9150368773764572102686) (lf 16443154597) (lf 16443154597)) (node (lf 7583965261) (lf 9372026966613175435342) (lf 7583965261) (lf 7583965261)) (node (lf 132507191861423) (lf 9002704737087451774984) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 2080612379) (lf 878288799225069596) (lf 2080612379) (lf 2080612379)) (node (lf 16980091061) (lf 9371846801737359360040) (lf 16980091061) (lf 16980091061)) (node (lf 14564384967) (lf 882794047180668942) (lf 14564384967) (lf 14564384967)) (node (lf 66528440377431) (lf 7748371179367729233934) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1026919682362613892) (lf 7379481334988652527632) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8412670170696942895236) (lf 9150404811357684154414) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389369885) (lf 1157555956453589018) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 1107976775717404692) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 110510650499205) (lf 3424565) (lf 9076545771971115532324) (lf 110510650499205)) (node (lf 91277957943850287122137102) (lf 6862900449926877265948) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793849541) (lf 9372026955618059157562) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642281) (lf 1044946175029739594) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7600842271574514024582) (lf 3342697) (lf 9076707919149887209540) (lf 7600842271574514024582)) (node (lf 2023607) (lf 7600959365160463040542) (lf 2023607) (lf 2023607)) (node (lf 5839167571) (lf 9372026973210245202010) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 8781397851398063046664) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 981886983818403978) (lf 1117009268907638868) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 9298239969427482083368) (lf 12819292335) (lf 12819292335)) (node (lf 8120901717) (lf 1098966829294845966) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 9002893891570336563214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1035927981531660455) (lf 7600959357463881646096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7896134315035445444742) (lf 8855364992568851546158) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6376054863) (lf 1157536165915082788) (lf 6376054863) (lf 6376054863)) (node (lf 2105593) (lf 1071967769371164692) (lf 2105593) (lf 2105593)))) (node (node (node (lf 10403045515) (lf 3227973) (lf 9002920925262728740900) (lf 10403045515)) (node (lf 3288719377) (lf 8855211860285916020764) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330887) (lf 9298239987019668127816) (lf 61029271330887) (lf 61029271330887)) (node (lf 136904835670185) (lf 1157555961688080488) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 679957) (lf 3506545) (lf 8781695123058330501190) (lf 679957)) (node (lf 12416622761) (lf 6420241649148895789096) (lf 12416622761) (lf 12416622761)) (node (lf 51132995625029) (lf 88519813005320) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 9076707886164538376200) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10551960966121102983182) (lf 6862891436130552741904) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1548449) (lf 8043618180232095678508) (lf 1548449) (lf 1548449)) (node (lf 1794139) (lf 141300800765972) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 8781695092272004923406) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 89462576903014139050622984) (lf 9372026932528314974224) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99135164195684672269221896) (lf 9298239972726016966702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761945) (lf 882796795087323174) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 7748371185964799000602) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1122437) (lf 3359007) (lf 7453376403172240179226) (lf 1122437)) (node (lf 8560118009301034123428) (lf 7379472332187444281368) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8560226109437932765320) (lf 9150666023434607001652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2900082) (lf 1157536168062566468) (lf 2900082) (lf 2900082))) (node (node (lf 918828891648376964) (lf 3457359) (lf 8560181054193896308774) (lf 918828891648376964)) (node (lf 1523892) (lf 7379454321087469649950) (lf 1523892) (lf 1523892)) (node (lf 131406606491791) (lf 9298239989218691383372) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574767) (lf 1044909887320129544) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117659959230598) (lf 3473789) (lf 117659959230598) (lf 117659959230598)) (node (lf 8389107771) (lf 7379517376979811090472) (lf 8389107771) (lf 8389107771)) (node (lf 1098999269854716100) (lf 1157559253780561928) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139104664461525) (lf 7231817309306648477710) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 160532187643941) (lf 7895963147455695224848) (lf 160532187643941) (lf 160532187643941)) (node (lf 125907840344261) (lf 8855392013067104190508) (lf 125907840344261) (lf 125907840344261)) (node (lf 14698569883) (lf 891801247240732698) (lf 14698569883) (lf 14698569883)) (node (lf 139654890078394) (lf 945846087204503572) (lf 139654890078394) (lf 139654890078394)))) (node (node (node (lf 1122313) (lf 3326247) (lf 9003056027753991962650) (lf 1122313)) (node (lf 11879686309) (lf 7896107267041817853976) (lf 11879686309) (lf 11879686309)) (node (lf 8634004080183119200394) (lf 9372026953419035902006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 945864784204152902) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124972175) (lf 3490145) (lf 9003083055948826001446) (lf 113810124972175)) (node (lf 1499191) (lf 8043591150937750011934) (lf 1499191) (lf 1499191)) (node (lf 7583965201) (lf 9298239993616737894484) (lf 7583965201) (lf 7583965201)) (node (lf 131407143362735) (lf 7305649318299359805448) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 6107144219) (lf 878304192522305566) (lf 6107144219) (lf 6107144219)) (node (lf 4228341807) (lf 9371864816135868874792) (lf 4228341807) (lf 4228341807)) (node (lf 135804116164807) (lf 909815644944941070) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440148023) (lf 7231871352502177021966) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1324087980348211239) (lf 8043564121643404345360) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 7822320302841473335342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832853149) (lf 1107970179386490906) (lf 14832853149) (lf 14832853149)) (node (lf 14093889002892771967038) (lf 1044942872669356052) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 110511187435657) (lf 3440955) (lf 8781532974780047196196) (lf 110511187435657)) (node (lf 105015105872015) (lf 7822131141761518780444) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738501) (lf 9150503904843137646664) (lf 14832738501) (lf 14832738501)) (node (lf 1621361844068098088) (lf 1157559258209747018) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 10035389090458612408334) (lf 3342701) (lf 9076743947946906239044) (lf 10035389090458612408334)) (node (lf 3825655833) (lf 9150485867354883948574) (lf 3825655833) (lf 3825655833)) (node (lf 63228026216531) (lf 9372081028500401651824) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074417) (lf 7748515291257270468616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478020867438799962132) (lf 6346364587667236257808) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516157) (lf 9372080988917983051816) (lf 516157) (lf 516157)) (node (lf 8120901657) (lf 1157560353694859278) (lf 8120901657) (lf 8120901657)) (node (lf 1117028512710705334) (lf 8781541969884674048014) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1384489) (lf 9298059812248247402512) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8855392014166615818286) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 1157540563961659428) (lf 6375989279) (lf 6375989279)) (node (lf 3252619) (lf 1071972167417741332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13758505099) (lf 3211591) (lf 9002956954059747770404) (lf 13758505099)) (node (lf 3288670225) (lf 8855220867485170778140) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 9372081006510169096264) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150634525732254580904) (lf 1157559260625666158) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5704458261) (lf 3342709) (lf 9002956974950468698186) (lf 5704458261)) (node (lf 16711622825) (lf 9150359772062875484200) (lf 16711622825) (lf 16711622825)) (node (lf 64327403610181) (lf 1157509775756574728) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415221) (lf 9076743914961557405704) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095695) (lf 7822122127965194256400) (lf 12819095695) (lf 12819095695)) (node (lf 2105529) (lf 8855337969871575646252) (lf 2105529) (lf 2105529)) (node (lf 52232909840411) (lf 141302814277652) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812360920) (lf 9076870019049658892302) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 101716168335525) (lf 6346382606463792283672) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125765) (lf 9372080992216517935150) (lf 119310502125765) (lf 119310502125765)) (node (lf 106390194915959185433296928) (lf 909818394999078950) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 9076536759274302636058) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1613957) (lf 3522847) (lf 9002902905366661087258) (lf 1613957)) (node (lf 8560118009301034107016) (lf 9371720692151699734552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1663051) (lf 8043618185729653817398) (lf 1663051) (lf 1663051)) (node (lf 1925351) (lf 1157540566109143108) (lf 1925351) (lf 1925351))) (node (node (lf 1171471) (lf 3391829) (lf 7748542329347709157414) (lf 1171471)) (node (lf 64324987297813) (lf 9150359766565317345310) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092566125297806) (lf 9372081008709192351820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648386740367253550) (lf 6051225685288554807304) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 48932092846089) (lf 3408255) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094009373) (lf 7379535391378320605224) (lf 4094009373) (lf 4094009373)) (node (lf 65427317907539) (lf 693632410155433998) (lf 65427317907539) (lf 65427317907539)) (node (lf 1135043461982748884) (lf 8559982882616152113166) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 99517145063557) (lf 6641602564839673528336) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907571875973) (lf 9150666019036560490540) (lf 125907571875973) (lf 125907571875973)) (node (lf 6241869901) (lf 1157536165243994138) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 1107975676205760532) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 9076897047244492931098) (lf 40134926082057)) (node (lf 3288719399) (lf 9371864807339775852568) (lf 3288719399) (lf 3288719399)) (node (lf 5436448843) (lf 8855355991966666555450) (lf 5436448843) (lf 5436448843)) (node (lf 16040911047) (lf 1157552660871446598) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124955783) (lf 3195235) (lf 8560181070686570725444) (lf 113810124955783)) (node (lf 12416639143) (lf 7527109338470707314718) (lf 12416639143) (lf 12416639143)) (node (lf 14027448465) (lf 9298140915524447191126) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 8781388844198808289288) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738740763) (lf 954870334661230632) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 9298086847040151207976) (lf 4228309023) (lf 4228309023)) (node (lf 14967038151) (lf 945833995731091470) (lf 14967038151) (lf 14967038151)) (node (lf 69826975031351) (lf 8560036925811680657422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 161631833538599) (lf 7822230214356251344912) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393167559) (lf 9371846805035894243374) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353229) (lf 1157516374705487908) (lf 16980353229) (lf 16980353229)) (node (lf 9445881518900173848766) (lf 909835981346619412) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7748524313849688014884) (lf 7379382255801213173892)) (node (lf 1071961176731410598) (lf 9297870667660967264284) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028331806795) (lf 9150512912042392404040) (lf 61028331806795) (lf 61028331806795)) (node (lf 136905372803301) (lf 1071972167417741345) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456911) (lf 3285391) (lf 9003083072441500418116) (lf 11879456911)) (node (lf 8120639541) (lf 8043708244528061857822) (lf 8120639541) (lf 8120639541)) (node (lf 12470512453668972429395) (lf 141300398063649) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153054011731804336) (lf 7453376393276635529224) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12684861595) (lf 7379382255796850196496) (lf 12684861595) (lf 12684861595)) (node (lf 466993) (lf 8855220876281263800364) (lf 466993) (lf 466993)) (node (lf 16711885015) (lf 141298250317844) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393817) (lf 8560199055398266290190) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 57727112241189) (lf 9371864802941729341456) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 9150548926545760272430) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587355) (lf 1071946882073083940) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 1099005860212703252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10537279621) (lf 3342663) (lf 9076843009546522525732) (lf 10537279621)) (node (lf 11879702697) (lf 9371783744745506291740) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 9371873843126332932172) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 6051171642093026263048) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004497941) (lf 3277175) (lf 9076843030437243453514) (lf 29139004497941)) (node (lf 1414164371881811994) (lf 7600842277067709333544) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 119311307530437) (lf 882794046778015752) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528305913909) (lf 738668406630416398) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 270365) (lf 6862900443329807499280) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 7600977387255553949740) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 12765570287955624935450) (lf 141303753916436) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 9445854496202495295672) (lf 882790193923571732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128104984289447) (lf 6862900447727854010392) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455614601) (lf 7822320306140008218676) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105567) (lf 1157552658723962918) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 7748380193164053757978) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 11208302727) (lf 3260709) (lf 8781559990880253329434) (lf 11208302727)) (node (lf 19998818348) (lf 7379508360984463310872) (lf 19998818348) (lf 19998818348)) (node (lf 1486237360290627659) (lf 8855355989767643299894) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16443580645) (lf 1157555959272161348) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863667727) (lf 3359067) (lf 9076707902657212792870) (lf 43433863667727)) (node (lf 12416622757) (lf 7379481342685233922078) (lf 12416622757) (lf 12416622757)) (node (lf 5436465225) (lf 9298122896727891165262) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 7453178234893030866952) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393353) (lf 3539327) (lf 12416393353) (lf 12416393353)) (node (lf 12685107373) (lf 7822320299542938452008) (lf 12685107373) (lf 12685107373)) (node (lf 119311441748167) (lf 738678859104550926) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 6125057700878335901710) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 125906229436549) (lf 7895981161854204739600) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 9372080991117006307372) (lf 125908377182341) (lf 125908377182341)) (node (lf 8389369941) (lf 1157540563290570778) (lf 8389369941) (lf 8389369941)) (node (lf 16980549853) (lf 945847186716147732) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 110510650499207) (lf 3309867) (lf 7748380198661611896868) (lf 110510650499207)) (node (lf 7449468967) (lf 9372080980121890029592) (lf 7449468967) (lf 7449468967)) (node (lf 6241755205) (lf 8855419042361449857082) (lf 6241755205) (lf 6241755205)) (node (lf 15503777959) (lf 1157560357452955718) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600770206283894702214) (lf 3342691) (lf 7748542345840383574084) (lf 7600770206283894702214)) (node (lf 1564855) (lf 8855274911780210950174) (lf 1564855) (lf 1564855)) (node (lf 14027399313) (lf 9372062999808240975958) (lf 14027399313) (lf 14027399313)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 120409073868939) (lf 1080973874818842696) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 5973401685) (lf 1157552657113350158) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086116386258998) (lf 7305793436785970806798) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 127005875314855) (lf 7527109330774125920272) (lf 127005875314855) (lf 127005875314855)) (node (lf 118210990497927) (lf 9298077843139431333934) (lf 118210990497927) (lf 118210990497927)) (node (lf 6376087639) (lf 1157532867380150308) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 1098987168514752532) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7379454317793767399556) (lf 3522881) (lf 9076689887159191650340) (lf 7379454317793767399556)) (node (lf 1071961176664227982) (lf 6641602571436743295004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 43435743043599) (lf 8855401035659521736776) (lf 43435743043599) (lf 43435743043599)) (node (lf 136904835899561) (lf 1157559258746617938) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14026940553) (lf 3408241) (lf 8560235114981610897478) (lf 14026940553)) (node (lf 12416639157) (lf 9371927861033094037534) (lf 12416639157) (lf 12416639157)) (node (lf 119860996235458) (lf 141303619682337) (lf 119860996235458) (lf 119860996235458)) (node (lf 7986913395) (lf 7748542312855034740744) (lf 7986913395) (lf 7986913395))) (node (node (lf 34636696870927) (lf 5829873768000938803216) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564849) (lf 7822230229749414133804) (lf 1564849) (lf 1564849)) (node (lf 14564368537) (lf 141300398063636) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950943288) (lf 8560235084195285319694) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 57727112241161) (lf 9371900831738748370960) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 9150566940944269787182) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967038111) (lf 1157559255659610148) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 6125057707475405668378) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13758603409) (lf 3539273) (lf 7453367402570055188518) (lf 13758603409)) (node (lf 11879686289) (lf 8855355975473992138780) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 9298113888429124780108) (lf 131405532717255) (lf 131405532717255)) (node (lf 7583932461) (lf 8559928836122088685576) (lf 7583932461) (lf 7583932461))) (node (node (lf 14429708441) (lf 3449251) (lf 8781695129655400267858) (lf 14429708441)) (node (lf 12819325083) (lf 9150368779262130241576) (lf 12819325083) (lf 12819325083)) (node (lf 134704470319301) (lf 909815644542287880) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272185396) (lf 909805195020632078) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1319069) (lf 8043492064049366286352) (lf 1319069) (lf 1319069)) (node (lf 1728707) (lf 9150503889449974857772) (lf 1728707) (lf 1728707)) (node (lf 14832853195) (lf 747682203089248282) (lf 14832853195) (lf 14832853195)) (node (lf 16980467931) (lf 1044919782924828692) (lf 16980467931) (lf 16980467931))) (node (node (lf 97318121808009) (lf 8855148807692109463576) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 8855355988668131672116) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105565) (lf 1157555957258895398) (lf 2105565) (lf 2105565)) (node (lf 3473689) (lf 9076545766473557393434) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p43694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c2580cbd105e6159c58051298e6e2fb2893c2c70e99443e3978caa960344a43088b0122da06ac1b1837304ae449c31d862f221d444e3738ca4a21f08fc889883f0fa2221c8b0910f1c6e454c71e51619c9e39248a9c6c122c1449e3088b0122da06ac1b1837304ae18448a9863122a60dfc11f911322c6449c41f87d1110e10842118465087232d4711918d1a91454e8a9823f2226449c41f845d226545b63e387c5054e1c628adc8bd2267463c2114b018c2206ac1b1837304ae08fc889883d0f9e22e489991270c5e464c5805133a22620fc3e88887047e0da41b9823303560d8c12b842116b31f243e2915b16b12f8e45c8cb497a30d8c0d5837304ae0bcc1bf85670c1217fc30e913317a2188c310845122da46541b4837304661f243e28be31b8d466621c8421232f45ec1c35195a2262f4c8c8c83f231f2294443516d86d20dcc11987c90f8a36fc5f1c23f17c52f460d5836306e6095c2b39159231e08fc889883d107e1f3c3e888b9110e464c5e991910c4a2f448b651939b8e075c72451919b7e075c70d518f8ace189c314823f222620f441f87cf0fa222e44438bd11c9e388c5e9c43908412f463e387c50f8632d45e88beb0c1e458c374874909b22f4a5e8c7c70f86463c30791630dda1d2426c8bd0a31f1b9c30751618f921f1c3e29160a313221c30787d111792c060d5836306e6095c3e487c506de0da4119820f047e2bf4580867d15cd45b66ef81d71cd145063e68827036144ce1bf861d1c9a0bcc2b387c70f8645040d587c706e60dbc1b48e712266108421c8e1f0c52189431082331bb2083c7378e6704521d540eb8aeea26739c444288870f9e1f4445c883f196a451c3138e6e883f1f143e18679083e44cc3c85167a2ca0a42899d1330ace06ac1b1837304ae186c30b861322ce22dc45c87cd0f9e209c41e8885084210e48c4823f047a45ac8b68e1f1a86463600b918b80c2009c0065189a2b6087a8c3c45d230b108c8c1c3b5230344e4441517f887245f6210838b22f722048b7c90510c5459e89985ff0bee164c2b381ab06c60dcc12b861b0c2e184c3e387c522ce45ac8b784211102220c3e587cd10c6209c8b691791ce232d4737871709c613fc1c58e1ea2f31f1c3e1852f0e9145b60d5836306e6095c3e487c70c1217dc248916d047a350c0da81cf0cd6399c0ef91779a1645d600d917380c245c606a80c0a2df1f1c3e184350872387c00b83a909b213fc3a48e6f196a39c28b6cba322bd45ae1578290a2cf159c8b38290a2d3073c0d95167847e457c3e6882722cb0abc0db515f9076220c10f842122b71f243e2867f0d022f9a899c5ff0bee164c0d5836306e6095c30b86130f8e1f0c726823f2266449c8a0c5330e91449e8938e50a26722dc45c87cd0f9e209c41e821f044a08a46e380150522069415781cf0361449e3e487c70f8a18242ff837306d232d472787170e3213fc22882a71b8e08cc5f1c22916a62d665ac867b16ad107e33c86170c261f1c3e287c305e61e2c20f874b17c639347289113107220f43e587cf103222e465a8e4f0e320a4c1538cb71b8d2f8e30982f306c6185c3e187c7083e1d2c89981ab06e6095c3e4914122b608fc8899159107620f441f81cf0f9a1f3c3e8866b11a622e44438be3224e457c8b1c7c90f8e1f147398e6b0d8245863078be50dce2f9a8afccb51cd244b43608e3d22bb117434c515b81ca35ca8acc23f2226455e41d91558f9a209c0d951539c7a32d471f4be38f921f0c5ee8be30d1a108a8a8c061229f008c00651418c260bcc3e3841f0f8a1c6415391410f9e20f48a3514d801e186c8a5c0612293006c0065147a22608841148dd8a28b003c8a1c0610019450640e86130f8a1f1c38c82930e2e185c3e1874b228232dc6f051419172219c40e860f0dc632dc2718dcf09fe36fc89fc439071544ce3e387c51b6244d41118839107a1f2c3e78819117232d46d4871905260a9c6be8cb78452064265ac6df0c1d107e1b1828905e606ac1b982570c3618242fb841f196e44cc270912d020a041c2488cb4a27b183c1da913b916e44e6483886ea26f20f41105135847e369a899c23f223144c6307911d044544be47a883ca24f15c489151199b4e39342b88e5c996f0abc17991190445302e45c860e97471f3441381b6883f184c3e287c70e3206ac1b1837304ae186c30485f7083e124460584e1020a041c65b8ba3178a38f4727845d1cdd32de2fb8609092206ac1b1837304ae32d611f823d1a8601840634c0b858e17dc304849103560d8c1b982570c0a14ec8919127181638f47378e7308ba08fc28c8bc2981706ac1b1837304ae1f1c3e28ba3047e39c471d8519181632d437a8cb6883f184c3e287c70e320b1c20f912d8c362f8629884e0883f107c8938e44883f06ac1b1837304ae1f243e287c3224644b47379113047e20fc5ee8be117c61f4433d868d110e107a896c6e10f921f1430788b90f9e20f44428221084244ae33f8681198944a645c87cf107a444a5d1c7c70f8a2e8a893ce4d1c9e449688986e1223d448e72f8e631cba1b7c890d113223f183c88ec83d17bf23d445c4ba397be2f8437a8ba2a237444c88cc1b7222f20ec88ac907104d444e11f8222a22308fc0db510f88ba108a886ce5d047e37d2885c4ab04e2192436651098c121814883c3b70815) (q (ReplayFast.packedGroup 6 0x1b341ac88e311ca216a8f4c7bd0f821a128f3c5ef113e245445351e58c4e1872446c9151119478e41c88c9920a23228f0d1910841475e3e588c90d0547563e487c50f8632b43478ca4a3631f145ac8bbea21b00743e6c00f0019107e0d587c90f8a1f0c1b98363083e19d43c6878f0ace0bcc88686b30d6a114c11a8255017602e424684870f9921d68d883b08fa3229443a47cd844620ec41f87cd0fa2209c4378887084638ac1da81b7237b14441578110a21b107c33a87c50f861e3c17986110c6a18b48868db11b4646f40e781df03ae33bc6be801122da06946d48225196a44de45c87cf8f9e44da8dec41f0c6a44346d891d50cea1f143e1878d0f9246f46cb858b1b3e14648f0883b0f9a209c43781b323ae0ed28f0c41f221a19d43e287c3237a365c3c782f30f92477c68e84870d7208d411151df847a088a8dec41f221a18d46d886750f8a1f0c3c7861105e61e342b387c923be088c11082350d72114c2118229110a35f43e7916d117232d46d4510d883e18d488691bca3bf1f243e1883b107e1f343e88827110e06cc21191d7846a114c35c51bd81ca35da886c41f0cea1f143e1878d0bfe17dc886859323aa18b4308878f05e6159c3e487c7237a475c35c8235044620ec41e87cd0f9e209c43788b9036e06cc8ef91e10c923334399860ea3c3475420f86750f8a1f0c3c782f30f92475c35c8235044620ec3e6886f104e06dc41e87cf11720ecc39a860ea3bf1cbc32583b2a3bb06cc0c791dba2c220928ecc0612329475e88685f7083e18dc304849308a619d43e287c30f1a159c3c782f30c2218b48ea85ff0b2646f430c81ab06e60dbc8eb87cf107a221411091d9044a005403081a5001a006c10a51d98442108c1148dc6a3af21c445c83b1076a0f4c1ed851109ba32d48eb883f0fa2221c2118e4f09fe383a8ebc22123ae45b427f82291b7d475e65a8d0f1c46008c0099142a37b1f243e18e49237a088c11082350d72114c2118229110a37543e7916d117232d473451bd8f8e1f1441e883f0f9e1f4445c8887084232d421c8e6922c6386a886c0e9237921063e487c722191f4e3e98840a37b107c33a87c50f861e342c591bca3ab107c33a87c50f861e3c31b862d1c6e18d471f861105e61e342b391d5044620ec41e87cd0f9e209c45c81b3196a075c71e916d1b89475631b86351c7e18443e487c3046a08f435c8d2d08a6121c7158423110a221c3e787d1117220fc65a82211c7a45b41148dc4a3a7108c8e8d1910445473e8c083b0a39b1f4c41751cb905e0ed48e4c7d310ed1f9e48387e6a38f14c40158110a38b00440d251c388be2d4a8e0c7c90f8e19a433583cf039e0ec40d991b190ea2294416515b879e0f4c1ed8e271a22004c1d2514780260032892c37f07a60f6c7138bcf1a21448e3e487c70c92192c616510d8c92192c65c4bcf802645225a9d15b0c1d2c0647a8884883f1f143e1841f0f1a107c3e287c3160246c489291470f1e2d4c6d380e91cb9208e3e9882296a70bcc5a981ab221a0d8c1b982570f920dbc5e7861f0c4e39541078dcf0d82075c57e4bcf83564434111883b0f9a209c3e387c3224645943a54b5383560d8c1b9825705e617fc2fb85930f9218148e0850516a6188c11f80e91b52362c6d184e90d822f3a89ac0e91af92d4e0d5836306e6095c5a986e10c1e03a445c91351afa1f3c114883d04392d4e1b48373046608fc5ac8b530452377a5a9c7c90f862d4c5ad51c18c3e189c074836906e608cc1b781ab041e1f246be91c11b452d4e5ab868d16a610945aa5147a36217fc2fb8b010b260df420f861ca24b107c2ff85f71602164c892837d23621872892c41f160217fc2fb859306fa46c48e187c50f861e3c17986210c4a451c73491251ccd451e179862906d20dcc11981ab06c6095c31291c51cde1b8488f9146a38b18841b78373035618a410787c90f8e1b0411f8be515fa2d643258bbd071e2ec28e1c1ab0f920dcc1b783691cba187431486211b9e083c1198e552383075c11486c115d946c658091b1237946fe1be801708920ea28decd9f01ca35b28d8c41f0f8a1f0c3c786110bfe17dc58085930f8e18141ba836923621c5c8b6815b2376141a8dbd1b7043946ee1b9836900ca005c2248233012546e611491b7832246d68b08838a36703a46d351b1a3621b840748da8a3630bcc30788b90f9e20f40749135044546be00e800ca35b229444a51ab8c1e22ec449c8d7112546a61f88668a34f08fc10f51a58c1e468e4138907116d46860eb818ea33f09140db519d9ce2117471f519b87a60ec28cac01700192c0620f87c50f861e3c2c58b00a31b03ec6ba516389fe1c5a8b0c905103145568c48420a2a72f7c4424bd1807e038a580c2f306fe159c0d586090c0a0dcc1b4836304ae2f443088b011c9a454c8aa8225046608848b68015107a20fc73787cf0fa222e44438cb50842108c738843908a618ec3178e1f1c760e9422f841322ea350a8afc061018145562ff837506d24554110883f0fa2221c210843916b2387c11e80171a8601840ad8092a2ab17fc1ba83690452376400a81a5039e056c04980611a8608f48aa915ea2a7393430881ab0c1217fc1b9836f086a108444288870f9e1f4445c883f0442088c112823d1a8611440309147002e00348b681a5003639bc10a8cb50c5e) (ReplayFast.packedGroup 6 0x940714c1d801e00345f8819300da01625f8c37306d208ca339c7c90f8e39a46ef82070ce319cc308867094e733f467c83d31a0d28963b283eb120221ee472887a937b0054006493b8032004c10b43bf86e60dbc107821500224522020c7c90f8a1f0c6198c2f17e21f0c3e48c2f0f8a30cc94787c30f8e30c40208a2505ba05e41df8c1d0a961f24617893b010226f41399293253d24ee3e18041144a0efc60e8033010226f2020c7c30f9230bc3e28c3314e619ec6118c29008224ec30285ff0a1e49bc00b92a298531f0c3e48c2f0f8a2fc46194b63840e069258ac19304652ace937800c94e71f0c3e48c2f0f8a30cc3e38c31077e3074322867b184619f45b186e50a9624ec302837506de02040448075137a29cc55982dd144a443409140418f861f2461787c718620efc60e86450f8a30cc49d8c290de6010400b8b1497e319f45b14b15874e48343128e6880831f143e18c330f8e30c461487c9185e0efc60e8645127618242ff836f0cf6308c22880650cfa2d8c0408087011226f4539928705b60b7416b8b15144a2fc400680410052492a1dfc7c30f9230bc3e28c33077e4a3a8fec7c70f8a189438b4c2ba3b2038a44bc5070e4314c408743bf8f861f2461783bf162a1c8401787c5186618141ba836f0cfa4a0c5b143bf8e4200bc3e187c718621f2461787c5186624ec30486050bfe0dbc33e928116c602044de889708a210542068065010e02243218a73077e2acc37a8bf123fa492a1dfc7c30f8e30c449d854118560efc0064ab38f8a1f0c619831b0b4e1f2461784af04e605ec3e38c310f720dd455952878f8a1f0c619831b0b4e1f2461784af04e605ec3e38c310f720dd4379854715671d9447d88fd0faa1f5c40387f11156054c06785ef024a058404b92451565225e3e187c9185e1f14619867d16c64a04390802f0f8e30c43dc860506ea0dbc1c0838d18521bcc2a3859f251a190c3b288fb0faa225c27a8123144a03e4943528d8f8a1f0c61983910f9230bc390802f0cfa2d8c49d86090c0a0dcc1b78413042a00b495147218f861f1c61887c9185e1f1461986090c0a0dcc1b7928d0c86191c58a9295082a085c33e867b0c522d8c6118193071a2fc439086f51a1d4a563e187c9185e1f1c618928d0c8e2c5402889bd00a6289494b9295254d4aa6035800ca54f1f0c3e48c2f095e1f1c618854f254b05e4950c0d325271fc43eb92918ffa046a946c7c30f8e30c43e48c2f0f8a30cc49d86090bfe19f433d8b6318464a04950929108a2019404089bd02f64a342a78a25221a4a4a940c7c30f8e30c4302837506de0b7494b9280a54701d400652a18f861f1c6188c290f8a30cc37992a11a0e343c30f8716a5431f0c3e38c311852151c3e28c330de61ee43b288fd0fae1fc43e48c2f0cf6308c33e8b63252a4a7e04089bd251705ec945529d87664a6e1c49299a2de21b294bc2db05ba2c540298a24a52b09c41398b1500a226f2949c60506ea0dbc09152918f861f2461787c518660e34947c67b18454a363e187c718621f2461787c518661ee430285ff0a1e1b943b288fd0cfa19ec3eb8b6318461fc404089bd04e64a2e25780d2a5131fec08c5287811229ca485c90d12154a1688f8220a50702044de80312503048c512527fa4fa0e2a3e5c7cb1032064293ec86b1046064293dd1db036949e64108869914a21a293bc7dd100549d62758d74a4e70e3438b527180ce453a6bbcd770eaa35ba431c60f10c61aee48288b48d731aec30b86b8a4df18141ba836f003a048a936c305052149ae313916ca4d3019c0a452678c6a1aca932c3050281498e31b9248a4c305b40a1525f8f8e1f0c31a8748a4bb018c006525b8c12181400b800f08291f8648287e0a4b31f143e1878d0b1e107a8e4c82f23920eca92bc37306c600b40138254a4ab0dcc1b1802900460952929c53124914946033800ca49f0a5c0c84d739ae6039c72e524d8f861784306524b84fa064c106524986f60f3291dc4b9247548962fb87c32449491e259800d244e0de4206524586c617dc0b8524380c6023a920c7bb0b2a48fe2f787ad1226229a91cc17f0b5e48e291ec4dd0b2548ee1c6840ca473175430652298ab614226abc379096617546ab92290c1a10942ad83a88dbb1f2425e86dca46f06ec10652358bee17e41bb52338f921b726abc5a90b560ea26aacd571aaa0dda42bc85706b14476307911d043d48c63608698a45312cc914860c958f08c41bb4a9f958e027404d8a9e958f2b1c04c8baca45f083410b8633039948b61bc83a6a43348641ac522b8326085a914c3ef0925489e1bd83bb0019489624984990cee1ad2911c063011548863ee88b2a43f1f5c47e5203a406053a90ec90d112d22be3ed88af0bdd486e2f98492a4332154489c9151225485e4868844a42b08540168412a4270a741ac8845121a215a908c5610ee9483e6df8dbb06ed483631083a6a4170c04904c2bd0521199e3338776a40f055414e8809108f23fc42352058c521142901c80d06b21f6c42e52019ab2356c1bb51ff8f6a1ad28fec02d001947e633a91f8a32310748c88220a3f70af41bb51a38c1e468c0d951f98c6e18728fbc6350c3947d605288290fd323d43f451f38c5218728f8c7b10c6a1d42425c915109547be33a861ca3db18dc3189072a3d72434403485b8f82))) (q (ReplayFast.packedGroup 6 0x463460947f380c2018c20f8d248fb3188433440cd819a008c304837506e6007407140cd803a0332233c7c90f86182491286b8819b03343e187c913ce211451e860906e60dbc01587d918d200cc25680230fe6329c10a8a73037607049128466994f1f243e387c306e60dbc31686690c26188c91b86b48fe7339467e87c90f8618242fb84991a1611ac65347d980461f24066802b0c0a182420692150caa0dcc1b18cc708ce2d249124467819a1f0c3e489e70f8e33344228a3d0a9e05e43e28ccf0f72329c9488be90d7202741338d431a5a033c233845d0fe634c43ec8449115a0a6c2d185eea5230dcc1b18b4983760952066c7c30f92279c0038001108a28f40bc8b49006209bc00e928925221f5c3f880d3019a128c04b8ca7244e331a948c0310f861f1c3e48ccd05ba153c0bc9290a5c305e408e80d311331ff447f87f08fb71f6c44c52dd8c4619a2663c7c30f9218241b9837501c6279c30285f7094612b42548ca718d20a6c24984490819211693792d50f921f0c4a487c70f8a0dd41b98363001a01840318065108a49145448ae325ae4b6496d804125ba04ac0948cc7188e0a2420f878b05861c6412a8d250c222fa435a92df848637fa96ec7c50f861f24667831b0b4e05dc3dc8153101a1f6c488879ca5b70cdc3e187c70f92333416887c5199e0c6c2d387b9083e1e7415a8909122a212296cc7c50f861f24667831b0b4e0dd49228ae30f8e33343dc8da91a92057c20f879d1c02242416187df0082212416882b4a5af1f0c3e48375248a2b8c3e28ccf0f8e333430285ff0dca1bcc37a8cb11826142496b811105860a24623841f0252360a96bc7c30f920dd49228ae30c1217dc26c8531198e124c0958ca71a3a365c22f8d92a5ab18141ba836f001e048a422c5ff06ea0da442252d392064b464588800a59f0f4c71385191c2d4b3670f823f1bd14b2e68783d51c454a9e32492a6a5931f243e1863904a61ad2963ce371c92117473352c585921d2a961c31b02a94a3e16b876494e74a3c5398e0b07b6386a958c669008619aa955c7c90f864aac32292b0a5571f243e192ab18d148ae1b9836f24552cbe3238b2ea5831f643f947dd8fba228a407c915101d4afe29884dca57b0474403815491e7241c47952bb855e1cfa95cc1f1255d4ade3e387c325654ad60319244a56714e43a4529580da0032947ca7307c24a3a941c7c90f8a1f0c9419295199d49e6032800c8313062493c8388a563192c5a452af8c4e069a943cb4f0c8a4a1a956ce2708723942955c647164d4a9e01a8d06a53f1f143e187c719a21f2466786090c0a105463786450066341a94bc5ef0eca487c45552958cfe2e7a941c7c90f864a0a947c3d51c6d4a263e487c70ce21f0c6668a3d169231a43259287806e341a941c67b0d022e6a90bc7c90f8e1824302837306de083420686330cd1463637a918c984718241ba837306de00f4611820ca29300a400651378e4e183a64ac405074932461c58c77a4f2063a601c7c90f8e18cc0fe866a97831f743fb4b2f8062341a14dc29b17e24a3a4ebc36f042e083c00f87cc85371f0c3e28c970f923244941926b053525161d7829da276183a14dc29d033a08943e387c3192a00544a287c5192e275c3738c0318ee0a6c5e091ef06e60d8c12b825b004a450a14dc7c70f8632543e48c9105362cbc3238235226e19d47338243047e34fc6fb8025039144de3e189450c3931de3e287c30c2e314e3c7860f05e644da601c7c30f8e32543e28c9713ae1bcc640829d033a1f2414d866b0c2e18c4316879b0f860d8c940837304ae2f043e487c7053619c464a8c91165e191c13882db0c0a17fc1ba836f0a1e14242028123146e05e460186911bfe08ec250885a98071f0c4a286090bee31dc24880650b1610c24ebc29d033a1f1c3e18c950f92324414d8b2f0c8e39a4940866b0c5a452214ec7c70f8632543e48c9105362cbc32380150f8a325c60181a70dea189c3118e68853706143e187c7192a1f1464b87c919221ee414e8c530a96191433e8b830326300c37a831505ae1d9414d88fa8fab1f1c3e28718853b1f0c3e28c970f92324494387c30faa014c51b805113ae1f1c64a87c5192e1bd414e47d5802a1f0c4a287c7192a1f1464b86090bfe0dd41b983690faa1bd460181931506056c031808f001a30a601180e2950718241ba8373012a024c03080e28fab00540c287c70f8632543e28c970c1218141ba837306de1f544eb80e300c2485c54180930b4e0c6c0c98c0305ae481c07b8c28a40f05dc90352178f861f1464b87c9192201f494147d5802a17fc1ba836901921f540c98095011e2116031815a8fab1f0c302837506de300c614829d8f8e1f0c64a82d70f8a325c18a8015030a17fc1ba83690a9e0a7407b8a8302b6018c90b829b8faa211414d52178f8e1f0c64a82d7128a1ee447d87650c864854006429d8f8e1f0c64a854f05ae1f1464b831502f6061414e88450faa4a223fdc29d242e1fea90ac6090c0a0dcc1b7804324294a4e0168214a51f1f0c3e48c910f8a4a0c64b5287a50e300a946c9010ec94a1e0c992838cfa2e0a940c6230f921f1c31981f30cd5492e2a08764a2a7183c8a9841ca29339bc3e1837306c6095c700823f178130ce1c38c31a4f20632403c807121a1fea617c7d911c530a60918a369847) (q (ReplayFast.packedGroup 6 0x1f143e183750ebe0da42ff835702b6018c4a58c1da4b60032597c75f06d217fc1ba835702b6018c3e287c312961f323afc01d0f861f149378a3f0f8e334403c83750c1218141b98c1d18de48542098b4f004e2cbc07189ea86af0d5c3af4c29965e2d3a1abc01d06ad1d7e3e187c506ae49bc51f8001000e0dd4304860506e61d7c60e8c6f082649cc01380e3011930763e187c524de28fc3af83810f8e334416e86e500f21ee41ba860906e628940198c2913d51d7e3e287c306ea18243028373082a4a7c63789eb14e6009c07143578f861f148b18c150f8e33444a5807906ea1824302837306de0d5c3af8123082a28fc637929f0c8a27ac68380e3006e01845a78217032e00323afc7c30f8a2a2c0bb87c719a201e4017875f05ba153c60e86450c8e31bc5a7805113d609cc615c4af254130763e287c30f8e33443af854f05ba00bc95e8a8a8ebf00bc1ab87c50f862a2c0bb86e50f8e334403c87b90c12181451f8c1d0816013c02989eb169e09cc257864705b6034c3af87f50a6222c46608903249530763e187c506ae458c60a894b0c1217fc60e9283192e1144032910c8ebf1f143e186050bfe141c6678cb286af1f0c3e28a8b02ee1b943e38cd100f21ee41c0875f18de12ac322854b185600bc51283eb06ae0b6c16e8879169e28fc47f804d0fe2034c4f54c2b80f21f143e187c719a219144a583750c1218141b9836f0246341c51f8033185627aa3afc7c30f8a458c60a8a8b0f8e33444a5807906ea18141b7875f024628fc00b9273150648ac5a78b2f252a27aa939c0430f8e1f14939475f8f8a1f0c3e38cd10ebe0b6c16e8b4f00a628fa3afc02f0f8a1f0c3e38cd100f21d7c51f854f257e191c5a7805113d609cc257817725414afe3e287c30f8e33443af8a3f0a9e00bc95ec1770dca4ad63dc8765120622c4400811a8ebf0fcc01787df02ee1b943e287c30f8e334403c87b9009e014c4f58b4f04e612bc3238e551c6e4ad43af88fd11fe1fc406952b58f8a1f0c30285f70e46146429d8cc0944b12ac322854b1449458e02187c70f8a0a4c38c40438f8a1f0c313804317e22e7a021c7c30f8a010c38a8c150c4e187c8b186250f8e33444a583750c1218142ff837306de0da495f92bd02b6018c0068021003e102c10792b4a57f1f143e187c719a21824302837306de085c20a92b5969e4aac95a52bd8c4e187c8b182250c4a18242ff928908a2019404587c50f862a2c0218715182a1f1c6688079257a31bc3228dd51ade061c07b8b4f009a28fa95ec6270c3e1f143e187c719a201e40288043169e1c543238c15256b061c6ea52898f8a1f0c03c92878cfe325a8b1c7c50f861f1c668807906e60dbc92d92d5001e31bc51f8217250d010e31387c50f8e187c31287c319a201e4304860517e22e7c021840b18de1914609404380861f143e1894b257d010e30f86250f8a1f0c3e38cd100f2182430285ff0a0e32cc66786450c8e31bc5a7841500a601440178a3f13d6010c025827300f212bc3e287c30f8e334416e854712960dd42ff836925c203e45458d77a4ba056a667cd6f1c3613ac72a4ccd805e4b82658c61f188f18bc30e4c4580f21f143e186090c0a0dcc1b7821708262d3c9538c6e982708a46ea4be98a62042a53bc6250f8e1f1453b871697c30dec00983f307491f7e31287de973705e416e854f02324b4c3b2480d91622032543c7c90f8e18c43354a77873600324f3c9e7150e29dc09b8a5893cf279c562812b18892a266d386c11b4528f61bd8be093cf04c40948ade9293189430e4859835a37da3f9c4d90a0d0e9e31483a684c714cc89340cd80d2003203cc7c30f920da42ff837500f203344a487f310b20034031815b15121b941318ae325b60b0c020485980f21f0c3e480cd1292216400687c30f9217fc1ba836900c2018c0ad92d91511216603c87c30f9203343e28ccf12921f1c66686050bfe0dd41b486f31962143c00691d900c601940ad92d7151121266bb8d7490671f1c3e1863d2589079e0f387ff11ca20ca422c17925791ff63e387c30e951f7e3e387c522c51f5e1ac811b10b21c8647f87fc856b18241ba83730162038a03cc7c30f8e1f246668845147a005400b87210dca0b742a787b906e6003c1b79289042e190c3b288fd0fae216447c87df1092187c3ea826315c61fcc0d5807900820cdc15a47218f8a1f0c3e48ccf0f8e333430285ff06de0da46094263998e03343e187c91292003400b8015108a28f43e28ccf0f8e333430285ff06de0da460992b524d61b9406687c30f8e1f246668845147a0b742a787c50f7218142ff837306de003c00b9289042e190c30f87650e2e485c47e85070fae216439080798fe61f0c3e387c9199a211451e82dd02f21f1466787b9051206e46238be9061e0cbc1ac826704c6279c03c8b9aa513005c00788450f921f1c30486052512496c20686310c3e19aa95ad26b198e033442287c90f8625243e387c506e60dbc38c861f001a003c92d8217251148de9658e3ca31b21641ac4cc786ea018495a47f3819a1f243e18949198e00343e487c306ea0dcc1b1806100c61fcc12a924517d22b8c04c89e700de01b4941829a998f1f0c3e48845147a1f1466787c7199a182430285ff06e60dbc1b48015001e005c106928924b61034318866b0c3e304e28782ad1962) (ReplayFast.packedGroup 6 0x2fbc6568d0b0d5e19aa138c54f095e09cc0bd86450066034c1f587f710c221fa0f4c7c30f8a0dd41b78605024628fc02186090bfe10342878c6f196600cc07c8ce88107010c3e287c30c12181400b8015081a11a491b8c6e80e700fc3e287c3129601cc006808501064a245cf40738f861f1403c807100e64a1c5cf411b8f8a1f0c4a583750bfe0da46bb404d8f8a1f0c3e38cd100f200bc02686450c8e31bc5a7827100a6014451f89eb02f20b742a78c2a8157010c3e287c306de0da454580f901ee32cc60a838d055a064c04a404f80861f143e187c719a220cc424404d809a09c408d8405009e1f0c3e2835713d605ec01780ab11621fd406940ab8f861f141ab89eb009a046c202804f04e200bc3e38cd100f21ee441a88e70d9a1a2c05581ab03fa2d3c16d81e886af013401f87c50f86252c023835725124a545cf43578f8a1f0c4a5875e80ff03e42d08844809f00bc02187c50f861f1c66880790c0a17fc2f585e9095e129c4f58c9700a2013c040807f169e28fc5cf8a8b05b60c5c42280f906ad046e026827100f21f143e187b90c1218142fb8d3f081638dc401811b0d9a12842538cad192e1124249411b809a010c7348271005e1f143e187c719a20dbc1b488e311d223944308837023628fc0298b4f05b607ac0c283bb9ade0ab414b8c1482371ffc66d87c50f861f1c66882dd0a9e046a138c0790f8a1f0c1388273169e01444f5404d805e010c3e287c30f8e334403c87b918de12ac2a583bb147e172c7348d3f1c6e35bc40083eb10fa22c447388030d9a442c1398b4f009a27aa401c7c50f8618242fb868b08d61264656480180861f143e186050bfe0e0427983568b971f0c3e283bb147e1f1c6688c6f0a9601e425580430f921ee41b783690ce207f4103804d055a27ac60a827305ae02ac345862d0d9a19a4471862111ca11a494640ab8c1217dc1b9836301550eee3e287c30f8e3344637854b00f212ac01787c90f7205e416e811b1002200c4588861120621fc3b283eb07020eec338820708d3010c3e287c30f8e334430285ff06de0da4156850f182a1bdc65943bb8f8a1f0c3e38cd10f720b74637854b005e05e408d88011162240c3b1872300f212ac401886110fe0fa4459894b06ea18242fb83631a7e0eec2f785cb08d22b946568171092601ac88645cb9a7e1f143e186090c0a17dc2e785cb0b8a05846568cc11992368c249858d0a750eee03c87c50f8631bc255802f0f8e33442a5817905ba046c401886110fe0fac1c087b9100222c44818765008618142ff84f106ad00fe00e803e86af143c65940ab893209741dd403f805601e43e287c30f8e334401f8c6f0c8a18242fb80ab1a7e38dc1ab8e490926117c65640ab8f861f14304837306ea038c4f5803f0f921f1c2fb83630ce202ac24c83bb037609721ddc7c50f8632b403c8bef0d2223f21abc7c30f8a18241b9837501c627ac01f8c6f0002252c6228a730c5211241d240ab8f921f1c6538670807f1f24304860501560eec01f801d082618b491287c90f8e1824302837306c6104c2068621169219aa055c7c30f8a0d5c4f58cad0156495447ec7c50f8632b43e48bef0d7223ee04e8d4291c322c43fa435786ea18241b98bd081571f143e1807906e60d8c345869117de00a412e40438f8a1f0c3e38cd100f21ee437283570c86010c9378a3f02f20b742a7876511fa23fc3f888e1015600f44f58273095e1b34069868b006600c46378b4f007e32b494888fa807f18242fb83bb093100f63e487c706ea18241b980e3007e00f433840ab8f8a1f0c3e38cd10dca010c9378a3f05ba0d5c32187b90a9e1d9447e88ff11c21fc40bc8079012e29dc4f580ab015a2fbc656826909421a443664a7784e612bc06748fb8d222fba44bc8b1100211060bc811a80870d5c22088fb112e010c601802f0c861f143e187c719a2252c03c87b906e60d8c53b8a3f009e014c4f58b4f02f609cc25782db01a61fd400688b100c220d4473825503d21b3411f8bee94ef1f143e187c719a2153c16e8441005e05e437283570c864ad247dc89700860d5c2208c030c861b943e287c30f8e334403c87c90f7218242fb837306c631bc33886690956152c318862d11f628fc02b82dd01aa1d9424c825d11fa32b45f788ff0d2209a447086cc91f71f143e1894b00f218242fb837306c62acc0268065198e01844f5849104aa2b946568bef01321a446a14897801e11061ab864300861b943e287c30f8e33443dc83750c1218142ff837306de048c51f8b2f173611042068a871116005410682c3112e1c5a445c7c30f8a28fc4a583750c0a17fc1b4925d02b62a2c07c8cb30a0e14c40068cc7021511063e287c30f8e33441ba836f0c0a048c51f854f05ba1b941ab86430f721d940bc8b2f11fa23fc45588fb121a222c1c087df199e29dc1c68c9700f2129c3e287c312961ee41ba85ff0bee0da492e815b151616942f78441082e164c664856d0ade367a53bc7c50f86252c5978ccf0f721b941ab864306ea0dbc3028123147e1f1c6688b9b008632cc1d480f9151601cc53b4ccf872a47f2597c7c706de0d5c02187c906e619c4334863322da08323afc06f00190d5e3e287c30f8e33444a5807906ea18142ff836f06d20d5c0ad80630ebe2cbc0918a3f199e31bc3228d07006627ac03b800c999f)))) (q (q (ReplayFast.packedGroup 6 0x19246364c5b8e5a2d0c4208c60988b1cb465c4bb3a45e004c283871705592bee3e487c715f52ace3238649176521be71b83b510de241c41d8ab3043930e65f28afd0c962ec261bc16d02212bee5eb8afb0c8e2f52615c2c7052130661618290962701e401f8b118cf60a6a45dc8bb0c1d2c3e3e487c7161e448c60c864718352c3e3e487c716222c4c3228b0e985318dc3168c158156186430486050816104c5f7c013235d2f4631c862d015618641b9836f041e08540cb91ae979f46940da4bad802246ba5d3c2f305212cce3478b331946192c62a4b3596662cd43228b1c969b1f1c3e192ab16992e963608bc68d9b1f1c3e186cc973f32843478c9a8d9b1b345cf872d0e562e925cfc7c30f8e1b34020872f17b5031e011816d018d2e6e179913091a7241c4694b7788a6108a5abd1cb036d2d563228b42969f46940db4b49917e183a45bc8b70c1d2cbe6658b470c96319a572c0ab0c321824302840b179e104a559c2250c2208a46ea8a8b802a06924e3c83b043d25fe30c8611002e0e92214c4391b1504fe43783b08157019409f841f0f86185c3e2878f05e60dcc055809706c610a412d897f0f921f1c4e38e4d1be2090c319863f04463924715883b08d6241c5e38bc910de19141d84a87978e19f45e54a3f96ae1a345aa44298156025c30b87c50f86200c214805e92ff04fc1b980ab012e0d8c20b880304b628fc30b87c70f8a1f0c20f878f0f1a0bcc2b3897f0846221c452883f0442088c1218dff00da18fc31e867d1c7639c401f8ca90e4a470a4bfc46508be37fc31f8e3a815702ac51f8a8700ce01a44bf86090bee18e431f8490950f02ac51f86170f8a1f0c2148d30947f105c03089c693d730dc33e8c38938f18242fb8803092d02ae03080aa935f22e4392860e92ff107c6f840ab81560194698494b87a60e1a055c0610155222e0f881a481571f2444584170f8e200c6a18063083e3494319863f0c7a34fc69686c108ba328c5c380ab045249ac690488b8c221f243e3837306d2222c03080631a8608cc20f8d250c6618fc31e916d1a7e34b405588fd8d82117465148e9a3c20882471c6930d2201e2445c41700c2200a43fc87f12fe027c4d7487f81360274551413f8c2e1f143e1878f027e1e32424cc8b191219f45bd48378c1e44ec1d8483585361f243e28c71102f1a345bb867d18e901b666387c90f8a2f1c56c8ca50132276c037806d18e21a045c348038c2e18242fb805f0c6e124a400cbad0fff316c3478c54885310a43c647f7953e271a02fc7c90f860dcc1b186b90d6618e412a405d80be000402e47f582ee03e416c811c8fbb1c3c30e47d98d3210748c788d88baf175c3db475f8bba14ea366cba722522f5a208c2bf05220d14084440f881e180c2084673897216ac30646558f821b322f4c0130c4232522e5c5550bb612cc30644a7804602f2234c54507060f9a1f5c1690aea1f7440b43bb82ee0c5c0aa411b80ca10b2021c01b01b607fc02c403f807e008c021803f00c20eea021c11b001e005402143bb8f8a1f0c4a5800c86af399c11f8df6823700fc00b8061007e1f143e1894b229d020e8e481b480a71f243e38631009f0fc43ec404d98620e2201fc03f009a020c02783fd07e2010e02187c50f860dd430285ff06de0da4156812308d2143c60a8a3f023635d2027c083007e013402187c50f861f1c66880790c0a17fc1b9836f06d20ab41ab8c150c8e2d3c10b820f07e6014c027850f147e046e07d8cb2810700fc3e287c30f8e334403c8c6f0c8a020c08d8357808639a46ea87c50f860dbc1b483ba823701e43e287c318de12ac3e38cd10a9601341d5864507d221f44588903007e010c3e487b906de0da431886690c420ab4234928f1829020e3e287c318de0dd43048373005e038c04189ea8157352469f87551a9d00fe0c2804d007e010c3e287c30f8e33444a580790f920dd43048373015627ac0718011023631bc322867307d60d5c31892dc87d718a43af83a48237010c3e287c30f8e334403c83f307fa01441ab8b4f0c8e39a2055c0ab002200bc03c84af04e605ec02683ab0f8a1f0c3e38cd101a61fdc430887f023631bc322854b07d1046e026803f00861f143e187c719a201e430285ff07e60ff42878cb302360d5c7348647169e014c44543578f8a1f0c3e38cd1008618142ff850f1966046c27688011c2e386c3aa8e2704e318ec8bc411b9aea357c42484e90c7645e46b640ab807e1f143e1894b06ea18141b78123147e00540558ce900622d3c08d92811ab60034031841e8237010c3e287c30f8e33441b9836f109220cc10a40ab8f8a1f0c0418c6f06ea0dbc3028123147e0324026803f00861f1c66880790bfe046c54580f91966143c1f880ab1851020e3e187c506ea0dbc3028123147e010c3e38cd100f200cc1388d0f100233a2039c62d0cd50136026803f0f8a1f0c4a583750bee0d8c0398ae502e2020c92e41e98892019404640738f8a1f0c0398a8b0c120dcc1ba804d01c627ac3e38cd100f218142fb836f024628fc04181e9070209c463784130c420d5c0188b4f0caa02ac68a8d630132026c65691c10926356c94091ba86af01343e187c50c120dcc1ba80e313d601cc54581e90c0a01e43e38cd106de048c51f838104e231bc209862101061f246728cfd19d2026404d88030156) (q (ReplayFast.packedGroup 6 0x9743e387c30d9a0abc8cf882f10a622fc5d98bcd226e2fb25e6c7c90f8e1cac3468be497671f1c3e18bcd0e562f22581c07917da191c5814827808a011c31f863710b21d1c288809706c60dcc12e863b0c62185c3e287c3077222546fb8e6b0d9a0abc41381b69567011c31b8d728e8f011c31f83730c6202ac30c836f07220114023863f0c6e216404b836306e609743a383bd112a2aca5d2c43315f7164420f4ab38c6218fc6fb86170f8a1f0c5594747808a025c31f836306e618dc12e86310c2e1f143e18afb156637da1c8c20f042a004402fc0210019011e02280970c0a17dc1b9836300be18cc31c863d0a76096c02387471682090c1c8846b1c7e1b340df8c1511290e46022805f0c7218f40238b41048618cc3a3837306c6025c12d85f70c1212643e48ba4808f011402f86390bee025c302863d0a760dcc1b1825b008e07040df8bb2808f02ac30b86190bee182402280970c7212640238ae5085e18cc5ea86051082104c1c88b31803e0032023c63d0c7218cc3e487c70f86326c6508c9d008e39c4733872d0c8e30940df8b3097ab38dc2358e66837b06f46504b41968239c21c8c6090c0a0e4420548958f8e225259ac7c90f8e2cd25d6c5910f192e160e791a295ff2eb4701486f8f921f1464d8c9f0cfa2e123a3ce371cd6146472a405f808a017c31a862f15fe14443a3829116860bcc4378c6f17a337b42358dfe90df011442c809706c60dcc12e85f70c1212643e487c7178e2f2457b864710dd2bfe631805e95cb2d5465f8e3a80bf185c3e287c300be380c559cc6f0f1d22565728ab315fe191457a405f8c0a17dc29d8045012e185c3e287c306e60d8c12a805f10b21b34157889516822eb48cf8827904e241c41d91df17870bcc3c74a878f921f1454348958d9a0abc2fb8609008a025c24c80ab0c32185c30887c90f8e1f143e18bc317aa2f6c5ec8bd70d1a1c946ff8e3b1cba06dc22f882d1c9a229421988950ace135c27186f3161f1c5c7374859847a4b7a02fc045012e18142fb853b0c2e1f143e1862d00be114c6148859055e2d0c5878bad047a06dc413890710762f443c7861105e60a2410d822503452f4610f82291b9e14646e24bad9bda14646fa4b0f90822c3a5a1c0ab0c320dcc1b7820f175a0852587c0451c6e37dc6648b5690831f1c4208cb490b330a4316837306c6011404b82550d9a0a345e88cc9161e2d0c42c4cc9847a37da663c3b5198344e441d4b5588ca11ac7154b419c76146472e48418f8e2d044208b54997f117c7264b438f8e2d343968737168521663e387c3197e2d3442c8b26997f1cb439b8c60996b2d046308647164120660c886bb8c1e1aec40c4cb3903a0632655c4391c35329e1da8699192f30dc4384c8b8de62cf209fc907027d318e3e387c3224d316e3e487c31001311643a81b69873221c4384c3791ea23525cfd11510c92cce431838a95cb1f243e38c389173008c61b488791ea235434e43c399562f243478ca2808f1f243e18b9f178501163e186170f8a1e3c022863d060a107c69286350c5e18f431d80470f86185c3e2878f060a107c6c1863d192d011e3e186170f8a1e3c182841f1bfe37b46fb878d0ace0bcc05586190f921f1c30485f70b1612446f883bf15ca11745a68b3323a5011602386330c7218fc02283c283871f1c3e18079197e191463141bd984a1cb464e40458c7e18142fb80450a76009431987c715ca221c45c8c45038606f45a68b0f0e6e316a5a1c841168531161618bb296831f245a04bb38c3202ac00686110f8e1f1430285ff06e60dbc1b4828d038a065c5d949af8a0e1c5a45cc7c30c2e1f143c783050c6639540748da2910f1f0c30b87c50f1e0c146d8804501d2398a3ffc2c3022101163e186170f8a1e3c31f86390c661e342b382f30c1217dc2c5849115ca1ffc0228235038606f441e8b4d161e22163999130907b392496391d2808b186401280ab001a0dcc1b780c105860a340e28197008a48ba3ffc6090bee1f0c30b87c50f1a162c24885670f1e0bcc05587c91ca239ac8ce8e711c7e44943ff91d287871f0c30b87c50f1e0c143c686090bee353c69f8d43093234b468e83c31a62162c0748d3887871f0c30b87c50f1a159c3e487c708ba108c44286c111ea01e44d78ca2808f1f0c30b87c50f1e0dcc1b18c8b107a095c6568887060a107c6c18e03192e1f0c30b87c50f1e0c1420f86311bee1e342b380ab0c3218443e3858b1be20efc02384530786108c14488850e3223d45f18e00808f186401380ab001a18c43048605018214c426e83c7008e0e5420a43c38f86185c3e2878d0ace1e3c17987c90f8e114c1dc83c323a62c3c5a6868f0e6e3112443c6170f861f143c7878d0ace20f465682f3060a107c6c18e031bda221c6538df0910f11742118885110e23d445288b9107e32d41108e01045249ac6db4cad98de37fa41ec7c30c2e1f143c6878f060a107c6c18e03107a329e2c58c9781d237d241ec62d0f86185c3e2878f060a107c6fb86370f1a159c17980ab0c3218443e38df115ca0efc5a6883d196a380438c82890c1e1ccc587483d8f921f0c45e88b9114a23d4443883d0846088c64ac453046a1ae2645c7c30c2e1f143c78d2518df0c1420f4b2f8f921f1c3e28b2e98bf1f441da4b419682210462f4b4d8f8e1f0c03c92ab169a) (ReplayFast.packedGroup 6 0x4836457891ca3eb1e5c35f8682a3ab18a41d44de7a3ea22d44568c0b225e183c8c788b711e646ec8ea8de7084210742b3845308be48749069214a43b031c4298235242f0bcc11152159e76484615391489bcf22d445691d5116e23cc6f3920d8eaa1cf4903c2af24d9379e30791ad116e44e421b8439087610d407383b50766106422d83cf07b2135c27184f5243a00541d18de31bce2272901c7390c9a1e9435f86b2a3fb18a400c83a8a3eb146445a88ad237647528ecc4c5084147568a48293054e424c7cd8755239313b437f51c18eaa1bec33d864ca37700ac8c0c37b066945e648a916d81ce3e1a8b1c45308394526182828ea28f00640d4513d88be0ecc8c0841ca2770ebc89bc41d22530f3c21a83a4984f039c7d0490786f6241a19ac01524b90b2e19a82cb184d35fe3d28738985f49b46bf4c2786120bdc4258ce903c2063247fc22105e623fa5bbc6750c6e2f7c35e8a258ace2dda48ac229181644bc1108819121b0bcc482490780564972482c293051d23fe1478293032123d622f83b491db30bc45448eba3d21e943d78bdf123e37e443043eb8ace34520bac17507d505de0bb920291cb0ccc92048d78626481a465c68b184d230e3df8a2480ff152403f48b1808a47023fac5490fe911a62528468914b05dc96146678f8e199a3b2c7bf0ec91d8e3df876282a705dc0a9414f82ee053a0a8c17702a105560bb81548f5b1eec3d647af8f761eba3d5c7bb0f551d863df876081a705ec06940cf82f6033a08ec179023904660bc81188f3b1ef43ce48a191622282448c8b1112121f6458887c902b22c440a47e5914a1f92447c8e5111d226e47f889a90f323fc43c484d921a213244fc915113d230646b88ec917b23d44654551920e1542459c90711851f8e48387e2915b241447548ab920a2302307c8bd0c1d17be45985ee915322b42f748a7915617ba44ec8a90bdd217645385ee8aa322742a8435990ba0d62893c7c9008a1f0c359512586f247620b3c17502cd05a60ba816882cb05d40b240d182f603420b5c17502d5175e3e185d6a2471f1c90841e9802e07a21d3c019074d046e1be811a808700440214a7782f629da887c0112571442e015925288cf01142334d8b808a4ada6bbc55b247535d61bc920c9ac7238c8ea40e38306038a0adc17f02b50e961bc83a4885f0df421746db8f921b6a36cc7c90db11b5e3e486d68dab1f2436a43a386f20e8a1d4c379075113761bf84dc89b70dfc26d4d5b8f82442a1d0c37907410f2e1bd83ca878f0dec1e343c986f60f2226fc37f09bd10ae1be842a88670df421941238302048a216c37d085910c61be84308f471f143d147778f8e1dda3dbc7c30f6d1dd63e387748ee71f1c3b947718f8e1dc23b7c7c70edd05c60be81708bd30de42f447fd808a1ff21e2c63706f61adc1e286bf079e1932418c8ff106134563cb87929a0f1afc22986b690bf0d642f7922110bd33f60d6818c90ab0d6417b884b10a933a642a835890c30d64430885e99b705b405f4cd18c6e123401392489993018406a808e97bf19d43ca48d58d7e1ad21e6c5f506f618dc1e645f590a63f8a1e6c48d0799126e0eb81b4818f019c06344958c1e2f7c46a425f893617d424a425984b20d7c12f4cbf88720e1a65ad281008a1f243e3866b1806485a020c5f70c1212647388d4315ca0102421c915108532861d88c9fa272206a64dc4391c15318e043914898af394428c8e44916b22d43074c25a312108c2b38c2509c106f63c6856716a5010602087c70f8606f2614c0290ffd309e572845d1a613096288913c982b108c5edc56709c30dfc2704bd9a5320eca5ebd18108452f5637386ef181d2f3694d83b097674a641c34bad855e0a32581c37d1605065e02287c70f86065a5d2c43508392c0e022861c90a705b49344803801e49723f5c7c50f862eb21c8c4e907110dd61e9838484c747d40db41c1914a1faa0dfc6090c0a0e4c2054197858e1d2a055c6230c39011e96a8108808b011c02280ab0c320dcc1b783910c6607040df800d051a065c10b804904c6025c1ba924502110e4602380ab0c320dcc1b788030c620e42131c6170f8a1f0c182878e80831f1c3e18263221e0102131c72b0e6e309a023c0470c7e17dc3048045012e18e424c86330c2e1f143e18b030f1e1e3442982f30ace2b9447b8e67048620f2023c263008e185c401863124b237da401c853008a200c42c80470c2e1f143e18ae50f1e1e3492c82f30ace474c6f843c1855e2e9a131c64306e60d8c022809704aa02ac30c82630c6e21641e042638c86098c401c045012e214c40143c1912a0f0460e4b4386ea18241b9800f01c52cd63608e3a960718fc31980ab0c321824302840b0826007c8a34ab38eaa1cf247bc7c9166a23dc325864718a923de3e487c71946192462b4263808e1f1c3e182630c8122fe0ef81b490a7011c30b882f8f8a1f0c2c5878c904f235c47b474783be020a023c747008e18fc3188b428e8f0114023863f0c6e21643a3809706c60dcc12e863b0c6202ac30c86171566209c45f882f1cd6214c2328ba51ca120be02386310c7e18ec022809706c60dcc31b825d0e8e21645598827105e22fe3e387c31bee380c4298bcd1605214e3e487c715ee2f243238bc6905f209c5598045008e18fc31b88590e8e144404b836306e6))) (q (ReplayFast.packedGroup 6 0x4b4e8bd841c8597379c165800100124b4c45b8c0b116a44e488a912f22c236349aa80e900564d74157926d00464bda9aec02b26aa22dc479911522722d3c0da873d047a192c1d9935b80463c8a9aac5190056008c00e8f231d5e08f4972c1df23454b4e96992e526a94d661e784e324594d5645b8c0b116a44e4897916101d24d1c82c8fe9076a117c9388f28a68f08a447f52e580560b2a969c5190056416401182291e9a1316605823d225e087a165c67525a622dc3078c0b116a44e488a88f310d2463c89791611b1a131497280e9268e4d541658fe126af0f4c1d95355a4da0c14157873f0e7a1e943ca81b50ace192c21083b3087241229a3d2d30c1e21a48c78675181644bc45b9115116a45846c684c525ca03a4479837b0c6e187431593472697039c7b95347a4da452418282af0e221cfc3d2878ea5cb144428c9347209210e4210857125ca3f8a9a3c67506f618dc931861d08a618ac211841d0ace15c421c8fe122920c143888792898b22dc88a8c0b225e22d48b08d8d0cea23cc89c84c501d24d1c31b9245224a4bda9a3c949248a3fb43aa873d055e44941488f0b05e6477a262c8b7222a302c89788b522c23634307918f115a22cc28c84c525b74494791823d23be36461e08b4e9b1b075c114849b03160884157829305e60a2a165cfe31b2236340eb82290936062c10f82cb0441131628886750c6e0f2c9318949079e114c211841d0ae213148e092451fda4c0c96d52d38cea4d2c9a392d3116e183c4798869231e03a49a7900726a710e49a8c38b099610829a7d26d060a0abc39f87a501ce1e542b3842108723eba969c51925a64c729a6d1251e994d2e31b860f181622d4434918f225e45849a3934b07920f3c0748cbf209a401c97cc22925f14d2e229848d083a10e482693451e854d1e605912f01d24d1a9a4c56708414d1e9228fe90452087c11e91251e2d4d161149343847a087a19cc73d0e721eec19c920d0f5d4d0628c92d521714cfe97182ab25ce183c8c788b7227218a400c80e9248a405428c913b08be4cf68928f18a6770f6c1d9533984421a241798d14a5cf183c8c788690c7e4b9c07491bb20124cde21c9335883a4cce229933187924cbe1e78cbea5cf03a4922928f81ce3e0291bc0190c5208946c99183839e0692155d31125c60aac8c151f38c721cf48b182af039e072a8c1cc0b225e19d445b88f325ce4bca76ec37b0cea47ca6c9c4350cfe0e941e78650855718e4307918f10d214648c18edd0556364c91b84210ae213141c59000a46f10e498b4d938a3219d445a88ad181622f4897860f231e22dc45986290032364c3aa93270842107426284530dfe48dc9475327803218a421a91d5074a138c1e791c09b2703a480b42aba61619d431c91e5129200149899317087210842b884c51b1e364c1c282ab07c23a7298bc0e920013b7631c930b230614642888675116a22b460588bd225e183c8c78869264e4cac98b8421083a1314229928f044a005476e87550dfe0a4c0d4861524b93b7685d925d070a18541f081a503e23b72996c7550dfd4cae00c837924b94c9e98586750c7247940029313264e108420e856708a6449c98d9329830205f4085531b85fa4c6a993c6390cea252498593178872382c7039316a3071444307918f24c6114c982510f88be460c20e42aba21e07c415581c903964c961a38376a64705b4253532185f60a3a98fc2a703514c7685b901308720c0e2b8915485fb0bf4181531b8cea1e543c987b50f420dda989c2a903de4aba969c519216e4c4c3078869231e4b4a988d26926214c662299152a28f18a48a35317a4da452415b82bd262b0a8c1bb430386060dda989c439248a42da988c0e9261f039c7bf530d85e60882985c639049607b40e45309889e0ea2983c29303414c162688422a5fb10e42748384a5c74b8c97e530384524b6297ed2fd01d249a47f5530181ce3e4a97fc2930e394bf6605912f045249ce9398220a5f740b497cc19105264522971c02925c54bde78588f51fc54bd61ea83b291ab235439c51638e72193c3d286bf0cfe458c35952f38c7207340e482af0e7e1e9435e86b5096a4ba2978c4530e7e1e9435e52ef8e7a0abc0e581cf0ca6193c1e7867f25db458c1e445e58e7e1cf43dd83330eb60bdc425884d19d2245c2f287aea5d7193c33e86fca5d30a1491952e3981644bc97192e7846a49cc11152e5a48a4b5482452e38c724a0a96fc43909d60e2a95dc7a525754b7639d88d58c9e1e9446a52db92920fcc75352d983c6063296bc2af03994b2e1148c0b225e087c11a88b522c200a431c92caa5ab10e4969d1d907154b2e0e492c5839e0632929d12f22c2494a961c5670f254afe0319194a57b0f2495cc3cf070d4ade8978b01117a341e10f841d0d0e08d468352b586561e8a94dc1cd039608d40e7929aa55708d410f52a1879e4a7e22983c8a537087c94ad1b503194a463cf8792a51f087c343928d846a1afc35b528984a6031a943c4e307454a0e16181cca4e70bcc60c526f8872465e8cb841ca4d30b0c9365253831a087c925c1cf046a0722922c063002e49061bc800c92930de44a4523b802e241a91bc293044a06a2917c755116e23cc39e51798cea0dec31b91e49bcf309c8bc8de7244948ae0748ffaa44b03a4910c0e71ee9485636582270d0d) (q (ReplayFast.packedGroup 6 0x4e761c08298a5f717b411f851925f617d63078c0b231e44bc20e8421044611942b3857105e617d479153838d8222dc3078c0b11a6463c89788bd0d2e108411186830f4a159c17987970f214bee28c8dc31b82145c289823f070210d476d90590bd23abc0ecc8b71816468c88a912f03b2087c11581da9db722dc60588b311a644bc45e81e4909f1f4c10f484780260fcc91647db87da0f222f6cedb047e0e0445b860f1816234c8c7912f117a03a411182f305321074210845308ca159c27a86c100560b342d1c63107e20f2227ac6830d2e1e5c3d28790859b3fa44298f28853308fc605912f043e08ac11382230c1e46b407488b5115a22dc4699115087619fc34086990b461a5c20c87bb09ae039c8d181b705ee0b343968851109e212c3ed884719d20a642f686fd09e93b6e288823f116e183c605911511a6463c897821f044e08ac76d802b07cd3b6e28b85131db61f0436086c30cfe37449c184209db71a5c39b81b69b1b4c0446ec229116e183c60588b52272463c89788bd22c2087c1108235047a08fc11d823725f64e4c6c680e911d603a43218edb07660ed41e7849f27361a1c3448655061e237442582f6a73718841e64edb81d23d3c76d90150bd210d49c3841c9b1b08a445a916127264bec605912f043e08fc11e82350c1e463c28c8f4f1b1a3b6c2f48435083a10842298571018e40529c9c1d5031936361148c0b225e087c11f88b522c222dc88a8d8d21cd4bee015860f231e03a447586310c420fc41e48453185f0f3420e48eb8452302c897821f047e22d48b088b7222a363497d418b85964e4c0c59043185e00ac81d829d26e5062e114802b116e302c89c912f043e4e740c5824326e64e6a0c5c60f01d208a4605912f0442087c19782f3116a458445e918f116e23cc89c8de721223fec31083b50766116c1e7926d22920f34157829308421a1c344873f0e7a062c2b38269061e0b6c475539d8a324244121939b80463cc29ccc243043d4e5e0098d74a72b12c41d25393922a03a49228fde9bc715b4230842287cf18c46f141e58d820f9c2d18227045607929bac41d0842114c23285670ae24dd478f41e5887607922d1c2410f521a5a1f3c6c10442087c3428687065e08e42d1830f03cb10dc42f88a90eb621ec326864f03ca0f9a9c8c21f0a324244121938fa24a3cc29bcc01707514dce22e83b499fb11741d74459883a1a4434343cd886a0b4600b83a485971a2c165862d079a4dcc1688cfd116e183c9bc9115044e08ac22c88b7227202840158023003a3c8c79092f51ced0286605912f047a02848ef4459a31e14642898517005641246e18dc1004610e49b58f230842116411e93838ad24df40db537999fa19d43078c0b231e44bc45e821f1a0e08f421c80231e4133f633a868b045222dc3078c0b116a463c89788bd22c2088410f91e91a0e0bcc11a823d087610e421b92b701d200ac5128cfd25e14ade28c85130a2e00ac9bc42d1a6e60f34165916d0c5a19d416882290a3200ac83e8439256e219c263838a985f1464015903a85a300ac16843cd859630bc9b983cc922f088c231c2f322cd028607488b711e644543f39383036e118c15982b105ee21444268815122e05a43d780a10e7205ec3df8856879b0f346c8cc0b225e364411151718c1e463c211857127050f3633a862d122a0f3411e823522e219d445b913925e20ecc1da82af01d2114c9368fe11e160f548af80d51d2d45c648a823d046a03a48b890491e463f8c9c6d36b270f114c06351718c5a19d41bd938507921adc32c861c879b08f411a85110a324e1c8248f2300c24dac1e6845322e23aba9c4c2af27114e2e2b38422a71349b47f05387a4c64e16229848d26d63c82978d13911e64bc41da5383916e183c3f39115231e02940db8423066e15b49c0c2f702d22054428537f847a06da1e6c5191b82370c28b85130a2222dc3078c0b222a463c89788bd079a089c11581db09a210820edc43b086e4df40db81b50476076c42f537d85660ac442f43cd9b82370c3458221043e341c179823d087610dc791885d111a11bc21185670ae20f32512d0011e7e214c51280c6a6f733f439f53799e7e381442e888d08de108c2b3857110a640029bbc46f111e22a26f1c3f1079530be1658de3185e0b4481d9373207210e49b5910f0c1e302c2298f1f231e44bc21080e90ace4dd690e8fdea6e74da41655371853a0eca168c62d0cea08a49b488b7181622d489c88f3225e22f48b080e90442087c8f4823526de114c16886bca6df4dac1da907ca6db159c98d53678cea4bda617cde3059618b461793670792114c9b5936920714dae21c9152a6d319d49ae5367879e0fc481c935f90c632fa617c229116e183c60588b511e6463c89788bd22c203a4110821f23d20bcc11a8b7705a31e9439f873905a20abc1978191031a0c2413282f7185e4d7a9b2c621002e35d41d285530b6218329b1c66d0cd20bbc9b0c5570ee54d7e426885691bf356c3ce890b11bd4d7631692f6a6ab0bcc0a04de3859618b433a85190a26145c6f1860f10d2463c96a92f720f949be2b393389bc7144431683cb24c60f3c1f884530c1e302c45a926f10d2463c89788bd22c208a4211841d25aa088410f91e9032206342b484371bc60c24197826505a6217a97bc3790c421872937d26f2071) (ReplayFast.packedGroup 6 0x375c6ec8b770c22005c60a83bd12fe48b41e3844f089a13dc617c5290c190ef66ec8dd707de0fb41de936f09c130563088453077230ba5bbd10b08a6108c2b39291076e13820bac18b0c6e2ddc88588b7222a302c580912f0fd2114c9c2841d084608f48ef843b036e029415981370b8a05d25bbcc0b160218dc9d986372522302c58086750c6e4bdc21a8dd3116e23cc45983cf07e63054924851124061d545bb867f0ca2077c75c862509fe4de25bbc6370cea22dc47988b318162c048978221043e0bcc11a8b770f4a1adc35f873f035a194260ac453076e30526e9c67524b2374c00b93b107de0fb49b78a3ca50f062c825802b031641b431b8675181622dc58088b311e64a1c20e8453079249241e783f10a2241ac9018755129241ba943c435002e4a1c997c62107e20e92943c18b002e10d445a88ad116e22cc605912f20da18dc33a906b129241bc3aa932f0cfe1a0432686fb079e4a1a997c21f047a410e8928f269b6b24540c5903f208636d481c802b265d4af69b5860f08a621a495e53b58b1e137a997c4390c6e4cbc9d9c41d275f114c885532f8c6e22048b7932f252314c41e54db58056062c81f8db71b6a19d49d7904118162c0400b88b711e622cc31b92912766107422983c924920f3c1f783ed0a2214a4901860d0eaa13ec22790450c4a0ea29d9cdb51b6e10d433f93b1079e19343aa90450c4a13fc1d453b18c6e0f2424493b0a523062c81f8db71b6a19d49d7904118162c0489788bd002e22dc47988b30c6e088410f8d0705e608d421a8b770f664ec41e783ef07da18349b7929109c2411428883b70eaa480a9d8c63707460f2427d84f708ee18329d7c63725ed237e21c8c0b0c1e22d458088bd10d2458421086890d0e0e1c1c58191031a165418a86f911bd4eb622f91c317b60ed29d5c51109c14ea622983b5274f108c5edc51117b54e961778772a7470dfc9d0c675273f18b430e52bb8f4a4aea9cec8c911694e6e1c9861ca6f70d2c14853758bba1382977c67525de1e3a9b7c57b0b0a18329a8c4c10da2016402b82ed041d4c161b8836702fe060c1198094a5f7155426e52ef8f2e1ae435f8684974b114c5d283a4a5c71e4c3d1835b0f6d4b562d984dea57745ac39f52b789f6137a944d1612725494e840823d1e81376e27f84dc8317062c6ed924b9816183c580886926a148ee265838a89eb0f3c1e4418b89ea24540c54ddb922a13d421c818b8316376a82cc60f08be317a6fed2d725e137e6229845f25123c820c5d2690315378e0ab8140909700b431f83ab0872212c60588b7225e2c0445e8c37116623cc6f192ef0eb207926edc0e91fc123ae0738f888beb11748a944f5831600a46fc85f50316245427a8ddb0c1e0de43e880e926e623aa6fcc18b122a17d46ed83790a3200a400b925d01d23f8a6edc633005a0fc41e484532736454a6e1c6691af312d436c45f5922a0e0427a8d790bea183c3e880e726e63e2a2fac5190a26145c82c8dc11b863b6c60585f5225e2c04121841d08423c8c22985670ae248747f14d799af203a40c5802d0c7e13d448a8c0b1602107422983c9079e37e445b88b30d824e0c92586509af3376c0c5802d0c7e0eac27a838106f2245460588b710962c0445988f31bc603a46fc92ef0f7e1d6476d92bf1af137e691d8fe89bbb00b431f875525dd212e60588b7225e2c0445e88f3043e088411a82f3039a0abc39f87a50d261a3c42584229bb7062c016863f0a2249242298d8d98162c049824d5ba0ea376c6ee8eda9aa71f441d948ed916e183c60588f3231e44bc45e8421043e08843448567046a0bcc3cb81cd25761e42475d2bf1fc5237633a89489097159c3c887970d0917b6360865089eb4b8c0c5424b8c66092c0fb81c88957050c0bf81590c190b3630f861c8597302c92988b4856300a40e4429981d240520ecc02d07cd062e0c584ab0bda0b2c980823f2706076407488b70c1e302c46988f3231e44bc45e8421083a087c1118567044e08ac17984f50f821a3439f82b305620bdc4258ce901ce354a0ecc511047e183c605939f231e44bc0158421083a088c2b3857108a6119417992490c620b320c5c4ab0596062c2f6930108720a6421c8db91b7a08fc28885190a26145c8248edb209a00ac31883cb07fa076475645ed895608a445b860f181622d4479918f225e22f48b0821f04420bcc2f684210d12159c3cb87910f4a4dec255860f231e17b420e8c0b117a08a434384a1084215a42b88453225e0884179821f047e08f48f4886903160b2c288851925aa4adc85c88eb0c6249222f6c2290956302c897821f047e08f411a88b522c24e4c307918f03160b2c21c8f451da2018400d80d5018202f422984230ae205b480444ab83160b2c2559043207210e43078c0b231e44bc9ba44e58d0e1a0c115879c8957062c16582290956183c605918f225e22f410f84e508b1139e28c936e89cb10e40738f98895708a46fe8de71bf24214321843909ce139410f84ab1169139621c883f107221a48c7916111920e2c1c384e50839139e21c82290442464441f883910d2463c8b088c907160e1c272c421031a1a1c27284e7093e356c2b688ec89570cbc8b0916f119206440c683870d0e0c2416982650956216a0c5c2cb031623746c685ed25f64e749cfc23f0c1e463c20e845d0be9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d541e586ff0a220a4c5d6873c8e1f137c9df856707da4a7c211465b8b661e8a0fdc53122160f2c25993c283b318840ec83f10a3e0f2432d84fb09fe4eec25a866d0cd207ec3b9465ba77e12c41d0439f82ea00a41cf8175026e19d448a870f0c1e22dc3e888691bf2196c2b384df09c2138c28892bf275a44fc31c8f2104a637f232dc63906fe19d430e860f0fa2302c5808421084610e42299049275a3c8412981c90cb61ada6fcc37f0c1e21a43e8924d09c64afc9d6913f1bf245168a28f20a57f44fc8244df990d21f4489f9049209a3e2475683db076237e40728fe0a49b19d445b88f30c1e1f446058b0109be13742b3851108424bcc21c825320924eb4790470f873e04dc48a860f0fa21c3c892924d257d4b763aa91c0a57f1f440728fe3275a3c2a926c37f257d1c3e7c593ad224a3bda1cfc175026e2454605860f160221a41cf870f0c724b7492684e3227e4f12926c4df2782159c5e9470f82ea18e409b837f0cea18741cf862b116e23cc6058b01225e4bb438793510f2613841798511044608d4979439f82ea18e409b837f0cea18746058b01277a13ec27b8399073e0e4c9a883c9260a49329ded3bd0cea137c2b38421084610d4229912707924efc1cb9304a78b18e496e867525ee36ec6df853127870f2c27083f926dd025604a800301214f066dd8dbf277f137c26e851f26dd4ef623b87daa7774dbc306852909c14ee62ee87b6a76f1e4c3c7834b0bad4ec63ca878d06421e8a9c4c00f00b54a6e0dc929aa70b0c9c3d153518ace1364211845324c54bc61728772a5db14c426e52dd88ee0fd41e452cb88a611dc1db8423082a159c2ad84daa49b11dc33a93b1249a1f143c64247a6de137a09bc1750316091c8368639026e412c307936b10d2114c014933120ae117c793825322e63acc8f9c3d5197d2e961e98cbe826f19d431c818b06f225248378c0b0c1e2c043e88017005204dc835884320ae237c22f904291bf188422748438c420fc45d283c8826f00a43aa88b711e622cc6058b01225e1fa431c91c1046a094c111821f1e4e47cc28882cb20ae117c8e180a524ba04dc7f342cba4c60f2c22983cf083a19fc326424784524b2c12388df2195091e9658229048e441445a9161249e3f3a123d2cb0452189412390ff1816183c58087d105960004012802d1ec24bac87042cb8c660b2a123ce571cb608a40d58c0b0c1e22d48978b010fa24584110821f26060cbc775801325ba438440c818d05a60c240f08ce91086091c975c45f089d4b7600f863f17c20fcc21a92eca38318e40e481cd039e0abc96e47cf8f9e207289bc7a5055e1cea796c22905953cae161929a9cef03947c8444fa26e0ec20edc439089d05d60ba8c0b1602076c21c84210ace183c60ac869089d05d60ed8c1502ea24540c5906d20ae19d473b8915031641b40ed817520ae10e430788690c5a252c8354e778c1e1f441e8936b08be3c9c22a8dc91b9a302c58084390842159c2e0845310d222f489788b71a0e39dc113822b26fa15ac90e8fe687a30f4428a83b29cef4a1c1d68cbe83b7305430787d102ea24549788e77209e41249d68f210046183c3e893ad1e4201841bf88b7222a076c316800d209a003c7568f8903be03949c481b483b7076c9038fe105eb03947c441db8c1e1f449d68f21181644bc58086751b7236f445b9115036e4a1c11a82370a22146c28a84e10ace163c21084231fc2114c8b98ead03b60bd411582209cef305430787d102ea24548e08e7720b64eb40118f2a9cef22dc45991150c1e1f44605912f0cea496479686110c5a4bac9d680230002347c73b84ff09ba137c91683a90a4614b43394f2d8cea22dc45991150c1e1f44605912f12924bdc97593ad004639de7948f2d003a39dc1ed81df0ca53cb679487551e594bae01184631e45470648a81752382416c96dc60f0fa24eb48928f2aa383305445a88ad116e22cc30787d118162c0448a92db25d618b433a9259275a47049a8536789be0e842b3843508414d4631686110cea005c892897f245a347c794844d0b62138c27b84ff0c1a4dbc79687b30eaa1e343cb86faa3830f3c1d991250a223ca426e84e109c613fc2b38f2d23821082975c60f0fa24eb433a88b5115a22dc4598c0b225e4d9c9cd9351055e0a441468949224a0bcc1498f2d0442088c3aa81ad25d54d4633a860f0fa24eb46058b01270a22dc9b3939b002e496445a88ad116644540db81b5250e08d40ef851109ba138427184f709fe159c2108423086a114c1d693050d6e47049b793511d714a1e88a9287036d4e6e8928f28a70b19d41bf83cf076614449cd84dca5b730540ba8915181644bc96d53798a5a1382231c23d08c6477a978c60f0fa205d448a818b20da412c82b92f126f2007475983db26d241aa9bcc3b108be008c79352f1922a30540ba818b20ae0de4605912f0fd24afc8928fe71e4e08f422f91c323be04dc0525287846a4bc260ac175122a062c81f903b182a40e4901c4391816183c58088691ba710846dac567089d30560c5903f0c1e30543e893ad00463c7a60ac18b207e183c3e89125275a3c7a5bbc2f30f290ef628883b282eb24540c5817508724dac307845310d200ac1de906d070e0f3c29883c6889f137c271838a877b10e431b92bc82eb36d448a802b250e302c5808175209e) (q (ReplayFast.packedGroup 6 0x176c1d284b1224a125a476c1370c4618c42de484386f6114c2468423066a15c478745bd86f647ba181c1f3039109a631880192312210a07fc235060603fc87f860f10d209a4851823d1ec216f4865936b08a632fc1f091731dd516f618180ff04d2428c11e83c5a24a3d82134c30301fe396c87f8e57046a04dc31f81c9039a073c0f681ef078a10e413490ca878b18fc11a81cd055e07240e788b711e622cc60588bd1602108420e92150b82114c1e49249079e144432988ed0e7e1d6c1158307867a0af690c87ae84d3006431488b5115a22dc4598c0b225e397472d8e571cb210d421d8437264e48dc8ea83a5220a08842ad8503079e0fb4197860d0ca619442de875b0eb209a442f8307057a48d207fc235026e19d431b9179116e22cc4799305035608f46e180ff24a63d7c7b1936b0eaa114c1e286bd0a2235fa6e1c8b5115a22dc45986370c5200646e18435074a459c35b848d1ebe4c9c7b15305826e45e445b88f31166183c4348c0b117a18dc33a8edd228a10e49b584530792492435b86bd079e144435f87a5070a1ce497986830de6429276ec1370c6e3b728a2d08121924b74866430386f608d409b914525ce379c11e8edb260a4ccc1818c0b0c1e2c044348421083a15c4229902d201245cc752935b87c232fa181c3031e314d465808420a66710e44278f44a66306a4147822526194b9e9738136a28b0aac31b8de7047a08d476d9145260a1c3c0749008a60b449492652ed854e0a32926c0e91e31451609b9179228a03fc926843926d6302c3078453160221a41e48421079e15c41c284e91e3503fe33a848d0792492435b85550dba12f420a8285050e004402a80ff018949360748f0ea28b04dc8bc86751b8600643148435074a459c35b848d116e22d407488b3115a45128b3c0190c521b7414282810349451678b93271e353c8e0738fb09db70dec19a81369b933d9c9938f6c9b8700643148c0b225e2c0445e841d1a0e114c11283c90d6e06946dec2850db936ee0738f9a9ab70aa49574917910245bc89f48df88723cbc427c0152285076e279913e8317039c7d1413783b6245409b818b1816183c45b912f160230dc3e89115109e493446f821f1b721194015935a91bf08fc12188df1e46009481d48df805a009c78f484f805240fc1f1c23f122d07de427888883b70f8c09b860f10d2302c58081f711be24546ad841d084211742b381db2091356e09b83e30c1e1f446058b0103ee237c48a8439249a41221f1c137181630dc580912f03ee24546ad821f07c636e620e867f0d31356e09b82430c1e1f446058b0103ee237c48a9125249a3c8a1f1c45d08ca449479141f783ee0f8c31f88df026e302c58093b3181644bc10f8c370cfe4ebc34c41f787c618fc11a81cd055e04dc60588b7160223cc6e1813707c618fc11a81c9039e07dc46f8915087236f46dd8dbf1b72091c0fd904c848f10e445b88b3181630dc1d586c10bda193c1e7854b07923b6c22987a70d2907de48a813718162c040fb8247083a4e0c22984650b464e6a123c137181644bc0fb821f116e23cc4598c3716020e041f1863f0756237c48a867f0d321a5c229846108ca1eec2d183c924920f3c1f783ed0a224e6c3268ddd0eb2356c76d87df09fe05cc12341f7826e22dc4798c0b16020f8c31f8235039a0abc0fb8dc3883a2f7622986932492144439f41f78e46237c1f1863f026e302c5808235039207340e78243116e22cc61b83810756245434581f70c861b042f6864f079e152c3aa83c908a6108c34a85670f4e137c27f8d5a83ef4e6c31083f107ce168c9b384d90c7e137c27084f709fe0edc978939b0c4207dc6e143e391be302c58083e30842159c51e43e397ba04dc6058c37225e237c1bf8915087240e46dd8dbf047e087c33f869908c211941f1904d0c6207ea1f1c4391b7236f445b88b307563b6c3ac864d07c645147564bdd826e22dc88a8c0b160244bc48a8dc904460bcc5ee841d2706114c2d1916720812f7609b8c0b225e372410f8c3711be245434584350cfe1a642298465083244945ee52db8c220f225eec2591a3e348496d83f107de0fb436a936f17b94b6e4bf83c89b9304dc48a823f0486449478f48df922a04dc0c58dc911be415a94fc21f20871f4c46d48df88ba4dac8258c0b0c1e2c0461b87d1002e237c83586c10d32090c8214dc9922a062c94f903f0c7e183c4348dc920963736999936a9b9304dc45b88b3181630dc580891503164a7c81f863f075637246e6838125b6005c421906b0d824e0c34c845308c20f2476d83cf0eb2193296dc381026e22dc47988b318162c0448a818b253e40fc31f83ab1b92373411a81c9039a073c15792db0a221cf439f86930f4e107400b884320d61d6476d52db87ce0f2c83583cf0bd94a7e09b823f122a062c3078869253e412c21c936b2706114c83592bf8c624cc294fc915031604dc11f911f04460bcc45b9115208645ac8cf524d88ba41ce2118dfd8ace13846fcc51126e50e7e8928f5e83b344947a54175a24a3cd209bc175005224541cf8137240607648274dd789c644fa5d6c405272d076648a839f03b2416c96d813683b30e7c48a813702ea18fc38781d9209d1c3e21c92bc83b318fc6ec8dd70e4607648398c0b116e22d458088f3115a1c3c27184fb09ee13fc9dd907907da) (ReplayFast.packedGroup 6 0xf7c1ee81b50b824df20f5c137046a010c18180ff07a20a64675870f047608dc69b8643026e1c3c5128519030a183c45b87d1222a23cc1d983b508b6481c0da873f0e7a0b6c3d78919106207ac1ea8f22944b289469bc0e9251d1c3e1818f390e1e4214699c43924951c3e181870f245533ae11e845f26d603a484292451ff50a66848823d23b23d3c09b801906f249c414c43038c660c0a563c61d000a0a3c14681a905e60abc112928710760882289c2a726610f4609b8235008618b418186750c46302c30788b7225e2c0445e87d111e64da41e8851901d2144c11b8e5b250e0ed41e7849f055e114c22d91270d6e1af436787a50f6a1ce43a987bf0a9619bc103820524da2b1c21c83d50842341c675856904564df2563cd8706ee15ae17d82908a27183c074886918162c0428993531fe1144e30787d10a3223d44348235076a114c0638f2f25be3be21e8c0ff00864da46058b010c1e08d41e8851301d221a49a990008a374dac21185712001144e6058b010c1e21a468d938718162c0430788691a3613962118567060a214a1e8d3690c1e21a409b82350c5a0c0c11e839fa0fa076696f8f9a808703fc11a81370a260764605860f16021f4443483d10cea0e7c272851b0ad608f420f80430f36114c33a801500c2457c06c80d724661adc30c800c80874dac20e85950762384c7a08435002203541e78061094e0164047804302de080c563456b8a3615ac68bc8b711e622cc30787d10c724bcc0e481cf03e2494c2cad36b1d9e0f6c1d8451ba19216549b5845f1ebd139645b88b30c1e21a411a90df216a4dac22984e50c72072435b81cf03e21afc76c83e10ca10f46307886921fe43845d290ca873f049411a81371816183c58087d1073e146c11e83d1270e4dac20e8423076a3854708843b086e16fc28a91448b2b183c43490c91c0a345c9b543d18c1e21a43e88c0b16023d7c7a08d371a6610e49b583d3070a0f44210845b08aa16548a2d1e70ae9146e45b88f31166183c43486750a3615ac31c930b25e607240e781ef03e21e6c9648e05228a494e22983ad0d6e48d635f8650a28b22dc47988b318162c0433a936b0846384c9b691449c0b43248f98ee88f373d7c5d28f408ad7183c4349081174a428228dc8b711e622cc33a809708be470c233936b0ace384c8409145002a4c2c989931a873f302c58088b711e622cc3078869046a04dc86f90b508724dac21084530ace0e7c272d08d047a3d2c8b9935b1db10e7e7198e2f0cea18e498591c103921d540f7931b21c5076607f85131c0a076419cd02703bb03947e741d99c0a04dc00c862906f203fc2898c0b0c1e2c043e881d925d648d40ee913b08b611541d983cf074a10d48928c0b1602108445b88f3117a3d7c78a8d371a660f642b58339115e1d54322891109c9077609b86290032302c580860f0fa24bac28a851b02ea08ec11b844f08aa0eb41cf9125116a22b445b88b318162c0489781371a6e34cc9268293054e3d8c3aa93270ca61bf421081dd0f36166442f524d803218a499852358cea40b631c861c83b322dc47988b3026e0de411a90df205a423411e81d8a43b45cc76c502d8cea18e48e091e50eaa438a704c45f08393816995813697a745cc76145138a263814605860f1c122c044348bd301d240b45d2900897a740545e990b89c13381428982350c1e1f4470492691bce08f48ec83b3076a114c0638f6707a63d128ecc60f10d2302c58093532171460685c92df1f793826307886918162c047028513268138162898235026e4cfc6f3823d144a493400c86291816183c58087d101d24054816851907660f6c89d8ea51a2f114c8b94a25826e00641bc80e7001a019c78245139a2e0aac6f3823d046a183c3e89181144a144c074851707660ed42298e0507a60f6c8b98e9a9c0b401c8b983d51d45145e3078869263a40049b5845322e64d6c74e451398162c0428c85130a2e4c748ec85710842108c21d8439086e38147049376a3b3183c4348c0b160240049b591d907c2114c8b98e9c944b183c3e88a25243a4e1c1da521d944a22dc4798675026e48748a4926d054e0abc39e875501ce3efa90ec8b711e6302c580934e944b04946058b010a324e341828a24a3b310e48ec8384a303183c3e88c0b1602345c1558de7047a460490c8519076603a478b83d31e1d48667888f3f17a715c45e9518198162c0445b88f30c1e21a43e88d170556379c11e86752302346c1d9934f07a6039c77d5181847a146468dd3531e7d345e1558de7046e08f48928c0b225e2c0445e88b7222a04dc30780e90fa20064314867523020e9421a841d0842159c2b685692672089411581a5039e49147888d1b1e2e345c28c83b308aa0f649be81b4a30300641bc83cf1cb649747884e5b8a320eca72bc0e71df9370e00c86290cea114c355841d084610d42b391d50f2a1e3417983210b6608843d182250e2606a2387c379003249422d1c1370c5219d41bc861c81ff08d409b80ff0c620c0c6e188ed1cb23974851823d1ec2168c38790ca8b47168c1f383f108f2122c9b24dc3826e08d407f8631060623b46e18e57047a370c3188c0b0c1e44bc580886901d2396c20e842108a6159c1e483cf197e3d1490e90089cb703a421c91812011395e318870f2109370e3118417003235fe2d183e707e2))) (q (ReplayFast.packedGroup 6 0x183c3e886390c6e006439183eb044a06940d481cf11da0a4c35c826903b20f143aa8d370cfa193a1f5c13706fe19d4314861d18162c048978dc3117a183c3e886390c6e0064391822105e64bbc0ec82a9078a13fc134871f0ef6137a1e2d09325d6449479d42a9916a22b445b88b3181622f48978137264e49bc8aa42698c520dfc27f82a9074e137c891877b0e2d076684792eb0143449479b4043826e010c05081d904d243fc31183c50566428a1efc32304ea0dda1e2c62303e60aae88e8225151509a60ec80a1008604dc60588b5225e2c04456821f04460894179801504d2428c1e290cb087210842b38b8505550f1600a8629158d09a609b81d90142010c605912f043e005411182f3044a22d4456860f10d22c0413490cb08724d6c2108eeb0ace07c4155c1a50342184c31382930f2644143cb8d3684d3005430787d118162c04314826921c24bac1e2426998162c0445b88b3246e10742298015044a18a40d488f30c7e49242888ddd054e4412125c637079107660ec86750142010c09b841704d20aac311862d07d6092c0f9928107be0c0a1f5c62d0c4642049b58c0b0c1e114c8978869043e089400a81a5040e3b0c65f83cf07aa0f2484642ab84d219d40508043026e0aac0e78c0b0c1e44bc434821f07d607c448c8a25174a4dac9ad8ed91a2e117c129879a974b183c4348a250fa242d468b859508be094c7a04a259c0a437a48cc639116e23cc459860f10d2302c58091790b462464866935b1dd9246631c8a248b47183c4348dcd21910fae45b88f31166183c4348c0b16024284840843926d6114c1f5894b21190fae33a863722f2498c852851112310aae13480a1008604dc605912f043e088c11282f3002a22d445688b711e619d40d281a10c22189c14982ab261607240e5825304a20abc16f83eb0dfa1e942d1873b0eaa43347b190e308be4daa37ec7950f1e16b49c245a38f4a1ac439f851124c50fae8648e531caa10e41bb9155064e4b0a155d0a1214a42043aa84390dfa0fac8aa4269826e006431480a100860aac605860f04d244bc58087d1043e08945d281a525d607cc0ba42ab826e006431486750142010c1558225034a06a40e782e71816183c45b912f16021f44459822305e63b745d292eb0b46011431c8dc3214237cc79a8d9300c210842b387930f2a0c9c35687b50182035c1bb4ba58c520de433a902d211928966ee87550a220b2a2f2cd9f1b360dda155c0432239062e33a825123fd028602180a11b2204dc2f28015055607cc0c542ab8c460aaa421c3231c3a421418181cb04ea210a448c6231c7238ec848863303e60c0c0d281a7039609d4191884385be4c922f2cde7267e4b9c307886923024c443078869174a4cfc0749269201115b63aa8652814302840ecc0431b2103fe38987928143028402180ff26d204dc605860f225e1f4410f822503b207cc103851901ce0ecc7cc83d51d09076631686230cea20c40d240a18086076405081370c460ace605912f043e089400a8b85034902860ec8043144a028431b86110cea04dc605860f116e22d48978b0110d222cc456821f0446089417982b3181644bc10f8225026e128600a931e814328940ec8675008604dc6838c0b0c1e22dc45a80a1225e2c0443488b3115a087c111822505e60ace15984210ace2e1425092df002a068414987930f2e3efc2748700894342dc85d80150eaa06847d4829323910ace11284390d0219fc85b90bb002a1d5432786fd039e4c1a050c04303b22894605912f043e088c113822b014208ac6058b01117a22dc47986750bca107421084530ace15b42b892630a220bcc3ca87930f4a1e5c39f86830566128417b846f112221422f2c22b044e302c58088b711e619d409b84391086498c28880e905e638b48b585e49c5b03a49a790068143302c897822322e2114c9318511014134de3aa86fc9a0f19d409b862723ca00145634ceb843e08948b481a4958f2e141554a2583b2010c38749198eaa458a476c0190c52459c14283a50ebf12ec919470f970a04dc00c862905570694112911c83b319d409b841701fe188c31682ab26d2076412581f325020f7e1288015034e069414f832306ee1874300860b02fe060c00584510119076647681d887bb14ec08542ab8c5a04dc311830326d216f40ecd07d0c1e21a40ec429989d23e920f5c2a3264103fe1558de6808704dc11a80ff00860c0c0f5829921c2428c11e8f6107ba432c3078869197e0f3c1ea8eeb0022081c06a805887bb04dc0f580ff00860a6400c837924ba0ce214cc23505320f749b4862d0cea04dc31187231816183c45b912f160222f43e89115106224641da845307be449c35e820504021c3c3da875f158e181c98a49198c4619d431688310a221c3c1ef4831800a1872387c1cf040a08040da82af24da107c148830105f60ddc0c0817d02190f7e33a81a7034a08941918d07044210e41798e171c2608bc148829f057e0dda1eec1370606188c1ee8f3507be42049b5860f08a621a48b991f31d850f7e09b83030c4605d41eec45f26d6420400c83d19816183c58087d125d50a663168675026e08d418186231c6238b4846823d046e3d2c9b490b508724dac605860f116e114c8978b01117a21a488a86b70842341c35f822504561a0c00a91730b32069476c81cf197e) (q (ReplayFast.packedGroup 6 0x1e7a476c4df09c613fc99690af047a44947b6479b87d622d445688b711e6302c897818b008604dc179879b0a260a3c14890d705260abc3aa873d0dfe2286288885189c613723cdc70f18162c042108567026e18a417988b711e644bc021879b043e08940d4879f89be138427d84ff0a224e1495d87908f37302c580841d0842170445e80430986086419786890b320c3c09c82f70aea2284428470f87d622d445688b71166302c897818b008604dc21a9237264e475410f84ff046a39bc7368251224a42bc11e8dc88cb70f147fd43eb826e00540c5804307d6480c8684251839207340f7825089b717c43db43eb87d6447c09b862903163994733821f0446089417981a503520b9c1488251158e42a21f5c1370c52062c7328e67046a302c89784db044208940d281a905ce44947b3823d21520fac0e644db846a302c897813703163994733804306fe0bcc9268291001a0a7c1f590a9047a01847b343eb839209460f6825084d318a411281a9052610d434091d509c61c02128c1eb23f50766314837f09fe0e9c1f783ed22464dbc38b84db0f3e30ba0c5c04306fe04dc33a818b0c464e7a0c5c137002a09a4021818b181644bc1118d9105e6302c58088bd116e23cc307886903b219d412886370c720fac476425185e622dc479860f10d2302c45e8b010cea09441f5c4390842159c3ca87930f4a1e5c34184e109be144427187390c8a0e12165d2b90495094609b837f0cea479417988b711e607640f58291051e0b7c37e87c30f6a24643aa90871c424c2c1bb422b8b1e13820c5c18b04d236420c5c2690086076433a818b0c6e18e48418439181644bc580822308420bcc2b3822b0d5a1e520c5c269008619d41bf813723ca062c21c8c0b225e2c04111842105e6159c3c981eb0cb5062e02181d9026e19d413490832616302c8978223059609443da818b0d7a12d491942cb9c36386417981eb07d60a3a134c043026e09a400a879b047a302c580860f10d208d416588c30c22302c89781d906fe04dc0f58513001a018409b8c0b160244bc1e288b711e622cc33a8f470eaa1c3c3d985670af6108c3d184530f1e1ae417986bf0442193c11291828f671e3432dc65b09bd0b2e6058b010c1e21a4461813706fe19d48f2879b047a302c58088b711e6183c3e8823503b20f1400682cb00c21eca48cc7a50e721cec28882af09c223563c482908f6719d479f8f470eaa1c3c9d486bc8e1f1e943d987b50e721cec0b891bc859704dc1bf867523ca1e6c11e88b711e622cc6058b01225e08d40ec89191e8e1d5438782f304420b2c28888d5035a1cf248cc48d22151e6e09b801518162c0445e88b711e6183c434823503b204dc5d2879b0c6e18e4476843926d61084229856712321e9427084df0a22138c39c83850eaa0f4c84948ed8c1e1f441bf88ed1a0f341c006479b826e2e9445b88f30c1e21a46058b01046a19d43cd843926d6108422985670d7a138426f87a50a22138c9798739070a1d541e783d30496424a3cdc13706fe00340ec8ba5116e23cc45982350cea1e6c68391c10eaa01847a34d0780c23cba3cdc13703b22e9445b88f31166183c3e882350cea4eb43cd88ed25ba42ea3cdc1370cea302c580912f116e23cc45981d90f36421c3aa870f05e6088429882ca8e1f1c3c89b8290974b302c89785138c4e144a476d3ad20f909a602188ed04d12a2e153828e923319d435c91f50f1923b609b801503b208f46058b010c1e21a426088c38872374a260c37f22863d0a134c2350086076433a813704d2230c1158639026e19d40ec823504d2230c6058b01116e23cc1bf861d0982072497981990a220a3c27085670f12108c22986bc8983420c847936b08be114c79b86b722be130406b9232918722dc479860f10d2302c45e8b010c6e1e6c84190ab08724dac22986bd0d6e498c12587a50d7e14441e786830e721bcc1c2479b8c6e072497981f10f36144496583ca8f371adc6de824a8e1f19d435e86b50f2a1e3c23b857b24660d943d143c586fe4972134c67506fe45e48f286390457420c847936b08be183c2298f3710d245cc8f98ec483b30764115870e83b308ac09b837f0cea18a430e80190e4609a460581d9225e1ab410f8223044a0bcc37e81a884d30a9c13442a986fe4942134c37f09fe0e9c00c8629255e1c741779122845708d409b837f0cea18a430e86390c6e011400c83810e46302c30788b7116a44bc58088bd0fa2445445988f3115a370c0ec823d046e0aa4112822b034a06a40e788ed05261ae43d287b504d20f1491b841d0842159c2e084e10a221ce439f87bf0eb61d643aa8919076611541ed88c30d0616649be8d0d22e635121e2d34d0f360f143c4844f036a137c22a845b09c61bfc38087bf0eae1e649be91251a750aa611a81d9026e0dfc33a86290c3a302c580912f1b8622f445b911504420bcc97787b30f6a0aa40e7879a9233246417382691ea228968b9915f01ae085248cc629003206a413e8231224a3d4469584ff06ee0bbc38e479ba2d606d2154c13706fe18a430e823d008a006439181a5034e09a43cd82a906460064117912506fe351c1bb925d05d20b7c0b881088f37006431481a5045e069c19191251a7a0fae14f8376878b44947b441d9826e0dfc33a86290c3a302c580912f1b8622d445688b71166) (ReplayFast.packedGroup 6 0x8fc11a8629181622dc58088bd11660aac20e845908a61a444718225034a06a40e782e7144a07621cfc7550c9d07663918d231e6e076432787551e750aae45a88ad116e22cc00c84350f36449479d93271e6d05d609b81e5055605d2159c3cf0cd90946605912f160230dc12842ab83e60c0c11a86230555091e147828d05e60abc88d4175826e0794311818b0c1e21a41cf817526d6114c22e8247257e42320bac39f031604dc0f2862302ea4204123c23f056507960ba818b0a2e1e9c0f2843926d61174123938309e9091e9b5845d08a622dc479860f10d2302c154823509ea4d6c28d921d1e9507963d3818b02ea145c45b88b3181630dc45e912f026e432470a8e110d8207947088e150c1e1f4411a8247216a11742ca81f10b470b0c0e244f5a1be18fc2d141e58d324e0c229845d08c2079485a87590c7e13d43264247846a22dc4798c0b160218fc0e681c9055e073c5ee824708391e9e0c581750a2e183c4348c0b05522c0489788910f4e10e49b5842108a624649c18223027240923d3c8b71166302c1548c37117a44bc09b90c91c2a38448408f410d8208fc34b86992706087c3d3845d086a079411280150eb201844254891831605d428b860f10d2302c1548edb112210e49b5845308ba24649c190de9123302c61b90c921022244360823f22b9246611a823f1e6a42849ad8bd2912322dc4598c0b055230dc45e912f026e432470a8e1121023d04360823f00ce1a649c1821f08c210d40f28225002a1d64425c08f0c9e03540ef8ece8a3718fc5ee823525ad145e09b8175073e224400a818b18160aa4580884b0a361074210845d0ae2486498e8517046a4e0a28dc60f0fa2302c580851b0872246228dc4e70a35212e545818b18160aa461b8b0106f618fc5c28db908a6492428880e910964e0c8a18f16909710e48038d851b12212a5c2c63f116e23cc6058b01046a07240e681cf055e2f7420e867f0872302c61b8b0108461a542b887bb200e36141234a8b981644bc939491988ba4c5a448d269073d139e28c9372873f062c45b9115181644bc0ba839f07c6183c43480e909cd1cfe00881a889cf3fc496f8f74873f04dc00a818b116e4454307886918160aa461b8b01225e05d409b839f047e087c1128db908ba139c68d80670e7e06940e7920703611cfe30a800c89cf062c6058b01047e30dc897821f1b72114c11182f3044a22dc4798137158e184430986272492139c37e8b850341139e28887a5240e1cfa1cfc18b0c1e21a444884e708ba0e7a273c60f0fa24dac273907c91230dec92e484388ba10722f0c5e10921144e2ac812282eb144c0c58c0b055204dc00c862906f200340318175044a06940e781f310861e7c0308f34908703a43cf87b380c23c320bac01906f200340318c0b0552183c3e888bd160244bc314868b043e08d411f8459060610d41d283cf07e205d49c880e919fa3fca3cfc23f2345144e0c58c0b055222dc4598137003218a41bc800d0a2608940d481a5039e018c030879f01d23d7c360864f054e1d547b1479f9e2e0a9c360864f0eaa3c6a289c13700320de4006818b00c6018460588bd160244bc10f8459055222d445688b7116604dc28980e901ce3bd2289cf5f264e49341538f6288231e741fac90b10ad0aa661b8b01225e119412182519b72087a0c5c137002a010e12882a90c6218cc30b81370c46062c0218723181622dc8978b0111e60fd432d87b3185e144a1fac60f0fa20dfc48c889085530aa409b82510c46062c02183f50cb6302c8978b01044208940d481a5078a081c1028201083e1e7c61784210ace07ac15384df09c2154c091850f0c0210441bb479f826e0944311865b0316010c1bf84170e1e1e7c00680611085246600693ad00c23ce23bdca8b21ad0aa609b82510c46062c02187b30552302c580891907eb0fd415487b3026e09440c5804311221dec9b5845f174a210a48cc65b123230be1bf843922863d121fac2510316010c09b837f0c46187420b83f5174b0dfc8a143f5a21644b4298858507960fd424b42a9826e0944311818b00860dfc154865b078a450c78c465b847a2b1a154c65b0c4607cc94083030396069415481a68f6704dc12886230316010c20b870f1816183c580879f082e1c3c3d94919827210823d9c7d10c461ecc97591251087039478247b381ca3ef23cfc60f0fa2302c58083c5202a4bac99e479b89fe4752154c347064609d416f825b06ee0aa46d2477b8c46387c84281f3034a210c0d3470f8c4635fa128c137002a094439181370086062c3878c0b225e185c58088b711e618443cd8221044a06a4149879f0a2710842b381eb0a261dec27087b311db0c049dc479f916a22b445b88b3181644bc21c92370d02144c69b90d68f37094409b80430316302c8978617116e23cc179877b8e46144c14782910dfa0abc9db87a50ef64eac39f470f802a185c387837f1816183c89787d1001a01847b391df275a42a431f90e68e1f0bcc605912f03d6144c26dc28f05221bf41f5d3b70696136c3d1425184a2302c58084390842183c4348db50085094609b8015181644bc0c5804306fe04dc3cd8223044208d411283eb1c3a387c128800d210a018411e8f4487d708d41f588b5115a22dc4798c0b1602062c02181370c521c3c0d484210526159c47681cd0512)))) (q (q (ReplayFast.packedGroup 6 0x191430e80790e4a0f3c6c5889313ca39cc33a8e7119ae114c21188890fa61f143e18c530f220bcc110822924d6378266bc643008a32241e492570f35314e738837b008a18242ff85f708a6125c211802711060f2c46984d90d32164c11f8e030586366a4f2c37b00f21c9432180450f921f1430485f70dce1b845978cc51cc6187464484d90cea125c01383ca912701e439287c90f8e1f1430485ff237a1c5c22892ad1ce61b9c64744d786e60d8c12b87c91c4638047378439047e2ef2113c64500f2152c1e786430f921f143dc86090c0a17fc2fb84d7165e22ec45a860f112623248c786830d0a10d4252893b19ae089c62984390876108c22985cd0bde2f046448a731c1600bc8e180d303b203544f24c89808a0dcc1b78c8898a7190c1e78b2f086a24ec3e487c5198a01145458e0f07c20e0c6808caf00420f2c28884d9239e391226bc3cf0c86011430485f709ae10d434082d118a63b6c8b38e0f07c2340401083c90c3a19d46e1516788722d2430787d3231e087c2118c9511c6387a76dca8b1692183c21c87d3231e382c2118c9508ba387a629c7c50f86186c62944d7a2aa135a644c3c9181b008494944d78c8a0f3c30485ff191211448de916709c601143e387c30eaa1bd4728874b0e9214446068e452356135a606c7c90f8a1f0c26c8c0d0f2132263258645079e190c02287c90f8e1f146448b29117624ec4498a8b1c1e0f846808021079614448e78e4504e2136438b8edb1ca1473e3e387c509ae37248e4c4e30e2e393a8e0c027079146f600b922c9b2f054c8c1880499af335c21c8cd8885310a46cb4c0d851230328c1c80f02d1460600983a4a2e700ac1e450b7808a42dc1e15171808a114c85b8ac6927724ec1d24c958f921f0c10f8c95084545ae45688b4a2d349ac727493b86e60dbc49d51679c9e458e3ef8e4501ce359a8aec41f1bd144de20f8e00a1c31f143e190e0a25b474420e511b83ae06ca873c2c3021143863c6878f0ace0bcc8e950d1879e1f1c3e28b2f0c9219145a550b784ba0f22857c019001942ae14b818e9adf493c6b750938dbe1b8473582711ca942167288e4f205b1b7c3074f6da2de20e26afcd6d1c46351e6a38e1709da357a7b4c45316ad3d3e43183849e8b075c0c691db0365231e8e688c69477302c8978a3a9e7f0abc149828c9e471e3c3c68edd860a164a0fbc1f708393b6e3aa8e4e9cdb0dec913800d224e09723e6c0210f99315e62b8e2a9ccb399c1e98e3a9c6301143e487c306e60d8c12b8255090e1aca716c0450f8e1f0c1dec3bd0e91388636f86e1032e398a70ac3d3106d38463aa87389c0b49f41c34de7808a1f243e1847f0d6537763e883b084bb0dcc1b18027005a09726e9cd8b1ce12ace36f8ab29b9b18142ff84d90a09372637084e909ad370e8a684969b7b08fc0d94db9a25e2c0411188e3084536d694a82209a37011468d4d9f921622726cdc16d008e49c26c9c067028201dc05e4d9190c60e226c4d133107d0f0e56387c90f8e1f0c1e14d858d1a2f9a39dc73b104e22ea6bfc7550e7535b66a392751cbd351e27484f31ad9351602292909a77090c6a44d29810e4a8a68dc2c305ad345e93d818c9a1b22dc45986529a0f04140624c5b88ba30be8e7841c983b119422e8d2c97db090c11f8d2497bb330410f4bd3804a4492447c7c90f86223a5dbc23f22392ece3a48e50974b159c5c6c2f30f212e160f887a696b720cc7354ac791c61f243e387c317ca1a345f64a8b9c9238ac1e98e0e950344bc3738c0a94772f0c1114a258d1a2ef2448c0451121275e3e287c312370e1c4338b011233108446fc5670f1922460eb81e3039e37fc3d38d0a911f212c51f8b5a9097238c3e487c3170e1a3c5c647a7803e07223cdc89511c623da3acc88f12351d5e3e487c318b6238c5d8868d176d0efe01283be8b2b0f4c2ca470fa5320ec2348c7d3044516565d983b08adf36dc6ea8dd9047e225228dc37313ad145e0308c1c89eb0b943ba44c18bf617cc2af85592479116600c83a4889f2b540948a8085af00b40e640a1826e005405042ab8d824e74343426988ca0906121825083b3349c694860c814302840ba818b026e302c154824103b2188c563837f1a0d07660c58c0b225e04dc0ba80a10482088c179821f044a22dc4599115055230dc0ec84c10d821a5c3d28269039e06940d086130c4e1bf2134c1b10e5a193a0ecc137031605d4050824118160aa484181d92705090660582a906fe08fc68341d986fe237a050c18b026e0764128845d08ca028400c8629158e4e3a050c18b026e006434584170e1e076409b80190c52302c45b912f222a087c111822505e606940e780a122d606c2050c1d903160944232813702ea0aac9c180a083b307640c58243047e090422e938e848304dc0c5817503b2116445a88ad0c1e1f446058c37117a2c048978239048208fc00c86290d16105c211841d0ace10d421d843723aa0e942f4879b078a138c27b84fb07fe113c134822123d20bcc27a81a70352081409192b50f221e9434a867b0e021bec18482d70eae178451d817910be16fc2b7913b1fe513d614993850e021e4433d87a50d29113e227909288b3302c45e8b01048608fc11a80190c520aac20e845908a611741128f31034a06a41738a2483b3105c09b817503161a2c00c870f0486) (q (ReplayFast.packedGroup 6 0xabc4198df1036e08d411f86b91c990f5e71581ad0c8601143e487c70f86182430285f707ae124472686c100f231546518413110a39443a48511075e21b443888ab186e17b491881cf046a08fc448c7a71be12216392872b12890f5e30485f707ae124c3adc675224d0f5e33a92c91be2079692c873c83871a0410f41ad835a012402287c70f8a1f0c30485f706e60d8c0e1837f0c3a19d424881e510661d2462982570f220f0c65641e583ca18240d685f7008a070c1bf861d0cea1244024837306c638ac72683db07861d6c68041e5835a18242fb804503860dfc30e86750922012432187c90f8e0f5c651919d110a38ec73283db03c922163e387c9194601e41b983630786238c12b82c3183230b4179888487af18240d685f7008a070c1bf861d0cea124402483cf0c862cd41e983db03ca23dc36083d68eb7453412d43d78f8a1f1c6548e1f1a1619f449d910d00ea2e220f2cae508ba350c3ad8e1e838706b402483cf0f921f1c3e286090c0a17dc0cb853b0e7a19d424881e5197232f40e18c9d0d1a393433d83d683cb18242fb849103ca315a39ec7c50f8617fc2fb8f2283cb190c3e487c716821b041e18079194649548ce873103c90f5e2fb81ad0c0a065c29d8049008a1f243e386090bfe0f5c2288943191a321430e92cf0cea2cd21ebc5f7035a065c02480450c120de430e867509221cf41ed83d68e7b1f243e38b351c6638fc71d8ca30dc61a46471938287af1f243e388fd1682443c44942d1805a0f2a0d6c5bd03590ad60739200835b06b43488e5d0e7a01241e78891056a00b49738dd2856b0dcc1b18257056a0f5c8a9936b086a0b4496648918c861f1c1b9836f06d20d8c37186e11ce239bc419926b04ae08cc6ec820f0452224457746918e7a06b402483cf0f921f1c3608079113a23ec34888331cc60b0c3998c2c8d230f3c02481ad0e7a227447d86c10d221f243e385ff0bee20cc9348593112a36c247dc6c10f921f1c1b9836304ae2f9411f87c90f8e0dcc1b48df50dc2380493582331b6e08a45cb489d808a18242fb90b7092e009c3609171181622dc61b88b32462193c11a81cf039208fc6fa80e91b064dac92292cc912b15c4661473d879e012472681ad1c8a1a446c58e508d231b8c05041ad8b7a01241e78691112a0284726802b0315028602286090bee1b048b890b7092e302c45b8027186e22cc47983cb2462193c2888235039e1cf40e481ad1be24dac05048958b7a09c444a86c11ce116f602285bc912b01141bd82710d2222dc4598c0b186e01241e786090bee193c30e81cf0cea39c48b890b72462125c11a823f004e0724701469184e20dec02483cf008a18242fb86910c3a19d473890b7092e009c94848418cea39c2348c3cf0c860dcc1b78691181a0f3c6a24691969a1cc429888408adf190c64488f687af01143e487c308a62b1c1e486b9004e00b416bc8591a850ad632187c90f8e1f145f58be5112a19ec33e8c8908a607da113c0450f921f0c33a82b50d65012616b804907ae089c2b387c50f861e446c58305083e380c9358755226d0b5e024864306e60dbc10783d70c9619141e780450f921f0c30482d70792335c47b80270042495c07186b915fa23ec4c842d78c8a0124321837306de083c32587c906d208cc57683d7079e0d8c15a8257045215ba15ac0450f921f0c1b98363091a19d412a86b480930f5c3228079044e170c2a5864b079e190c02287c90f7218242fb837306de0da401683c900920b5c10b823321a20724576859906320ad44c8817b095a09b444e85ef115e242c5e0891d0f3a033c3aa80970f561a2c24b42d787ae0f3c022802d07920dec30485f71a360b5c1eb83cf008a00b41e4848d1a3608d422982270ace19143e287c30f220bcc69d8e4d0d321a4446d4d3b8f8a089c2b387c30f220bcc68d83d7079e011401683c9091a08d42298645044620ec41f88d3231e1a6420e84350872116470f4d1b9a360f5a024c049079e0f5c016804507921f243e186090bee34ec007805701aa125c76dc6750d6934ee0078049079e0f5c1bd802d008a0f2430485f700ae02c416bc4970d521872024c3cf07ae0dec016804507923b6c0e582d70092003469d861c9db70f3c1eb802d008a04041e54dc38e4a04da69dc6090bee1aa405a849687af065c1eb4d11846a45d469d4ce184862f1a449cd430eb7366c685461b8f921f1465286e722a50f5e3e282270ace1f0c32280790f1a186c33a88930eaa1c941eb8e3d1c5649ac09b43d78c3619d444983db07ae0f4c32280790e4a1cac3ad86090bee12443e282270ace1f0c3c882f30a960f3c32186050bfe2d2445b88b50c1e1f4c89c88c9231e338468888f5026e088c22c823514e645d40ec4d11879e2a2c8c08d0099c301e42e187b9086a338466c8e4d0d06485434387a90b320c6442f4ce191ea1074111845d046a45dc6a148938c1217dc248864500f2089c2e1854b0f921f143dc8ce11ca238fc738919d07ae456c65284350b321f64457833d123a1eb2113c64500f2011430485f7044e1c9444981971ca238fc1e983db1c4e34441bc861d22b619d421a8e71092246743ec8235048645d46a74d9b80364492629c3cf09b2163c8de841f22ba0f4c6f649e58022222a449c64500f2089c39280450f8e1f0c44992b31ca1224e1bd8227008a) (ReplayFast.packedGroup 6 0x6fc61b88f72462066411a82330c56223c1cc868118e108e63e387c510962e2410f912f18161b9c5c54049808a1f243e286090c0a17fc2fb837306d20d8c24b825b07861b046528bc704722fb40248c71086e10ec21c868103b2223c420823301c618a44ed8189019e00b43f781c91216064c60286f5062a1e72024c6c107861f1c3e286090bfe10d422883d71a92189438b8049071a1d5a30dc60906e60d8c12d85f7092e186c1218a868c3710d42a8c24303ed145630485ff08a210d41b9836304b601143e487c71a8607dc8c8841d10b20bcc44091610a2a399c31092810cd64b146ec45158c1217fc22885f7092e1f143e185150112184c3c745159a8610d42b7838d071e454c1e6c7c70f8a0f34587445b8d02358a1e6c7c90f8a1b7c37083cd0d82119488983c2879b39c41388e5c877b117c61743af8cea1e320c4c08903121d6c22980450f921f0c36541159502087a044c6090bee12441e6889d031206b432187c90f8e1f143e187b90c0a005c30d8413237a0e9427184350d2224ec6858cdd075e115422f845b0eba0ef46368c6b0cfa1e645b88089010229f44e68a770fda1fbc960891323d622a43d588a5022a1b7c28a8551116d0ef632186090c0a104c66e8017074a10d41d7845508b61d7422f8d4300c20de43e287550c8e39c41de8b25077f0efc89243bd808a1f1c3e186e7116e44e41de475d8f921f1c3e287b900f2319c63287990eaa1d7490687aa8d231f243e387c5166a38ec6338c650d22315230dc7c906e60d8c30d8893166a38ec6cd8d2d04b611946704893805e005c4a188930f8e1f141b98369128a19fc33d8b8b195208cc3238b370326301c1d886eb0539251602287c90f8e1f143e18ca3194a1d543738e71181622dc58091390e92144489d49438f921f1c3e286c108ba328c65286810dce302c61b8841246123f63e487c70f8a2cd471d8c8d191e31c4348c6e70d21186e30d8b351c760f5c2328d9b1a590f5e3e487c707ad186e017861b075e224e22f8892875f01143e387c322a6107436f88831ce244e43a48511075d186e3e487c70d8211741ebc61b19450f360c483d7035a190c30486050bee38f41e68413128623f42488e6f0d82117468887d89287190c3048605079a104c0c483d71c7a22743e487c50bee250c2488e6f0d821174652868110824a7c91849438c1217dc3ad8d9b09250f361eb889d031206b44a183cd11f9250e71e87c90c1217dc2488e6f12771b0422e8c5491fb38f43ad8453185d22760c483d7035a190c3e487c70c1218142ff8451081624ec288889d1c4610e4626829b189e1b043958e6f24be39ca44ec6090bfe11443028643081601143e387c3113a23f449f86df0e924ab249fc7c50f86302c8b3912f0ace2e34110493b835a18242ff84510c0a190c20583d7031224ec1bf893f113a10e470588fd128a250a47ec7c90f8a23f24a2c0450c1217dc1b983630dbe187495686751066124412b87571c3d250e45b9167227210641d7489d8f921f1c3e2837306d231346288c4f11f61bd43238b69113a2fd249fc37f0c0a1824321840b0f921f1c1b983691c7a388c21c8c4d189e23ec89e864716d2352458d823300c20efc4de493b8c0a1824321840b0bfe141449d8e23087235b4625493b9c4222dc307913910d20ecc71992fd1c15243e3e387c50c0a17fc4d74909a4aa119a442c43911f50f5e0d686430f921f1430486050bfe0f5c44287df08a2102c47d88fd8cfe1a0463348fb8f921f14626867d18a122161eb822906e60dbc1b4836324d6373c0738d548d9719d4364d0e1046a1ad21ebc189035a01141eb86cb06fe1f7c30e86090bee302c3078b0110d219d424886c91186387a365c3d70f8a06243e186cb181644bc5808221174a3252365c3d7035a18242fb84911ae61b2632186090c0a302c897821f046a2104209875687af1f1c0c481ad0c8601143e186090c0a17dc1eb840b08260de43ef861d0cea124436486c100f2210410f883b1166234c32692310e4a46743658748908301141b98369046a212c1198b8522ea2fb2364ce5d0dc6065c73843d7835a1f243e387c50d920f5c63588fb18cd0f5e02287c30f8e06b43e2871907ae221471f8749031223f436088fb0cf6210462748fd8f9218242ff86cb08a2382c21c8c4c8d9306b43e387c50e320f5c44286e503121f2430485f706e60da436488fb16de08cc47e868b08ba124462a48fd8f9224fc022861d1082313422c84390cea387a47dc1ad0f8e1f1438c83d706e60da4360864711f62dcc58a8b2491f722143e387c50e320dcc1b4867b10822da444ecb15163521063e380450f8618242ff845106f21874365874910811b2e3ef86050bee065c29d46c98f921f1c3e28c6516e231ac36486c10d9619ec6278089010229f44e685a706361e74484890f12264b043d580cf0b9244f2442c7c90f8e1f1430486050bfe17dc39187310e4a31846328c6b0a7619ec3ef8451189d0f5e3e1837306d22d3458a8b74831306b432187c90f8e1f14304860506e60da44428e5107ae1b8c36f8e451c9e1f7c93587190e2e383c20582331b8e0a4c271822903122dbc44ac64716e10f5e71583d708a6221472888b7227222cc44a875b1c9922560d686c100f2193439583b2910b0f5c2298e2b035a38b402287c90f8e1f0c43b91cd0e96))) (q (ReplayFast.packedGroup 6 0x8a4452821d107e20e4897918f22c2045460588fb03221bbc4548e4e91f71f0c3e286130f1e0bcc158883d11c604fc15588f704520874897878d0ace20fc8c7811518160da41b98233114a1f243e386210c4a4b1c72786c10dce2e5a08ac36906e608cc09f88f704522294471845d084210e433d8e0b0c4a045471e48f79b8e11746e2483d85560da41b98233027e18242fb849105621f243e285ff107a2e2c65286c10cfe31d42288621182520f6155836906e608cc09f86090bee124415885ff107a1a0441a8451071e188447b8c12907b1f0c3e286130f1e0bcc3c6856705560da41b98233027e18242fb849105621f242ff884b170e1b0433d883508a2188441e48a98c3e102c9638a8b0d822dba452c7c90f8a00fc3468b98913b1364144871a912b0a243ffc02d0395191e05a800c8557182409f85ff240a188c313862905621f243e382ab1c1e393c72486c10c8e224434087ff0dce1bbc5cb819d181d22467248e4f1c1e1f243e387c50c1218142ff8ccb165e1d542058e5104e2391428284e9195d1ffe09f86291c1e18242ff92050c4e393c3118e490d82191c30980450f8a1f0c340878d0f1e0bcc3ff88b5181622ac897864d043a0f8411a823f112234023ffc13f0c4639243138e4f0c5201143e487c70f861d5437a86f31ca21d246e68c09033a2e3a323c7c90f8e191c6468b290dce1bcc3258f4e8557182409f85ff240a188c31386290562184c3e487c70f8a1f0c1558e691c3610e414d84112126362c735878d0e7a323c646882f0e563734641473d8f861f14309878d0ace1a34324d18908351046304813f0bfe481431186271cd21f1c3e285f709224b1c63a841d18e6463c373860e8557189c314813f0f921f1c3e286c1055610e471180890822332c3aa83192559104621c86290c4e388c09f86130f8a1f0c340878d0ace0c6495686df22cd0c66309813f0e790aae36080790c1204fc2ff92050c46189c31480450f921f1c3e187b90c0a191c6468b2905b6192c626840b0c92337c1c28c7b0a8e167c1558e730ec21d24481910918e2173422b88ae85570b6c3d4872505560c641358410870b388c30285ff09c614141c2827110d239cc392860e8c931f243e38c8d0c0a17fc3aa882f0dce1bcc28288b504e245bc1c28e26856304fc30980450f8e1f143e186090bfe39341588e670c9239c43a487ff0c52189c9028e1f1cde10e4323878d0f1e159c6e682f3105e19f4474482f8f921f1c64686f318f5191e3e487c70f8a323c596864719251ffe1588dd90f8610dc30987c50f1e0bcc11492848c930ac473387c90f8e0dcc1b486490c52189473787550ffe20bc340867b112708cc5cb482f8c920ac421b8e670c52376445a88ad0c4a39bc3aa87c70f8a2d2c69b818717e22e723ffc2b1086e302c580813f1c9a184c3e287c3123119261588e67086e04fc72687c90f8e1f1430485ff1c3e114421c87ff0c4e39bc3aa8c931656323445a867d0c9245bc5bf8385033a1be460047ff827e393470f84390c1217fc22882b1086e399c3e487c70f8a376431588b522c245bc89f838709c6434438d82931032063c33e864b191910de09f8e4d0c261f243e387c50c1217fc1b98369086e39bc31286271c3e114421c829b0ffe20bc3928c93191a19f41198b7e905f04fc3098e710e7b09c439e47ff9c3e1824302837306d2102c73282330ebb23ec5b444378dc21b7c72e8e71106649646ff42b1827e393430987c90f8e18843388e1f079e10e44eb413f827e0ac421b86130eba065c8d980450f921f0c30285f706c6379c35986b5090e14ec718817124aa1ffa3f7cbc304391eae1148de0827f0ac421b8613008a1f243e18e5d1bce1acc35a8e3308a608d43f787ab06e60da41128233043e188c0ca883b1caa434409f47ab8fde10dc30982b11cba379c71987c3008a1f2435986b5046a114c3d58e21223a08a46e786290c46385c70a8e548f5738cc3e286090c0a1eac72f86430c4a189c2058e171b9e0f4c1148b728fdf10dc30982b11cba379c71987c70c1218141b98369105e1eac72f86430c4a189c119840b1c2e373c3f783d3045219ec44a8c32905f10dc30982b11cba1f243e180450d6a08d43e28e2114751fbe71987c90c1218143d58e5f0c861894313840b1c2e373c1e9822916dd1fae01f87c90f8a36145e547ab9caa187c72f4799917a1a1a1cfc4e30e350ac630987c50f861e343ae8197086e184c3e287c30f1e2bec3cc82b11bea447c17984370c2a088c1108243045234e46e78069004a26f2158c2f30f321eac158861f0c4e22d46059161225e03a40228da31b0635f41149303031a087467781cf046a1e9a158c2f30d1601143f588b7181622cc89780e91b462a246c18da9073e073c111823505611fae3118c0b225e088411491348f331e6437187ab81d236c23ccc7c90f8e0dcc1b48e630dbe397c30f86271caa08cc6e786c1045201e43928b968ebb184c3f546918bfe0dcc1b480151686056c1198094886f184c41743d780ca1124217439980664b820dfc23301150226360868b0c1217fc2fb8417092202240df845d11c604549028629193623f208ac7c90f8e1f141b98369046637141148b99022a2e5a0dfc68b082e022430485f709221b0432186e50f921f1c3e2837306d2329465186f30dce1bd464c8c0b180a) (q (ReplayFast.packedGroup 6 0x11441ce825d0162016495389e883c31f243e38671014200fc15881970d1e076408a813f0c2a1f1430485ff0bee07846288c59176a11441ce849704ba191a0f0c2b1032e1b0415580a1007e1a3c36181d9022a0eac09f854b03c221f4481821d0c4a39a41cbd0930e79087609f87c50c1217fc228862b165a1b9416d876483c31f1430485ff0bee0f941f4838108a231d45df8b2d092e02c401a89d4832f02840ec8115075604fc02287c90f8e1f143e186090bee332c6528b47092e0b6c04b802703c21c8c3a483b70ce2319c597854b1c921d8c480887b043a065c647421d894a10e41f241e18c1204fc2fb87c50f9202840ec8ca5092e1f1c665803f022a0aac2ff81e10c4a187c2288c8f255a1cac65d8457221210e45978e1a83c3009c04b87c90f8a065c647839f0f8a1f1c3e48ccb007e04fc31592ad0ce21cac1db8cba832f04fc30485ff08a20e3c3108b2f043902860ec811505560ac409f87c90f8e18242ff80a108a2065c0f0862b0ce2145c03c85050a8e323463883b719061cac73986e7072d151e09f8439255a388c36f81bc8a0b01143e487c70f8618142ff874904e20edc2828ca318e2326421c86f31c45145e33e867b0c1204fc2ff851683c30ac40f081d9032e19f433d8609027e17fc050851788a20a6c230c68f03ed078630f811506321f0c3e286130f1a159c03c81970c1204fc2ff80a108a2076415587c90f8e0dcc1b481e10d024ab40de87251125078603c87c90f8e3234594841b11022c048b78c0b0e4a39ac713864b070d065e0cb80a1027e39440f08457856204fc30f8e490d8201e430987c90f8e1f143e1878d0f1e115c37187330e621c947228c2d113a32e222bc2b1027e392436082ab03b2045402286090bee302c45a8c37115648c411a84570ade125c01381c9047e37c222bc13f1c9201143048605079e105432887a7232637c20f0c13f0556371c0508e0f022a1f243e3862b1c9e4214338883d10d20f3c3778681070d028608a82ab027e0ac43e487c70c4218940f084571b8e3924727883d063239443aa8b4511f6028222bc62503b20aac30987c50f86115c6ef878d0f1e159c17982291b12088222bc11503b2078430987c50f861e3c18287c30f8a184c3c7878d027e01142ff85f70b26107c13881bd0dbe10f444a8e02837b1f0c3e28613037910f63e487c717a90e5e3e187c50c261e3c179878d0ace0e4e6dc8c0a83c3189431081d9022a04fc15886130f8a1f0c360867b1c9239a4849878d0ace19220ecc1150562011422981e108ca0764310839707261b044528d3f071e47021c9c1d9022a0e4c1cfc02722490e4e1cb81d90c4a188415881e108ca114c08a82ab0f921f1c6908d3f1a921e6c1c983f3115233921cbc1d90562238c22981150c2601141b983630fd609741e483971cda018412d421da24a34fa0ecc2b1027e1f243e286090bfe11440ec829b073e1a3464741d9843a18242ff82b103c2119422981150c2a18142fb843903b2386c01385170f350e7e1588609027e17fc22888a5055607844718453022a184c02287c90f8a1f0c1b9836f06d20d8c5de825d07920f3c1cf891b241d0e7e304813f0bfe11443e4837306d208cc1c2c22916f90876304813f0bfe11440f0811505560ac43e487c70c86187c33883fd079e08744528609027e17fc228846508ae1184229837306de0da41b18385241e377c21c839e870b182409f85ff08a21f241c2854716522cf421c843c870b01e4304813f0bfe11443e487c70dd210e4646839f07091ba630980450f8a1f0c30486050bfe17dc0ec8027249237343c645478f920dcc1b4854718f61a041198b8e8a8f1f243e387b90b3e10f421c8c8d105e0b6c2a38cdf252d10fe90f88a6887b388c41786ed0df21a0440c421d91c6114c02287c90f8e1f1401f87eb0d1a09746658b47191e492421c84191b7e388c67c8cc503aa37346f48caf0dd23cb20f0c2b111c6114c08a82ab027e01143e487c519b2371c10e803f0fd61a342e6825d168e0f241e788fb1c1e0784724861f1c9e08b465784f31acd08b609f8e0f022a18142ff84e30a0a0e241388869210907863e487c50c1204fc2ff8451191e10f421f87c719960b6c32181e10c5608b42718715071230444338187117a1a12116c6e50f8a1f1c3e48ccb007e1ee4657871b0a8e0a4c45785ef12061d8439287a9103208b443048fb827e18841f98e4903c6340210ec13f0556371c229811505621f243e3821d0c4218947248e4f0d821e6c1c983f31a0222a60f18c8b16891e6e02283c904ba1e6a10ec2b1027e18242ff8451043a22963468b10843b04fc1558dc71c1e18242ff8451022a1f243e3821d1c9e18ac33883cf073e1a04377883d8dc21b7c72282711ca11bbe5a488b5104645bc0c886f907110e7e3e487c7191a0e1c3738862843b0ac403c813f0556371c70786090bfe11444718453022a1f243e3861f1c920e7c3408b29191a2ef40f1864b04ba34041c3800f10d20874307439f85560dcc1b48233027e187c72480790556371c7078115056201143e487c70f8a223c5cb8aed04ba192c1e4925b043a22d440c916f05260e7c1c4421d827e185430987c50f8617fc2fb87251ca21e34138925d0b250456155813f0562184c3e487c50f861824302837306d208cc3c6878f0ace0bcc41e88e311ee) (ReplayFast.packedGroup 6 0x14c70780b92502371c01f87c9008a1f1c33483cf0cd6073c09f882303c308a40c641d9807e16f205cc0b906e60d8c12b8227017208d46f8803f06e60d8c715818904ae392445884530eb506f60338cda817337c402287c90f8602e411f8edb1c9904fe01f87c70f8a21ac5a48389107a472205ccdf1027e02e4063841e817337c40de8e4d007e01143e487c70c1217dc1b9836f09220764724866b0cd20ff40e7820d0172468a0ecc453007e01143e487c70f8606b43609231176201e45f28c37076e302c3928bb2837b04fc6f8803f0f921f0c35c848d08a638ac0c488b11c9104fe6988df1047a0dcc1b182550f8a1f0c30485f7083e0c14936878f055e19d47268497233e20a48e6912f043e08a45438b491b8e2d5405cc83d22d101466218129150900fe3e187c50c261e3c0288613007e04fc05c8d31259231bc6f840b98f86184c17987c9008a00fc35a8235044644bc6058051027e18243e18613008a1f2401f86b30bee025c24986b506e60d8c12a80b9107a393c3138dc704523caa0cdc1d9191902e630987c90f86011401f86b50d6604fc30485f724ae02e424940518c261f0c02287c9007e1acc22986c8809704ac54940478f921f14424403f809600fc30280470cc21824314841500a2066c0ca821d0bfe0da404a924302b5012e1b483730466011c01f836f0cc2085c028804b043a490c01f80470cc217fc1b78373042e0da41198051043a065e0ad8094822b10e4619408983720422023c03f06e60da402381950465011e09f80471c9a00fc0e786090bfe17dc04486290c4e188c90281991c1e393c72486c1032e22d4455865107c22a2c6808c890162125a044c13f008e393401f86150c1217fc6e382290176022422880610c420efa044c03f06e60dbc04480b1042d02ee30485f706e60d8c24b825b111d02c60078cc8811304fc0238dc7045200fc0e7861f1c9e063440e9161225e022441e88b4811304fc72686130f8a1f0c30485f70922212c3f74047807e073c09f86090bfe0dcc1b480890c42187c3118451046602c402380070002308c04740b186d20dcc11987c70f8a39bc6ec8e1f087208a45c0811516fd011e044862306d20dcc1198609027e17fc31084510c3e00fc0e7804503c210e411683c908a6011c6ef8229031a028620e918f1041011e21c862306d20dcc1198609027e17fc31084510142182409f85f7092e17fc31084510536188c1b48373046600fc1b18061037a1a3c33e91b104ae02ec05881b9008e023a116c29b0f921f1430485f7092220d440b838511ed0786044862306d20dcc1198609027e17fc31084510c3e17dc1b78363241e388c11480a103c21244705845d047107861b7836906e60d8c90782291c46097449f41bd8c1204fc2ff862108a2188c30f836f06d20ab40de41158dea1bcc64840a185361f243e387c517022dfc5be86e70d1a454a044c0890c4e189408a8dd90142387a08ac1e10d8204520f0c0890c4e18946ea80a11c35045601f837306de02243138609027e17fc312845117e2085c3e485f706d20d8c03c81150872483c114800f1992125c12d8841147d028604486270c1204fc2ff862508a210e43e387c501421c6c14981e1053600fc0e786130f86063c410881d231e22f4116868d11be106a116c115044a1a1a0f0c03f039e10dc6ec86bb031d028601f80890c4e073c27180a11bb208a4618913e81430224312862717e2138c21c8609027e17fc22880a1022b00fc1b9836f042e04fc3e486090bee0d8c0078cc9092e096c41a88e317790286304813f0bfe0224312845108720a6c34692d3227d022601f813f0c1217fc0508629240a06640448e671cd2386c21c841105360e5c0de4089807e02840cc8609027e17fc90281950c5204540448e1f087206f40ec86450eb907663e387c5192619f45bf4089822a00fc0508609027e066c30a85f7011232248c58496837b1f243e387c5191e323437a8bfe822b182409f85ff01424814314803f1cde045436081f109ad065e3e487c70f8a10f460886eb199504563e48e231a1e1b0421c83e11899028601f837306de083c05081bd022a065c6ef41bd9cd21b7c5ad4197807e028421b81cf0c261f143e1878d0f1e159c17982291b7232ca08ac03f06e60dbc10780a1086e085c00f862b002604fc30a86090bee0224644800d00c2125a050c03f027e18242fb80a11bb2377c6ea80891912125c30a80610a35028611488b522c24b1401fc13f0f921f1c15882ab022a065c36081e10cfe00fc3388dd51c9210e470d86251cd2424c5a488231add00fe0cb81e10562028401f868f0d82076408a822d087206f470d86251cd2424c12841bd8872188430f8e23037a097636f83191c4d08b61e7819703c219fc15880a10d82076408a82ab027e1f1c3e28dc71c92188430f8e0f1c9e20f4116860f169221a44118389032213a437b8e4519520edc26e41e18562065c3608115027e1f243e381e11c92188430f86711c1e393c1e78387107a218a0f0c2b1014200fc0cb868f0d82076408a813f0f8e1f1430485f703c2087463a8bbf165a324c24b83b701760b6c6438ad50e5615042e4833f0ec623e448987ac843b04fc30485ff071e11420f0c0a1007e0ac40cb868f03b2045409f87c90f8e1f1430485ff0bee19c40f08ca919262d2c5f58c6b092e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12605c80491a4a4a0469f422781721f243e288e308ca1a341138be71a3a35245528a6f08321b9c0948392844f1f244718a24843b0dcc1b1825b0c1217dc24b80b91a3a369c2328243150e223a0f2c09b013207da0f0c0d500ad03be01f87c70f8a18142ff836f06d20ab407789ae837719ec53341ad807a18242ff8189a24a114209fc6f517f904560a98a772582202a077c7c50f86163c1828790808f1f243e2804716f62e5433d8b92808f08943e487c52256011a064c1df0365031e00c81a4812310e470b40418082024433a81e4817710e40fb40918122010420f81ab0c1217dc1b983630922095c0634091808202e430485f709261d6c05d81ab06e60d8c12a87c90f8a02445e38bcb0cfa04fa05dc0b9183a2b946a140a186f242ba020c0b9008a1f243e186090bee010422986cb0921010601f8189014237dc05d80c9008200fc0c480b90f92182430285ff08a2102c70d8439053607dc6388c49046a1a3c7328a7322ea119a020c0c9017600fc0c4803d01721f243e2837306d201041198b8b170e19ec0fb8235109644942338e66819300fc0c48e3701721f243e192c708be1ae41298d3e808302ec01e804506e60d8c0208b85224a0322020c019007e062471b803d017218243028413074a10d48928d3f0082117c11a81f6817700fc0c4803d06e60d8c1128c13002a222c05d9125008203263ad825a817718243028413007e062405c85ff08a2386c5398884814300f405c803f008a1f243e386090c0a19ac33480a10192081c20680bb224a37b41b9836304aa3494233845f10b22a1a05dc0a11bda0d8c1b980b901de0954692846708be216405d40ef814202e43e387c9008a00fc33580c9040e18243348605081a00f489240c9807e1f2402287c70cd20f3c33581cf06e60dbc6db820d0452101408a8de881431d6c1b48373250208cc01f87c9008a1f1c335803d0142032447b82292536223a064c0a115ca00fc65a803d224a350a050c03f0f9201143e3928101720da41b982330cd6073c3e280c91bb208a45c38b8b031a19ec05040c9817200fc94087c70f92011433581cf019221c440e80ef03c23712077c03f0f9201143e38669079e0ec2064c7c50f8644bc580841d0846159c5c6822308b6088201ec02b004600f205dc7c90f8a04fc5e5403d819200f411280b9000200fc02287c90f8e18242fb837306c6095424984670122087c41d883f227244548c780ef0cd6073c05d87eb183a04fe0fb867b178d03be01f8189017238dc69f92c725d632ac20e40c986d20dcc01e8233044a02e401f86090c0a00b400f80252502062471b84131a7e117c020823503ee10d421c84591c35010601f81891c6e02e469f845f0c12181420985f70926119c73387570c361164539403d805200f401f80450f921f1c064802b007e00040d2802306e60d8c12a803d0c1217dc1b7849308ce024400e8215008234b45728a868083010428880450f8e1f0c3a4803f0f9201143e3866900460dcc1b1825508ce02440208511027e2bfc5a088cb11610106000803f01de06940e7804081df00f401f80450f921f1c064c02b031203bc9588c1281232fb416b404180460dcc0008007007e18242ff836f034a010401080e3042a014c228808e808300fc00081a500460dcc1b18255017206242338041040e34fc71b835716b2443a020c02306e60d8c12a84670c1217dc249803f0002069402287c70f860dbc10a8091035a1d2401f87c9008a1f1c33483cf06e60d8c12a84670172010415781b5010620a469682a91c7501061b9836304aa119c05c8041047e03220d6cd2517a221ba09fc60906e6008c0718001000e13746bb808e81231824302803f0f9201143e38001034a0dcc1b782150cd2008c0718009000e17fc2fb8369020e04fc29d861d05221e2c18284df02b635dc048413f820e1ff2077c03f008a1f243e3837306de304c106866a819300fc3e487c30d9a380c71f88b108a61ae48ce40bb836637fa01ec0230056242401f81890002001c05c80bb1a86399c572803d0a2a023a05cc03f008a1f243e3837306d202e409f81891c9219ac9408dc7046608a407780c90376009423380bb1c9903be3e387c9008a00fc09f81891c9219ac0e780b9180634049408dc70cd20f3c114818d10361f8c01d836906e608cc65a836f072a333c6b382ad1c9e0a5c0778b5e819306b401f813f017206247248c031a024a046e387c9008a1f1c33483cf0cd6073c114818d10361f8c01c80c906d20dcc11985ff2486056c54141ad827e00fc05c81891c92300c68092811b8e1f2402287c70cd20f3c33581cf0452063440d87e30072207445e912f086a1a1c2578273035a1a2c32a88e711c2033c04b92ab08cd06b601f80b9027e062472492811b8e08a41b48373046632d47269125017504fe0d68e4f027e458c70741ad907a0764726821d1c921b0401f81ad017222d4455864d0eaa20cc728413f83b2393410e8e490d8200fc0d687c90f8e1f1430486050702089c727883d027e10546328c670de6364209fc13f1b8e076405c802d06f601141b98363170a00448a1825a844f04fc9358dc6827f0874724803f035a04fc41182271c9e00fc3e387c50e320a4c65b422787020764726821d1c921b0401f81ad0dca20f430788b510d222ac1c485ed0c9a1bcc0e78890843b) (q (ReplayFast.packedGroup 6 0x6040be89f902fe27c400780150002000c37a86f70282289c0948ced1af6000407880f3008a0f340ea8d808def00040c0817d02fe27c40788a1f0512042237ac6f50dee06040bf89f102fa042c08486cd145a03f41448a1e8def06040be89f902fe27c40a08a270252361a37ac18102fa27e40bf89f1028628c40958d868ddf003c00a8017000205f40c086ef19ee00c40858109055e0f34288860706da05fc30083711bca08340418a5d1c0e03e42988507163d1bbe07580030002005400786ef0062005c379860702fa05fc30081810216144437a828914e203ec53c83890a0e21942989139076633ea37ac17d02fe05040728cec8de705f40c081088ddf1bbc1b6817f06e21ba43648a5c8ddf0db40c1817d02fe0dc40c08cf3006204243778a4914ba08340dc80bd0de629aa377c18102fa33cc084803106da060c1b880f70dde2c14556820d037202f45d086f38132347a377c18102fa04241b6817f06e20f34144820d02822c5c54781291af5089e11381548ddb45bc8b0838901f6063a374c0f901ee0112365c6cb035d1b3630386010fe51b2e15781088d930f3410646b987c20f4c67d460985ce0b7c0e545d389e608b61f087550712182432940c58b52174c11640c38186001c062469187fa00841e4467388d6466a060c00900160a0c13b80c081a30b742a7844111320342333c37906fa16de2db84508cc30b8413b81b90429195600e81108c9b1934148834502e2192e296864a8c9b0d2408281710c9717642704649889225fa323c6170c5707340e5828d05220d0c13b82e7054a00fa30dc55b0aa60f2a117c22f046200fa306c34b0bba1d143db460990d22312302c069090210ba2ffc6750d6d17de31e861c8b9718cc0e545bd83960d1c16f803c8ae718a40d3456f8f4617c42d687b70f29158e20a83ca8a9715842ae83a68a8f217444f85728a831af428dc27b2465145e00c862923aa10c422c855b0baa16a4259806c815f174c05745159b3e1e72282c0110406069226bc0110406069a255c3e1070d0e76016839c892b00440f88494894b16c40364495834a0c8c0d344678a72043a230c1f30c66069400081ca88b700b4924445793ca07c430881ca889f1d2c3a885570eed10f61ea8386886f007c0fc81c488530e7c329441f8baa176c270441b8b161382208c7450bad02be2aa80ae87df119421143e9888e0fbc03643e586820c7e170827d063e00fa1efc4f307110f0e0c18181003e00441e143cd82fa060487343c383e201521dfc18302fa060451c895b013627ea1dbc3d30ca20ec41cfc7d111890e7631f83c8872f007492e43958aa60e4e2ed806c871f18d43d88748870b23543a643778b1610c21b9c43908390dbe88a913907661cbc0da43298652056a1b4c67908610d8e3a192f086af155c3ba43198cea0bf631682cc85b714cc26e42ab85de199a154c56505e2048a13fc1df0ca6231c0da42718aaa158c08742538cb248ca11cc2cd0f45053e1a8834f029e089e4038118843b15943bb41fb8b16137a0ecc5ab0b62137a0d6c093011a09fc071403d807a0f7a0cdc03d03f504fe01e84aa81df00f49b740b9807a0bf2057c03d0ce5024601e85ca80f300f46ab4071807a48e2036c03d0c1900fe1bb803d807a19e401f405399820ec2025c43508a610ba024c4950d39011e3e78190808b31dc1c44041890210ca01fc03f160500f605c80410f8e0dcc1b4803d00a62c4c024827100e20054119804508724ab416d8dbf0a6208a409b873117210116020803d00a601241b48373002a08cc0388b13007e01142ff804700da1f54077804b02b61a4404a80af221501b601e8053008201b40244071808200f402980490fbe01b629882a880a718242ff801708a1012601e80b9007e1f1c3e286050bfe17dc00b80150a0e01242c9805300da1c5c30285ff0a0e357c72f8da90ae231e2036c6050bfe141c3e387c506de0da43728d47055a31fc09f8c7c80a7012401e8017017210a40748090809300f400b801501de4522023c7c90f8e066a01ec04106f600f40068061008200fc2de803d00820dec0068053008a18242fb837306c6125c12d8049083e011c0368b130d1e1a345dc867b0fd501264838040808f01141b9836304b6014c01e8369083e011c119807124d60124036d2831bfd01261b185f702e20dcc12d8609092e2c4c1e1822700da0122023c5ff0082011430485f7092e442c2c9803d249214e41b9836304b6014c58980b9008e087488c857104a60f0a029c1d9035a010430485ff08a2014c05c803d008a17dc1b98363092e096c15592492216350c69f853907861b046a7823900f10aae02086090bfe114402980b9007a00fc02285f706e60d8c24b825b05560f24924910b1cce0e3429c83cd02ea39c216bc5d1067e48fa158c33f0f5d0aae232861a84bb1a34230404b8c1217fc228804106f600fc022837306d249ac3ea861d056209c4077823302b60b5c16d825d0f160a24023804b05561cb43d542ab8f921f1415542db8172370c95642d78172370c6d842b1807e243a155cc210cfa307a154c041007a011430285ff079613741ca850e853722dc45985ec84bb1f243e2825d13d61f243e2844f0cfa2b4c0948a7e84bb2d9453181291525012e0258a6284a702e401e8e6304731c940ba41d983b20102116c4d90b25) (ReplayFast.packedGroup 6 0x32c40afc7a30f25053630583710d461b62068c05102fa05fc068812f148d034609a805182fa05fc3ef8abd01a230fc028833f0676279c3528baa80a305fc3ef8a7502fa2af449e860b06e2034461f86d924660464028831b0b4e1a2c0c08a2904de31042a782dd0472060c4e28173029a279c2e887af123a247c45788610946099c61d86a71755053630583710db2060c4e2817d157a05cc35286a3175630ec13385cf0946217a0a5c5d1056104661b3860106321e8a068c1810fbe28a41378c410a9e0b7411c817f14ea060c4e2817d157a05cc1b3860106e209cc257816300a21e8c068811906260c5c0a58bf316ce4b840188b151631034649e81811452060c4e2817d157a05fc19f815f06760cdc4f380d11756305c3f1802f0062198458c411982c212bc139885f06b20534968811882c309cc0b0416384e60b7418d82ab02c3058c0b0835911c229da155c31b0b4e12bc139854f05ba217c2f7815f178229da137c2390fbe24f40c08a2902fe29d40c189c502fa2af4303836d02e60d9c30087ef04de0b6416782d51632305c5f986650f5630fc4f384af0ba214543d18773055601443918c350b4e153416b4515830228a40bf8a7502fa2af40b986e50e1a1c1c61e80510b42152428a42398fbe24f40be8abd02fe0d9c305860106e21f043dd87bd187e279c02887790db248cc34f823884df1f7c40387ef04de0604514817f14ea060c4e2817d157a181c1b6817306b2215c47092d10fd6242c61a87fd163200c43fa8c3d0fe61ddc331928b187d1ff63ef88070fde09bc3fe4807927a05f455e817f067e0cdc4f387ab182d1fbe0bf87df14ea05f455e83670c020c4c18d8bf30fde01423fec181145205fc53a8183138a05f455e860702e60d6442b92d112161fac61a82ab0fe630f42a480f902311fae47087ea8fe71b9438280510b4e1e72137c183138a09bc1398b190cca30fa3f7c7070f451eae30385f906da0d843a087750f564bc2352c60b06e21a9436c47eb806612b406947df825a1f7a08bc03104de045c08e47e38bf20d843bc8cb10f551f7e0be817f026629423dfc2910e8a138228ec8a7113614723b1c18302fa25dc1398abe887f1efc16e854f087e1d8a332c60b06e2199491947d5802e02323e7c02903951f26224801707ae10c43028079074906fe1b8836702fe060c0df47c781ca03a47c745af8b5e056a194c5af0651158e3cd85628f8b006c92847c387a64dc23dcc2e90f5b157c09147ab86321eda3d4d38901c5140e175870d0eed1406280850300d91e9e93180af04951e6e1e584b324911d9621884b108651d86459881a8ebb000c930475b8b1a13823abc01726111d36309871705d61c7a3a1c28f05be0a4239ec44908591cbe33c93b0863f0d040d4831f255d0e5625881d909c20e5426f472d89ee35d2395c67708650e9e1bc83a68e370c0416082908e2b003c8a546f98c5e4bda15dc2bb05420a2a37bcc0b186e48c237ac027017d1bbe31883f10c4219b2374c18302fe0d9c305860106e2114404a86c904651b3612b80bc8d93060c0bf8015011917ae3d892668bcf0a9c95743bb855e04321a9c05d00ae00441074351830605f41b88361018602fc0128256869f0424086802b0a7509b601180be844f0f3c0e7866e842f181c0c1860b0302015402e8013081506be0c1817d02ef009c24080be82cb0f3c02b4155a3b606320a8cd8f07aa33b20a7c17d03022fa2093c7670e3103c601280bc819f05f40c080070215022628885310766363a026c607030605f40bf86010302000c0008017002a003c026896912ae25e404480f901ee27244d9850f0e1a1c4c37289cd139e0b742a7831b0b4e4ca43668143139604ac0a98d8719da35ec40486e9243e078c3b24089830605f402689790302255c0bf8969002e0004001932901121b344e485a10a92033c078812702d235442e881410f122742093c18302fa25e40bf812712d1045e390918c81e3204440991eb0e4205541a98118819f0d3c1a882268113060c0be897902fe25a40a189cb02563542026c00f002a005c000800306da0d9c1b8836101e2339c6698d5d1aaa1bbc0188089019e179c2cd85a1008a013416a831304da045c093814f02ed045e0be818115961bd456440cf8006000400a800f01e21bbc0448ce700620d9c1b6837106c2355400b817d019e2a3c10b816502fa2a3c6ae86070c0215242a7804d15922b3c28787050cca2b4433e8acc819f000c0008015001e03c4377808919ce00c400b8d5d06ce0db41b883611aaa334c0be817302fe06040a885eb0a92045c022804d062609b41dd810b101620349608359019e0cfc0af8d5102860504366878918b905460018001002a003c07886ef0112339c01881508113339c018836d02fa05fc1b8818114ba0834044817f02fa29240c180bd0dee29aa0b2c00f01e2339c377803106da00541b8800102fa05443648a8e82a30d9c1b6837106c235541b6817d06ce0dc41b08181024e05440a78805101204244078721055e059408c809905aa063c40d9115035e0f3490046ef82fa05fc0c089f113f2049c37746f78132344a37ac6cd02151bbe0be817f000603c46a881430b1e000c0bf817d01e235440a08143030227c400b8d5d0c0e18046b58507145a16842748151101a24443c18a3306361e72078c0170dde))) (q (ReplayFast.packedGroup 6 0x4660be817f028a01441b8836702ee08cc1e18d81022e021c03a81c31a3204649a141c382fe060c0f486070c1606040d7801b03c20154103840a82ef05f40bf814500a2010c0c1817d02fe07a40328d87011600540078d7b1aa2070c0bb8d190132087c41f883910d245841c580f50321070e6c386070c160544206804c827316642bb41199072232434486791a29045e028817d02fe0514021818302fe0d9c1b8809504661b2403080651a3207946ca40d185b2045a05ac61f0ece19a2021c05102fa05fc0a280d1016a04e4021837d03861de430083670f46060c0bf8119047208941148d7b00ca005404542398c0e1ec41b6877506fa08e48f286ab00ca1caa11ccda102fa0d9c1b88233152e19141378a90838718041b387a31b4a1b041334043827208e40e1830d016a03440be817f028a014402142678fc63682021c60106ce1e8c6ca82670d161ec46d6827306da0dc41b082b10466189c00a82cf086a10e43648d87000e0ea402184ff0dc61792167d1791b1e1de40be860b059e47943338930859f060c0be86390d5a1aac6c080c31a32117c11e81f6856318041b387a31b2a099c3d882730ef2181c1b6818302fa05fc3058a9512ea24ac04a859b022a1f8c21a84511b421dd44a48a970c6e19141de8d8e84e708941148d7b0c4e1282133c7790c020d9c3d186bf0bf2060c0bf860b06c236943db86c11b4218bc30f87670cd209cc1338225045235ec8f28667012909ce6ca843925ee361a133cda51b2a182c1558d1900c20d4437483f10bc104e611c81c3061a02d4068817d02fe051402881830c1604e46d287930cf2365413382730cf60aac68c806106a2114c2f082b103ed0aae232855084e717e40c1817d0c162b744c1859b022a025c232849715b5099e186818302fa0dc41b0867d04322b744c18aa90b3609ca0e1c1c30cea1e4c13381c30cea02d43d8817d125e0344028817f028a181c1b681191b421dd45608645156a09be303818302fe182c03281e9086611fc2054267816a070c3d880d102fa060c4bb84af0d7e1d8c0c089f7125e2af411c817f028a0144303836d06ce18046ca82670f4604646d0877515820b742a78645156a0aac1378ab6855719d40be841908722ae46c386ab129109be33a817d030625dc0c089f70c0e182c3008451071a252455d863701f2333420942678272070e11c817d157a166c0c18977125e02d4068817f028a01442fc83611b4a1edc3608da102c219e43bc8d9515860c6c33d867d2322119408a416186ce18040b040b581a201440be817f028a2f7c3ca87911b4a19e40e18ac50d1e02d454e41c382fa05fc0a2805101a22f7c6d286c11b421e5433c86130c2e1e4411c818306e20d8418681c30b36099c4c2826f04e7096c04b811484df05f41b383711556090c11f82191a32360454c8025060608ca133c59b1b2a369436086c50d8618041b387a319aa05f40b981810666170c347868d04a202d44fa82ab15361c1c5538725087d02d61b8836104b609bc1b8836104ae096c6d286c11b4218041b387a30c26185c35f85f90c16124405a86e907e21bbc33481b90e0e0a2a0e1cda50d823684362860106ce1e8c35f8cd50bf205f40b9860b06e20d840c089fd15be0ccc347868d15462b5c155825b09222abc05a87070cd20fc43744163846a060c0be845304cd03460be817f028a014413982d70f4a034411a86a515b21ac46d282cf0f2e1a6c3c988d911b619e48c787d31b2a070c20e40d185ae09cc11c805102fa05fc0a283670c02060419b8163067627fc49a8ad915c21aac06887a2867705f4305837124661a8c499811915b50cde16b827300a205f40bf81450bf2060c30583710db22b6416787970f2619e42f08497004e0cda167cda503061e940bf82cf0d290b5e139805102fa05fc0a285f90306182c1b88bdf0f2a1e4436c86790f2e2b642488497004e0b5c19bc06101790b5e6ca818302fe02d416b843508721f546c342d7883a475c4404273847201440be817f028a182c1b8836108a609cc16b8bdf0db236945718693154a09bc12d42d788a6060c0be860b06e20b5c36c92330d4a030c68c8337130602745544337830605f41b386010f460cdc04e892102310cde496831885af114c0c1817d13020b5c55282678186099a16bc60106ce05f457087a3126a06044ff87a5046a0b5c6d286ad01a3034455880f71aa10b5e0c1817f0d2e0b3e46888c90d061a1421a8225012909ce229805102fa05fc0a2879702c636943c986791b2a119468c826f80c20d4211cc05102fa05fc0a281830c160dc4493895f0472294c36c923302321e4435286a304dd08e60be817f028a014411c8da504e6295c33d867d149629043c887930cf2365403a82cf08a611941a88d18859f17e40c1817d02fe182c52681f70bc2125c158c235004e02f2139c17d02fe051402882391b4a1b046d0818312be12bc1398927030227b45288a4719aa05cc1b386010f461f8c52c87950666170c347868d0cf2365412882ab148a1c1c3898a55149e153c39288e485570c2416a8854847305fc0c1817d12be01440a2816314ae2f7c11c86ad0d5609be52180c3149a099e04e8d18847318041b386750f4605fc0be8927030227b406887dd148a293c07d8d5082c71e5c09cc6750f25034638891ee80a3034409c805082c3) (q (ReplayFast.packedGroup 6 0x10e41b792de8d470f541ef469b904642aa34bc79910cd046634c81192235150630986110f621504158469189d213ac7df456f8ade4eda347c5530a0d1a16045808f0b72056a341c06506c601b4238842e8d0318543e6467d88fa0d8a333c2eb0eed19861f086608ccb218c0a9466183c6011232ec17f0306022a2bbc3d30aed142e2858f628c8b064434488bd103917fe288874e8aeb18442ba45f1858e49b2222c03113650d8e22283628bd7169c09f45e58c22147c30d84dc8bc30f549af439388661d941c945cf868607322e1c5f10be6143a2d3c5fd0c06143a2cfc7b10f19166e00f81ca8b33137427085a90a1d15de1ea8e7e8aeb1ec43a5455188fe10cc3d3842e8a970b0c14645498cba1d3a2a3c2c50519145e11f911a8a2b0bcc147450d87aa0e22285c0e71e0d142601583f90a4e0f2a281c0e71ded0cde2d485b108610cce19b83331ec5132e2ae876e872f0e5c168445988b23cd225ec0e71e110cde2748336895f395c7a544a387124a6472d43958b16099e1338395086512862ae84dc88c316a4036445b8ea60e3a22cc0e71df1115e01083fd0795112e29c843f80560f2a21dc50d0bf6142a20ccb9f0711104645d8b491666230441187010d0206421f4c4cb22a90e5e460881e86ef10e4599436fa6a2219a1b4c229008d0d8e225806c867702bc219433789e63c02199c4e909d63c1a123c23f048d03460bd80d0863f00046c9419b8c62066a09fc063027d0c6e03287c8861b18dc2ff43098c4e0c7a17bc3ed07d10b7628b842e85af1b7c69b42d18dbe4cb20a2c4b102890b3e0078396842719d48fb41e1801e078205ac62f01690846109836b04210ac633a85ea84e7100c396426f80ca1cf2133c67906ed097600f845684a7188c23042398696104210ec4bd04a507962ae8502829f00ac0a741af80d206ba0e1c63f08b505de318869082e718fc168416985e208720b3c3790a95058e2ab836282c318a422c415f86de194a0a9c3e107110546146814d85220c7415641458bfa180c25983a507461894284413988d609145ab4119986e20a208bc2c7051903ce13a825481e3185c3088443074a12cc21740cf82fa0604000810a8197019421840a3830605f456b89d901322f12044c52f09c1014627f84de8087182c300817f0306010c112809502fa051402882291af600540458065240a018408a85f9019603c40bf8043044a060c0be814500a208a46bd8015011601946ca8095086a107444187e700c2346404489c10432028a065c17d02fe05140288043044a060c1148d7b002a022c0308d190c16180404a8065240a365408a846508be36948fc8d8e80870224021817d02fe0514028818306ce0dc40798233019e10d436480651b2a10ec0658971138a0c34198811702a6276440285cf2305032e028817d02fe05141b3837101e608cc06784350d9201946ca8419087602240218183022e25b406589c0822f0d9c1b880f3046601440be817f028a033c21a86c900ca365421c8d870c52018400585f90c1603c624b867502722f7a065c3310b8a032a067c08902fe060c07889bf13a6033c4b541158c1618041be837908a103c6079807506ce0dc41198115022e03c40448183124605f40bf814500a217e41b08679086605344f081191b4a1edc36081611b41046633c80890306248c1b386010d5647940af40f1822a045c0448183124603cc03a836706e208cc0be817f028a0144021860b0c023654902842111121f4c10f823501e2369433a81191a32027c4ec81398d56187208cc17d0306129a078c235030605f4155823f1a3203c46c04117811201440be817f028a060c305837117be1e544f186d91b4a19e408c89e0822b03cc1b38371046602240be817f028a01440218115022d046612e8d94822f060c0bf8967044220e4464811706361a2208bc18302fe259c2cd818112aa1714303860102a6201444f85750986354407b80f91362270c1538508822b0d9c1b880f3046602240678115030605fc1b38601061e0c244b98965054e1e8a08ac0430b8a010c1988051022a204442682f6822b01440b48042819f010c19885c500a2033a079c08900a205fc0218183133226844b083310b8a033e2cd80cb861a365a044c05102fa05fc0a28043019602246ca8065086a0da2044c4350c0e060c0bf83670c020dc421c8d87012a005c1128233011a47f43148061074a34641e78099043e20ec89c828f054e142404480ce819705f40bf814500a2010c0c1860b0c02032c11282291af6005404a808b000e01840328d191b2a481404c809b034a10744419115079a073c0be81810d963602065c05102fa05fc0a28043019636540f28d1900c2079468c818302fa03cc21088890fa6087c11a84a681e704540f285c501e61a1a08ac8cd119e463c3e9841d02c6087a079ca770fda203c0b340cb822e05f40bf814500a2010c66a818302e6105c0bb807503d2361c08c8ced01e6171408a8d190132032c10f883f107221a4464838b070e48ec344859f0a8a151a08ac417012e06bc6c7843d10ce22f43448687027229dc5e088a281e701440be817f028a0464676818302ee07a46c3811700ea010c303860b01e634640d78d8f02a2103421e8a7b10ce22f434486870b4e04541868c3481e705fc0c08099043e20fc434838b070e00cc4f980f31aa1) (ReplayFast.packedGroup 6 0x46ec48446f5830605f424686f48fbf242400a837b0c0e17e40c1860b0302187443f86290c460654003806100aa125c3ef40a3922e01840518800922f028c015837106c21a2c12b818302fa02f4400cd13029e200243fc9090c3a18a437440a38bf2182c3458097092e0dc41b08257044a05f40c0802b029e0424157887f051e0bcc48b80a3060a090c48c81b7105244bc10d49199bde37cc2b88d80922f17e43008edc90ff0abc1218225043e20ec41f9115231e0a248cf80431bde159c1f740a3830605f443f80a28a2b11742328d2a861b1454110421d844a088441f918f1a4e0dc41b0842308a6119422f83cd1c3a381c079863707920c3410e861c922311ac1da426d830605f4136490f8bf2182c318862d0931242e01b89589003039c69a411586c203cc04f8d231a7a077c671409f830605f404f40cd86fa0332043c48704ad01d60438075022a46bc484880100ea0e0408a8087044a10d430386011216243c26f84e10a1e003415381070519243e1c0858b0dd1242e485800d005624440738ce7121e358441f8869087924466f98d351a0638bc11e843d1eda087a487c36d06ce0dc41b08d1326864802485c3810dd2060c0be890b090e09b2485c18302fa0dc41b08257094d200603a811518c51fde3fb86b906e2182c91983810c0e103448588011a7a11ac71a46b98d7234141ea8e349217182c1c08607081a1ae4360880117621a4c63447f78c1617e424c83810c0e10340c1817d1c7234246a083d5013f2a7c3fb89a7013e25e23fbc18302fa1fda484c36706e208ca481c9031a82348c483c23f08ba07da481c45f055607dc11e8dfa88cf00ac233490184fa085247ec2070cdd033600d80cc91f7144c44f48f9853e0a3247bc6210cdd239e46f81cd069a00fa472c3d32539238e3d1857b25a9237e0e582770399175e3db85d726e915662ac855f09b9236e2ab866691b3156408848d58aaa441a468cf331e72117479848cd8c462d8a465c349021d232600e810891630df4954446f875a11ba457c01d00a90c2615383088cff18fc1e144fd89fa137a1dbc1d70b2a19fc1db462b8c32002431546878d0e087a454c2c50c8d229e318861c914b077c2e943e5851a0a3c0d383e50351228e0ea91dc81c30384104840700b9227e01481088ae700642b94885866e221244ec2a70c4e068a44dc2c70ea1226616d8533058e045c44ac65511271ee408644ed856e00a4448828c85330a64840908709da3e6214cc89305323e7a449c4f309d64292448c2b905d204222dac5b502b5168e01485a28fc30004153828d06130c2414746ed8fc20754376803a911f13740008625015d223601585271117048c08442e5871e084c8f882e50c421dda133c61704cd22162a983928b3f19d42cf40afa45a0ea405784de90fb175403644a5a45a0e942a984a490f711241d2486f847a090c851485d847e2d3a05bc0b7029102d630f80b4833700ac0cd47f586fa1fd21e1c01f078506be03481ae87f318c41fc43958cf20e5242cc6df1c21049e30f81269033187c40c45258c7614920f0c01b03c11ef603587bc8d8b01ac36245098c62142222bc63108ad112e31d844a879b00a41e64857801e035400d8058909b0df401380cc8ef3187c3bc484b814a159c179815d029121261bd918a908301942a8480d973e054a2cdc1d71a2d0c0e311830287fb18cc0fe859a816b18bc0bb83fd01691afe0348481004e2032159c6bf056520f69188c9707610ace89c911507620acc0d947bd8cf21ef2362c6790d8920d611f916490671fec08e482f87a6075c04145cb83e6172a40fc66f050a1b6240ec67723ed0c0e319830290331d9c38b4817897e1052159c1cf0565204e11e8f608fe7138c3f946bf8d7e1a6229ac63b0a6920461218222901f08fc3ea476d90d6222499b43f987f21db4334480d879206bc92447798c2e1d9c3a487790e311b0e14986c2816b1d9c05a866f050a35e2405d277123d20263a992fe892b16c42da81ac87870f0c24a433b8ece1c720d7c1af09020cec3024807847e33aa2dec7670e91125624a8b8503e227940e581a704ea0d1c304803e86070c0c0f981a70b7a0692402c71f0e2e0bac1ab467d8cf219f22a8c6770aa11ff61e783c68feb19e430e47f385261c7a3f7d0290dbe40aa3f6c29705a11fae29c8cd08fcf184429c874e8fc71b7c0ba4687a3c61a1a3efc41507911f56114821e8f9b245c1b947c988721f223b0c7610bd9122e245847900d91f26434918f266914d629a848924911ef62c884308e231c443c746978d2e0e2a195c32b0f1d1eae26186e302e91a0e23287d88cfb19f42c3857f0d0505560eb823f02a919f6219867d0861149629283fb07951e9e1a38254873b10cc2178425073a02bc0e1479985ca1dda3b7c0d3178217ba36ec45f17ae23d2058c43501611b4615885410da21b72236c85d111a11b23b2c76f0c461d923b7cfe90c3e3fb23b2c627205d1d8e7e4861f1f891cf631386251fc11cb6396906f0c524332396c6270c4a412a395c72b20de188c880472b8c4e187c835470f8f621e520aac15522351b2e36588b48e030a0491946cba2de252a208c4f3052e1042362c59108651ab61ea86ac8d871e5c32246b1848611ac653408b81aa022a356c70f08791aae1e98eb48d4f0f541d846a587c2078c619436f8ae2)))) (q (q (ReplayFast.packedGroup 6 0x121c1e68256810f060c0be837106c20f34061809f004601a42538087017d027e061858b030205f404f85110216001c06780c301e616440c0817d0a22042c015810d058e062428c80e91b1d064e112821e81e7060c0bf81e900ea384a04fc09f001e027c30380c3079a0db40c1817f06ce18041b8836103d2005428380f306e20db4106836104aa064c0ce8d6b1b9607541a7823d1a690d3e0bf818115f2280407c8a5a833b16441a9409f879a030c0be8181069e0b1c08b816508ce23241b8836104aa001c1be8607030605fc30581e9035a197403a840d12121094213819d1a4e027c30e862f02510d3e1b88361079a0954061837d0c0e17e40c1817d02fe182c0c0834f00ca07a4046800d235e01d4212802b020e37946938cf7081a0efc11e809f006626b21a9c0e701d2354210ecd3501d234620c4c0e91b59030e2fc817d02fe1804061859300c649920a0cdf301ce3562061c3cd02fa06040a781891c5237bc06180230216042428882af0282019c48c40c382fa0f340a781891c5237bc051837106c2060412a8d2f043a144426c867b02120abc9bf882d0fa20ecc1e780c3001e0d4a061cd2f1c5233fc06192f51c1a005c6ba467b8146001c000865c843b05f40c086a88313028c0c1817f0c16180410e8023031202520a0c023030605f42538141017d08760a7817d01460f342b38181043a19ec6f586dd0a221aa6067810b000e197233dc567030605fc28a8421086a025228ac883111244541eec7d308c5087610e812c877737ac10bc21723bd01d60c1817f0cba01d404643a794be27bc07d8a6486a7060c0c086cc856b18cc97b423986da060c1b88181003a0d4a0e3c3f11ae906ee3c582cc832b06ec534416582fa06040b2419399ce039c68140c399fe030c71440a3879a028a094c2390d72381a061c0c31c8d04560f98633038d030e30385f90c160eac1ed84930826027a051c129000e000c05189090306060408a80c300aa064c30385f902fa060408581170a7503ce15a8df28187028c0948115000e181c2fc817d0302030c0ca80f30c6a0f72079c129074e002c0038003014624242fc860b06e20d841dd81a70c2648cc42780f309261ada1ddc909033a47ba1d3c00b121207de31193a0832b2424094800b06da0dc40ca93a1042905961638108822b087448c821d03ee2424061862d06da184409480a306ce0dc41b08165055e04541a8d20101ca3602136c75504fd059609480070de50456003800302fa060408581151ac203946c741158a22181c0c1860b030205940d380550512104c021856709b20e9c11c8083076621c443b8b01239a108c0db8453046a341c08a42398d7238641ed8cf682cb0db40c183710302073c10a816501050876182858f0085030e09480a3044a001c061817d0302042c10e85111bde37ec6f588f504862f7210ec17d03020424157821ba686085e88b937e8187060c0be85f90c1612441b8836104ae030c6958d411a5e348c28a823f025e271a0fbc129000e05f40c0810902fa04a40fb8675000e060408581830252001c1b8836104ae17e430580a30922341c28882af03ee184c005800312120894694821d0512086c10b8e291bde04e4725421d8c160dc436c81831a0e1444157818100860a3c26c823903260a9c8fe805502c619ac3fb8de51c3a349c09c8e0684370dc41b08257055e184c1448781034e073c10b89171bf637ac35a85150d62090c33d8bca842f35041238d2283ef2424094800b000e028c30385f90c1618041b883610c3a18a43118627033a065442792330a1e0a3c10b80f30926137c3c482f30d6e159c3fb821d1c1904a605186070bf2060c0be818106a204a401184a704da1aa4357810902160b1c29d837f10fd050611a8f68825f05f40c09139222a0ed40db8511077504a60948919025234bc6f7823d044a05f40bf812f26aa086a097c1291a5e37bc11e80a31c520d840798909030605f40c0883b227244549bf81b3055e073c0978cff021a14441d98037006a2542097c18303020044457412992121b2448480a306c203cc2fc860b092604a4112812f0ace23a4179812d02fa05fc0a0412f82fa05fc0a1812d9a3203946894129844a060c0bf812908be37ac9a1823d107e463c097812d12c504be9a1883f231e08f422f817d02fe026c521812d825a1b24210412d8ace05f40bf812f0286363a094c22502fa05fc09487df0d9246440fb82f3047a04b437a47df82fa05fc5368099149904a6112818302fa05fc4d4897b12da08f409486c9886a1b22094c17d02fe464417981290deb05046c046cd803a015a1a8c5f90c16028c248835106e20d8412b8909044a060c0bf81810dd200540468379086a003435a8e291bde392c697846b048a4d0c50e89a9107644e41d8801d006633fa35ac9031a560aac71c40a3830605f41b883610146009c03086f50d99028e484880101461ad437486290fbd1ad60518909044a1ad40e7819503261d141468dfb1a820abc48bd343047a450441d46b586c203cc40080a30d6a1f7e48b874586f647e235ac90906e200542f38181000e060c02a891b044a181c30586010c22184c3148623033a1f7c2878563082a48cc146828f07921ad417984530e8a1e2426f891f0872464248fce250f56384a48dc801123335940728d94922f35c40728da49003) (q (ReplayFast.packedGroup 6 0x73430485e6923f01a411c491b8a6200ac48cc12f09b91c7627084df0a520e9e27d806c86531b7c8b582d0811b0234194808e85531c7415483a6922f005c057474f8bae1e32387c4b3097e02fa24ac6110e9e1c2c14643cb87a61c3c9ab439b8bfa12521b1c62107960f241cd862106c5243e015861b02fe158a096c0210259242608787b90519240e45083b291f3148c090810e91d346fc224806511cf184c21748d580d608e2466c1cf0ae515fe032857e8913008c8924477891211da465c44902c1232633a82b10d7a09ec3d348af851a0a3c17982af042d090622f8240907b11ac41e48a987a6396a44cc03f033608040d247e3a05640a43f1901a894f0adc47c41fd8c06486a06bc1fd113101060348040817301840b680d7007e02e46f140d780c2093406b84a6914f18ec297879b89c21374924879b0baa16a430d806c86b318ec3c3875084d709ac188835885bb019416e45bd8ac21dca1b1c5db06c5115e310801308ae2eb45f081770aa616c42ed839b00d916ce3b3833b0b661c6229bc37b114d11f60328238886318bc2de438d8a6e11f41e341bf8cf206fc1c685870861226600f8379080a004c2f4805900de2cc244ac2490389223e36f8136910b0d6c1b282548cf718d433d487f88be0ec2029d39908d6014a43ec6df0eaa3432437c289276d1ffe31f87fe90830f6c65092d8900314cc20d47f7a00a18a47f347e1879e354a3efc4e109ba1f5e2b384e322fd1f2e388860e8f17117c61246b790d21ada3b0d27b031d1c463e8886907661c3e288885107111c2647482210ace305441f40a389ba159c05146ffa57245ca365c4390d950ef621c83bc8deb117421c85948de7117441b404b8fa221a41d8804b070d1ba61e983e11db11b36121913086c320843cb918f26921e4a16dc58d06c213820a1c53302860b6a0b2c53102c91b268b586fe829f053c27046b987a62f644a546b7a31e230a35ac60f07b6354a1b0c6130b1a01ac1b0416582ca1382358c61305121c422bac28d0e1615d2357c4dd0af20242355c4e106c30d8426f43bf877e193444c46a9851e1d0c01e467d803a22c233dc7b11db5109e33c84268cc70c049bd87948cbf175424b41c78c42071c8d486ef00020bbc9b083e68cbb00240058cda86130c2497646578cc6448a201c4031ae9191e32b92328c5718ac50680f916bd18ae07e80f71425182e3ae927088df171c237442585aa1092303c0fb073312b416a83988c0321bc79a45f9839a237c30482910bcf0c741a1803e8b77184c30b93628b27078c3b093028aff19dc0c0c44903011546371829d1cb5150e0db9117043d0d4627f83508a771eec2a18179067e1f5a283c4b300d914067c381df1f2113660eb8ebd07a63afa252c1d71d09122e75786ab1d59121e2ad92fa88ef11dc036447f897619a2230c8cb02e1109e2bf8430884b03ec08e44138c7e070c3cd85d500d9103600591f887e717542d484f705c601b403c9394825f042c088855f025d0f96011816d02150f361448894877f22642998c2b027a13821ddc4e30a2223920fcc1f503f200fa196c5bb065a056a1cec6750e1d0e6e25883ff07490e5627f80ae87271b8482c43718cf21afa057c0af09b906ce8e581b2845b077c116404380860f92184c04306110db602187e086cf010c31540af808602ba1b1c04309490d86021888486a7010c1c943518086223a133c04304cd0d3e02188a88637010c473430380860c0a17bc04307390b8e021848a85bb010c33e423980860e52117c04306c50876021884083d3010c2a841bf808614020cec0430635066e021822e8313010c323418380860bda0c0c04305b900f6021803c82ff010c0cd40ef808603ba05cc04301710246021809080f3010c03c406d808601b201fc043007d05f637e828e82cb00ac0a7c0430c2249242ea879b09ba179423041438c2200a416481cb0e9e197c17787090aba1dda0a0c4430282000c217414187da110c21783a5000e4b6a09fc10b025f0b8c091412d8086004c1f98531078e0f2c308812d245a28f40ec84b109ee21f2096c61107720e92063c629018d04ae00980cc8253004446640f388be3772055c7cb1101028e271917c81330bcc023408781ee28b203ac43502c101360ea818e8087013404386070bf205f4305813f1232182c2fc80870c0e05f409f83cd06da0d9c1b8836106a2028c030860b0bf2021c303817d027e010c0c0800702120abc1e682f30156053c04c8075025902ae10b821c81470134051865d009a005c374409fa25e088a04cc3bb1a5501d622f823d23be04bc41d404d810e0db40c1817f06e20df404f83cd009a001c000802b003a19e421980ab042a03cc2f381e90c0e182c209836d06e208540be817f02860d8412a86010252143c04c84df025601d46f281df19ed04ae1a98e52813305f40bf8a8f14ba2c8c04c812b1a3102660c1817d15ea2a3c04c898c81e701340038001037d02ae05581be809b019402640cf95ea26240198a008157243c05540c390e6209c559404d810e05f40c0810b02ca0f341be86070bf2003433c84310866030c23f853b09be0e6c303860b0c02143c18c88d5047204a402640c3810e010c0be817f028619e4219818102120a241e6809f0bf2182c24c814f02820d4c1238e58813f060c0be837106c2008c03484a7017e) (ReplayFast.packedGroup 6 0x3bc27042ef88f601b209ec5d9068a04f40b840ed868600f201ac0ed006a140216ac8890fa622048b09346857b0b1c6158533050f1e2414342a98a8e0b1431e85f8850f0a3427084dd070a1d4431781e484f70dec1638c2b0c760d6430e426b85420a9401f4261801e212207fc58f276a4524182926d0e2603fc3c8834b0cea1efc2eb42158cf2162c21541e98a5e106a0e3c069004e07a20dcc2431079068601f819b03fe06820c3c55d080505ee013824a82f321ac4118865222a04ee0da80fd9e7e063a07dc23d22ae4d0a07cc277068e06e412b40f7805a18fc0e440d380520c0a068cdbd222e469a067c63107e2188433483f90ed215740e3409387e20d8a03ac3cf00e9021e001807f8c4a0e5202ec2432732410c918403583aa078c7d0403381d23dfa018c0310c32185400480330e0200d4190805d05de0a1410a803f0682173a02ec031000a01742b085650aae0df41bc85b70e020024005807f050e1ea404983e5065901fe018800506fa0de42db87010016023a02ec03324660dac08b8774806f23ac8254035851e00ce01882eb0e0e1cfc3bb855700661d043be82908067186444d40318c5648cc01985cd25d21b6c265873f05e218441af826106d60a0413d828706ae1dd43b881a300ba17ec2f9853d0dca033c3db8035006e00c4169807f1432283c5168a2f12ae28d419e83110b921eec430832d05aa28ac254859d0bdd01fe043807f0c8d021e04382d318ba2ebc5b587bb067a225c1354087884a1fe4489808716da2dd45a885c9067a04ea043c2d30622061c0bd40318f6e033c5fb8a1f17f226cc5fd85c900621eec19682d517ea12a42ce876e806f1b9401b8647010e111450f408785a601fc50789f1030e03f42d088d680ff0b4c01880fb13a2269c4cd87bb067a0c440c39212806f1b9401b8957136603dc4cd4037806e021c5fb8a1f14e20b6418b807e810f061c741808714f203ec4f8408781fa021a01bca0f16ba2dd45a882a914c21eec19e831301a100d636d836b0eea17cc3b886e50a7a17ec2e692e905e20a1c02e86110e7e0a040d183570066132c01b803501f2034c30886d50c6e18e407682a9030e46f424540ed9d1e129474140d38db6132c2e6836b0eea17ec18380f900661b6c178873f099617341b5835725d2184414081a3050e01743ba85fb0be614f43b886e5006e00d4256835f0f6e033c13083a102f203b40698bc1057a061c24586370da90af650a8a13142e16743dd85c90bdd03b6076839882f30b4c01a84ad06d61dd429e827b05020984178817901a623841c1860716f22eec15e8c8087070b4c51b8a1114360af619e826a82f31eec67a8187170503e601986db05e21cfc26585cd06d60d5c97486110502068c143805d0eea17ec2f9853d0ee21b9401b8035095a098407c82bd02f20c1c51082d925490c1e16a832c857b18448de421988c2042a0bcc0350502184436a86370c72122c26c8e8f04520aa207cc281050e068c02e8435074200d4256828104c2034c3f8872110f2137407c838308d20c1c76a8ecf0a322d8207cca2305b2110201bc35f0f6e0a0414380cf04f60984308817905b200dc15e80f7137626dc4d289b90b920cf410c80f912ca0cb416a83a1136a0c1e1c182291d590b5630880850daa48b435086c508a1086610c811c857b26744cb8995133e268c21285c9067a08663fc891302771b5434587ae81ef0b64188818702f626ac41980f712de0cb410c89c30efa04ec4ef897d0a7627720bdc0fb0ff610920bcc28704f60a04130895b12a6253c4a882d306221b54345869f12ba172418340cf82f605e44a9894f12ae061c6e88cf107b6077c6e081731b6500ce2e692e90db6132c39f82f10a3648cc1b5828706ae00cc0bd8179129900ce130828104f60a1c32b8545006628245858607131d00ce143827b0502098436a868b0d3e1a8431b854d00662bcc5838b0d057a262a019c2d50a9a15140678af115ce261c19e80330f5e202c21242d58a9a28145058a01129a0af624f809d067a11bc3ac87ae819f0c442a282d501f6033c3038992819f153402e82bd067a033c57b83ad1d110af63dd82bc8caf281c57c8b0915d62cec16a83110daa1a2c34f86a1167e1534183c7bb060d15362e385c9167115162a2854d140d173636d89330cad146e36d873f05e2280c582817905aa1c0c58d875f0a361b54130828115ea1a2c34f86a115d22c9c58e83110f760cf467489130b9a1eba381c6db09962c7c39f859d0e0648ca265c70509951cfe17587070ee10bc62b282f10ee9085617782150e7e083a381c35f04c20dac140827b050e0a141ab87750cae2bd45748b210be614f42b28b05131a280c16a831102f612a43818b270f6f1a7c3db47038f760cf42e4885e8db718d436a46478c8e242c4e44647806a00c4516462b8c8e0d941b5862b0eee17ec3d1462b8c561c0c10986d48c8f18ac32382130db518ae315861d0cea1b52499c36b246518ae381864706d61dc2154c62b055124c601482c3124123be04883a48d370a5c16881d70d3623ba497c88322724dca23cc479004e0fb41e3492d80da03bc9bc492b888601b243dc3d307bd15d62ba8212837f19e41eb887b237e12cc0df490f8a62243a493c1d70ec1248e2ae81e509ea0a32490c5f905190506238814091bf162c51e460991be))) (q (ReplayFast.packedGroup 6 0x3f840f48fe5014710e4051433188a61a82044c64303ca3a5c0448fe31fda0dfc1098feb057a1444290852b07da137c27185f706623f9422385448663079474b851109c617dc9b9886d22de0c2c21a83311fc221ec7b9470788c63c2a198c3310da117de009854591ca3f821f6c5670b16461c7f242bd857a1382044c37f0a8a18ec2978089065a18743c283ec86cf079474b801f05510d3e1bf871508fa3c2c1de8fe4858b007c162836709ea0d3c2fb41e583ca0e169a58fe683cb176429985d90c86138426e8117058e07941c2455d8c6a1ec41c7855d07d91c1622e823f08dd176625b8fef0dc63f9c2ec8fe30c123f841f08705005e1c1c7f58637121d1c1e25b8fef0dc63f9c2ec8fe30c123f841f0870509c6054c43288b30d8217b431581cf1fbe0b0c3ff470589be07ec2b391991fc918262988dda8bb31b8c7f3837f0e4612dc1ed85d910da45bc3048fe10e07021c1a891948c13054c1c384e303f610e47f245d987b60eac01786e31fce1c8c25b86432676144439a872709ba376c13f8923081e3f7c1618c1a8abf21dc8e6886d1156077c45f87290ca512de7f786df1fd912ce38a8e9a88eb18241464419836a0f4c20c40578abe156c02b447383aa45620b5c91d102a05aa238c23f21f511be1ed8875019110ae162863d005224821f6c7490f321d42119c27504ae0d6c11943a7805614c41e38a3d07da17641d384dc8793089406343a38faa46d4981414187da11c40a083c907450f9e7618ee903ae3aca046c01701190d4e032808c85b719dc215847308dd09be03284fb05b609bc1f3808d097e12dc47383a484df13dc27d84e106a609bc04883a38c260e9216dc58d05b61384477826e866f0e8c1d484b3066d0e861ff83a088d311d4234465f8d16197a1e4c001000610bc30b83c88cbf08fc30045798af24ada09fc13f02210c46188865f147906f601181bc894301b42ab84a08e0300841e345078d82141a201c02722bd0f9e27b8402830f0f9c2098001030d1bde0099240881712e420546db803a016a368c553074d1b0e00a84ac84fb189440285ad00a1065e1b2827d032d171627d87568b5708a407d45078192231c31544b187da48b41d08001096114061759360896312c43ed434ba76223b497141af8cf218140d7834a882718c41f886210825111e22384fb042a141c1d241bf8c4a005c0df4447888e24aa200c6050b5601021a5c02b09020d2c22183c70a4e01b2198c40107490c2e497884284c7222428040a38a5e028c0444217847a150c9bf821704c60c2c4168331231e108c2e29380867f18fc26e833f09c10f768e683dc84cf01ac2c682668d5f03a47c146a181924a343154583973e12aa201c58308051a7e0728fac8d333eb407290048d133a84342c0e51d190876015821c8d071b8c36f8fd08cff1b847ee46578dc62d22328c0e90c8f039c7bb464581ce3e12315c1df0ca107b60f681ef007d0e2e11484390c8a0e2c14988cf051e1f4c986461b865e1b0c40c438b88721a22186c38b24fe219c149912f061918363038293051e0bcc3844607832249fc41084e3231e4d2426f45fb88be3c3a2fcc51911e9107e36f86e321990cde309841f09220cdc35784de866f0cdc2ad806c8a8b00842a245f3845236d219fc02d067d030e061935681fb03f424d413b916a2d248b091cd027505a616381688bdf0e542e8cc9f2675128e27484a28b9f078c1ed84292675173630983270f19119e1578d1682d3119c0b487e68b93138c94e45b783ae0f4c0bc83888b67075c29d8179079721dc1e542b784d60ada2d0c2910f261e4433a860c864f238c19393208ad30e742cf82fb11c5051e00183050f7a1644042814683eb07d41ab456588d6331c40845619bb6014428885670db9153611f85428a8f18543e245458a5e053a2a0c3630b3114f600784ac8a774734411813a8a4b00a416184f48a3718543088117058e0e32280c86b118513d6308892089b30ba401e412385d2048a173c2e105ce0a32265d1a526fd12b61be92788953018c3d944a588ca090c8e9448f8c4a18842a0860305c9120e3aa86df0e750e363d891f104260e343a542b7a6420a3415b803e88f70cdc2ad8469890a01b20e6c1df1b79072e0e581cd039e08d4234446f890601b2234c6f725420a6a230c48d0a81113e829862721b5111622982350ded11060bd848d0da110fe469869880bb08a402e442588ca0172209c81f0cd1100e2bc806c87f31c6438f855d09e90fd6122868287cb00ac446811082bf0f6c0ef88b302bd0f0e0ea876080e71b3c039439984ea09e4342433f8b52186c19f437587a6240c1ba439583c6063a1c6c70b11b50b961bc82e485a70b4c14643838dbe48ba0dfc065037d0cfe016841282d70cfc0b54363803a23e21acc61f0b650d5e0128894869700ac1c64343802219fa19ec37d10390cee00883c2865f187c19d417b891a05ea196c0210a490c865a487d327310c5e01f819b0402031a169c01d004613743268892852b00a4161810e84cb08a4410883f031a0644110821f05a6099414a832f10a90c4e21c822922fa44fc2b4886710d644bc45e88230442087c344818d03220cbc132830f0f3a0b4c1fa40938c62024a188c637087d0bbe3d8844e82d717440b540bf817e123c177430781ce3e5a181d30120d9056e1b2815a85e3) (q (ReplayFast.packedGroup 6 0x18e406bc2ad06ba0dac21b8bd304b502ce80d828d01ae18cc3108e9f1242000405980ae81c30a441a8862509fe062415482b501c1030e7f2828d0526029c288814f201e030c810820d203a17bc74f801f0552408c36f87c2841b029c062c6331261030e14682930522029c288814f201e030c80e85ef1d3e007c0c484f508ea18e4154901b11da038406287130f19038626f87831009030e14880a70a22053c807863307fa3a7c1ea901b06fe053c807929d09c606ec26f40a7814e038480e8ff50a22406c061828482c70d44043800c8187406c0a7900f02c63f9410683092042030c559900311e218a445680af0086138c14982d0841b004400c8e9f20060f843a34163a036053c80781d7105e126c041900310560f6c4138e9f1566004c03f9020814f406c14280e1203a406c7fa82af014e4bb4810814f201e14441468163200618a400c8497015d029e80d82850a22038480e82af20363fd40a7900f051a058c8018fe503ae0834810856b06fe1d542e78e9f002646bc00e82ad05ce0ba44488055014e1932106d01b051a0a4c0a7900f0c4a13fc0578013031e174474f416385264d5c436916122de46847f292ed204221ec7bd40e19fea0834801834301c2058c316862f2042408c36f901f10ba3fd20b1d01b0a66406c310814f201e03841a181631fca006402190210a22408c280851e82c718847bd9021052e0f0c3b08e9f039e2eb42f484050cda23dc25d81630da20a3429585008687406c29982af20360a342b5862101c2408c280852d0686185c316901f08fe006405784fb018a0d2a23fc28d1fca0ab417382e908c23a7c20280130db511861468293047e228a1a1d01b0c4214441a18019015e1b441ff847f02c10d0e810814f201e0ab4173902d0fc223da106cff5041a0384810834308c218b4317901f20461b7c42e44618686188c07090210a22053c807846102c63dec11388650d460f7c74f83cf11f9089e89c82268a3f1b7c81688b70fa2089e88a83b3044e06d21a1c0e120420abc230862d0c5e407c81186df06851186070902120360a347bd84f3029e403c29986230a22140494e83cf07aa19bc1038e9e86870abc14882f32241083680d82851fca3fd40708101a0421b7c2088f7a81c303840804139803202ba070c0e10c5a0d0c288901f029e403c80d837f041a3a7c23082af02721c547894461a03e0a34148829305e608a411f91b681c303841a1cfe5054b005418442858a66408a13ec7870e9503860708101a006406c077c37f0e0503860a7900f0a22406c1bf80e109c64a741e78319203e08a407782af0a9903be30f828d0ad60a4438682a1060219a43378285007d038680d814f201e14441068e9f09be148c30f837f0c3a06ec3bf80ef05220a3c3a682bf02020a94070803e841b4bd41ea886d0dda3dea0a7d01b029e179419f414f829e400c106901d20363fd429884610c2218ec8118f7b04fa40841a18fe50963006426e8043092f138c14983288687214434d427da036053c304900282e714bc294851f0c4a13fc13e84b100d9053e106901b0702148424b863f005a17940b9814f0686158c2ad84dc892f1484106901d20363fd42f284450c6e18ec81185f720420e041bf84dd09c608b474f8021002200342cc85a70b86156c02b83c70152125a2fbc4450c7618442fb45fd901a22fa2fbc4dd09c20a9c491828f0f061c622f2c53120351486106901d2036148423086170c7e18dc31d8ff5203e408c36f902107da14c451e84dd0b0a138c27c806d047e151474f83f70e020b8c789864d115e1954389886e8a8b054c5cf80c88a6b1bac32945219fca083480e84610c7e3fd409dc1d7027511de34d8f7a88c3406c222c53100561e6a1ddc6d30ce108360bf901a8167083401787b920360dfc01485a30586227c00680b30c99083601782e7055a0d942b582c304190e0e16192ec86cf187c29b432d81de1c7202fc37b00bd0b2e1f0850683cb4dcc22e8c38839314641c140f781ee3f941658fe306ce07947f5832d03910796372876506ce079474b873d01ee3f941658fe307a61854032800f0e2a2cc47858fdf048a20f21b3c73d01ee3f941658fe30dca1d941e9861300ca0b16025860e81ef1b943b2873d01ee3f8c16286cb03ca3a5a196c58b0dca1d9439e84e10776137a162c6e50eca1cf430a82f70e2a3c2a0e4cfe70dc63fbc30f851a81ef03dc7f586e50eca187c0e481e51d2e00842228fe70dc63fbc29a832d06ce17f416284611e150b160e480f71fd611147f386e31fde1b943b281e51d2e185416287b10aea3f7c35888ae888b1b943b281c903ca3a5c010814f0bca14a41b383ed8af613f21b3c02100da11dc1fb824a85ef0f4c1de40f787da1b943b2873d087203dc2ca8fe281ef0fb437287650d821cf421c81c905ee3c2c1fa841d0fb23f7c441823506ce03dc45988d31fde073c34a87250c9d0bde37282f70ec90fb6372876508ca11747858fe305ef07240f282611d2d0b2e37287650392079474b829b804214f20e4c6e50eca1cf4309861105963f9410e80651fd61a0445a86c11d2e22ac1f0862b05363f7c0e7802d05ee11140e442cb87da3c2c39e82cb1fd611949b542cb8e7a10e437287650c1e4dac434845326b63a5c01082ca87db1cf430886130d7e3f9401384390c224af20f4cfe90c42) (ReplayFast.packedGroup 6 0x3fda15ac2af045209742cd9024850b3c5415b882081ef0abc7ef8fe71fd203dc25b837f099622dc7859115117e0a1207bc37f01ee47bc7f584390d8208fc1fa82cb1e160a1638a8e96808f011c168864483a310e418984cd07d1011e05d82af008a011c6d58daf1fde4034815837f056a3ffc18c83892069011e05d82af008a011c7f8900506fe06ee7f0813704521b7c2a1900b047e0c648044047817601140dd80471fe63fdc0e882c91ff907461bf8fdf06323fec22e8284808f02ec0dd82af008a0eec02381d120521b7c2088f7c83a3011405d81bb055e09741dd40478c860abc30f830d202210e46ce8d990452241c68b854303a6074411d838b0f2e0c54271871f0526011c1878854862b08a421c87cd24fe1a5c22a831510b50c3630f843904520e2c303830d0f2e1fca1fcc1b716ae20a43988886878710e4421830b110214448b78dd709b90eee7f38fe306fe0e7c25b9202873f0c647f5845d06e608fc5d1888283770abc02281bb073e05fc7fb439f826e1b7c1cf817f20510e7e1bd831904ba409c1c4c2290a99097621c825c837705fc7f340bb8176096c7f740bb817606ea1a2d2211fed06ee1688345008a06ec12d8388872f10e40eb817912950e267f38fe91fc60f4c21c837f050e316c07b91ef1fd506ee0dd834584b63f820ddc04504b606ea1a1c229120d0d061e7885685931adc816425b845202661468291052602620ddcfe71fc610e41bf8291050e0c640dd8feb09c2144418540bb8176096c1688fef1ffe0b24818425b84b61114802425b8176011412d83411fee10e414682930452181a1a0c445204a0b260eb8ba70be5096e2228fe68177011405d825b0592403481b82d389d21b841bb42d182ee0112164c04502ee096a15bc0270f91096e05d804504b636ac6d78fef201a40ac15ad0370d6e099212dc0bb008a096c447900a84b7096c0224287896e04da12dc439026e12dc36f822920520a34149860681770dec02286e5063202ec0bb90351b5636bc7f78fff201a08a41898439176e469c26491e082ef1b8c09b40bb86f60c64022825b02ee114c05d90091fd60a1616a8372817702ec0bf9004817705dc2298045050a3fbc7ff8229047e02ea142c17708a60a1c1b98883111244543e98285047e467c3ea82a984c23c2a143c13706e61ccc44188d30d3a08fc142c2d51fbd096e1bd831904b605fc813427d9d363f842308ff084db0a4c1e1425b84b605fc750425d8452183212dc44505223fdc7f382f308e508361ed855082a3482c15b404582a20112105c2f3185507c637c862f04fa1d9c0f841698a7205a413d42098a320f6c99d839f0ad9081e00c830883e31dac156418980220c220a8c0e71ef5053e1ea84a28287075445b88b5222a458406fc1b51e7e0132053c63d06fe0b240a184e10ea21e1430e405b8c46311a022c0a720360af481180df008a016c7fa80e1894e0b0c2a580ed0521016e022901b01be0044184902101c24074053805b0c5212c202dd01b014e011406f80e1203a004418484dd09c216a4271814f201e400c0f8850f090e10640e7805a81c3011480d80df014e081c094801106120dfc00e80e11a5217a2070c4e10412016a06fd01b014e0af4053901b09c21374022902301be4074091902101c23fd425387ad052903860a7900f1d3e0f6c070826c8247189c15392ed051e1e0c1fc40df818a408c7fa81230c5a038406f90210dbe217480f4123a03601140a7900f1d3e408c3118f7b1fea037c81086df0202400c00c827301c2029c021829f0ee62d248e681b5039e23dc1ff82f08203218c35140df81c2037c316901f008a4bb4153828f06820ae40f5803f04021534112889c81bf406c02282a7051e029c270837f0375011680d80a7057a0112037c4e1050e0a42022c06f20463f94053804501be3a7c14a82c30a96047c0a640df808a408480d80a709ba138c7bd8297018a40741cb8394808b406c05384dd09f2037c161801f2036029c6ed900309ba138c0a7900f07fa0a341488921203a0a4c150863907a6011480f8389039e21940e291390bce19cc1ab8f1281bf029c14a81230a9501be7f290231fea029c80d84dd09c6037c810806f08ee4072037cfe51fea037c81081890202400c00985e9080a3dec14b806f039e082c3b082af02a101be0c4901b06fe00748d7806f00b104067fa902301be0402104c4870b31016e00e837f00b613042cc41f1814e406c157854081bf406c05384dd09c6053c8078ddb2006037c2db901c81bf06240f880df039e082c104876105260a341478341264200fa06fc189041a003c00e901b014e137427c805901be0bc2106d01b014e137427c840705e107c680d80a709ba13e427085a9055e0a34148870d079a0d14325826b00da082420383ba83133a7c0ea80e1036a20b4412886922c2029c0a7900f20361374271850d200613fc81090ab1ef50386053901b055e0b4c48484dc8167173c40485ee814f029c16180b2818700a42e540b3814e14440a7900f20360a3414882930166129c97690211ef6030c80e80e1200618a400c80af09c603b474f933b10da22b4168828481db07c400f825d01da0712070c14f201e14441e98bd910f5030e08a80ed04a502ce80d828d05260a442b580a70a22053c8078fe50186400c07080b3203a17bc74f801f08ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc36f80ef2065079611f844103ca08a42a141179fe6045c23f8466822f13fc08b8bad107208a49448e9c88cf04dc80c42879fc63fac7f7840509fe0a1a051c045008e18b4318862f0146128c233900d20124004259900488cf0114316862f0c66119c277849709823fea24bc62d09de18bc24b90351e3a40ac1ee887711122d249b984cf07dd125e31684ef0c66125c81384c91e31125e22e84f10dc63c5432f849689e3183c5a487d109ce0f7478a44ef8c6218bc3198ff32032404478884c98dc6126a233c62d08ce12c6947902688cf011404b84b10c5e18cc23384c19ffe12ee7fb84b38dc60a742734467808a18bc2598dab1b5e40ac23386e103a1119e31786190286119a259c09709621174259823f07f307941fc44b38c32050c30787d109ce1c5475044b18c6218bc31986191fe6406480886e302860ada251c0a30709125e10b81e58e6a1ccc0f244958dbe132a051c045008e028c24b862d0c6218cc7f8900920021254787449784ba125a250c3dd0dbe2d2224fcf1d0dbe3c6a24dc3dd1691125e31686310c663f7c7f18feb1e1612561ee83b710ee37f2051c0470146186438a447fa0321b7c80b444ba06a1b7c819427d889640320ddcea90dbe3a9a051c045008e18cc3168631014611fc0dd825d201106ee319862f0c320f0c7f8900d04fa0abc0dd447f8c62097480040a39fc23f7c7f18feb1d2e08fc22e83d501461a9a23bc7d1231e4baa128c45d04a1029e29980a688eb1c5478e41e383c6208446285350729112e36f900a808f24c4023444188ba183c5a987d11bf90e861e9830b87622f3443884e316024e2c26f4047808e0c2c1a2435186f218948fb40b1916e445411f8bb704d203249c182251e1602c474b406f899e44ca023c04700de4d2c22a930e810f0d4404386f6808f01bc02383a106160ff622a90248777157426e43b788be0eb628a842284db0abc13641f197b623d208bc80f202901be023806f022e30ac163831d03e10e8615e8fe687231b843078869235a0e445a983ad1b910e7e38a8f0e84f70b1c29c844b0a9209ea142d161234101be023828500dd0ace2208744850b4d2c132c229031b0b1c04c416982d214e4163849504f503ee11f845d056501be023804500de0c2c8028fe701f6404481281d704ca409c21c83d3129616544328453116648d415840fba04a075c0228229031a03ec142430b808e0af629982bc85a311742ca426588ba08fc1db8f4482c708fc2a241558452055205dc56722fd02d611f845d0762028e6228871055e02ea037c045016a01bc8028fe71b323674814843904ca21a48c7913f070e0dcc21084ef09e2127c2e0914480df02d40238045014605fc0b180450c2609748008229008a0dfc193806f20121ec42b4878f0ace0bcc110883f1072463c8b08423077617ea037c23f234e150c41d82af227237e4037422783aa0f540a1853b0e2221ac410850d0de2063a0f4c5b509bd058e1bf91ef0615028e3218fe1014607a47f1837f02c63fac3d8843906fe17342b38421110214548b782d082c710e422e88430d5a220c4448e970e2a44543e98706814710e41bf91ef1fd608fc0518fe308ba210c1598882816b011c0228163200a3f9c05a90110872187c3b38229120e186c81384e30f620e3c89f874b0a2221941578226816b0dec18c9027016a08fc75082290faa0c368da939282c70114023837f0c3e47bc0bf8163061709748049001047e11743ea883b0567234c15941638ece3f847f58fe308720e7c15785ff0615011e0b1834502c60e8402380451ffe3fe47ef84451fe60ff474c801300fe0c321fec1e307b621f47fe88dd0b263fea1d0c163068a011c0b18fff1fbe011497b81370dbe0e847fe43e98c8a40aa067c1df179d013e377804f019e4e920b1c3fd07d2058c22a9030856b0abc15a4473855e0262233c7151d51058e022817702c51186271832882c70fa41fe804502c604dc36f902f08ab075c21bc22902e7119c04c416387d20ff40238379008a05cc009816308a905ce0b988dd086e3a8c74e8ea50d82117411f8118886f252431281d5086e13fc26f84dd0efe20120b9c17308ab40940eb843687d30ff402380450c420fa422a902b08c240dc3708473203222dc3079139231e050c754801325d6366c78e44738dc2115c0a18ea888c3237481a8229234e20e48b093931d52115c2f49019086a241a22ac62106f201148f792f71f0a40d411f82290faa20e48b0924f074240da1f4c04707fa01140bb804507d2118475084570bd2404421a845511ba0d0c813446183aa10dc22ac88f205110de46e9027083308fc6de91170fa90fa63108379008a47bc09b86df083208a4819823f07d2026220cc04525ee0e8627f862109be0fb42b385850efe0b542108717086a0e84250440589be13742b38511230d0ffe226892c87fb0ff4023417382e6376a1fecfef008a0ff40bb8fe687fb3fbc09b80ef096d0fa61578542877708a49c984b28713039c7bc43138872382202fc00f00bd0c3e38a8e9885a33f8c78584390e2a10f474b40f79d4a1c5478c40bb852244bc90b404781ee3fc402380bb1fc20b4480340f7808e02ec07b8fef1ffe40c4168c2af0452166a07bc2d101ed0ad6149892681ef011405d8047056a03da186c88f1ff90ade78887151d390ad602282b504ba) (q (ReplayFast.packedGroup 6 0x32e0328679019610bc2198587045d032e032848508d208bc213407988fa02d40748079035a019433c812501c6032c7a040e3847a0e1407283a31f99032e00b844907ae051415080cb084e038c1a9438585421a1203cc0e9016a06b433c807908fa1a7a0d6c1ad00ca037a0d6c2a108fa1a120adc45b0ca502b638a8e86811b019422483d701964494056808c81c706b40ad80e286e320fc41683e281bf19e40ea83d50096208441680de869f18d41c6433d84520672196c0e51f5d0b7622185b105b9060e33c858b00a2060a187c0e51df50c3611c841b03f613dc001852d088d0b762c5805108361b44138c5dd0e5d086e11484c48433203c77541af8a360cf20cec4730435060e19386630e9d02d607480b480f71afc318807a824300842938121043101ee14d84810c0a06ac03d80e7006901ee21a8027109201ec20182350a4e0f1c1e78271070e0abc8a08864808319e40208587080212043028027035e060c1e34079802e11241eb80cb0c4201e41d240f181e21844324801708920f5c03c80ca81e301943088649237e0f5c078847a816b02d423e830f00ca06720eec0e51f9906763088631061a19e40ce82dd0c6e0cb421783b903ba06ac33c860504b2075c0ce865f0536084457a80e51d1a0f847d6432d886a0cb4865822905361a94775432d8c061b540eb832d004e1204424807b080608d429383c7079e09c415781b10687209445585ec865b06ac12c865f03ae06ac14d82110d822bf2186c6310c6e43fc14d8229101e0c34774430f88fa06ea068c1d501a102d623e80b50376142416e40b5861e11f405a815521bd02d63fa8371016a05547af40b5816a0a4c45740b5847e019434088a3016a3ba2187c47d037608740ee42a1803a14f20ddc0e51f7104ee0eb85aa81ef075c1ed85ef1e7e020a037c45d16a501260268049008e03dc037813b01ce06ec31a8f8082773f9c1fe813a80df03dc0268049008e0a8403780e7037618f47ba41bb8dc63e12037c0f7008a012402681bb05420c3c073845d1efe075c11f8517036601bc416430f9ee6012402680e705433f9c1508ff7056f0b0c12d41bb81ee011c0dd86e30c8a18ec1c441bb809a011c0dd804d1fce0124150c155204906ee7fb863f202104ee7fb8639204d02c60588ffb0c7e405207bc27d008a011c024804d02760a840dd88b722720adc07b863d0c6a3fea07bc619061e18e48139015206a17e415480f6861f3ffc7fb8ff30bf20aa41878f0c856f01140238049009a04ec15081bb0c320adc31e8ff301663a6461582f30d9a1c5478642b78d1601140238049009a0a840dd86190c820cb43228045008e186402682a104fa01240dd868b0c820cb445b913909ce22d48b08c0b225e186415b8c18865b40440598c1905e61b3414242b78a960bcc1498811072a0ada150c13b008e18fc026834482770134024827d027606ea142cea10e2a3c5213ec04d070906ee9879024819308d42d140b387b61bca058c6390c6e3fca044c02b147a14c42b384dd16a6138c22987fd1b21013615e804d0112012402386190c22011406482a1016609f405882850c72112c19681bb06861c5424f434388ba0172196c45d04522102058c2a9116a183c45687d1231e0cb430886190162004c05792eb09c611d438a8ef50fda3c6a058c6111d4e3aa40588e80865b0aa430c8ff10c72402460c82f30d9a0d3a13ec1d7068604ec13e8489093d02ce30882a10c321154059832d0c720edc2b0839e876f402422e805d073d02ce30883b709fe376c28880b2876f0f6c7f886390b2640221cfc0ef069f0e7c74d434388be0edc11e8567275606ca196cff1010e3a62154c8b522c24c0a150d031200e03bc817902d0fa2463c00b848925d63c5a142cfff0dbe3ff2026c0890092011c026863d0c7618d47f9901302aa4052026c0890092011c3088045009a4064809825d20023de407780b1202d02d605a911a809b022402480470c22011431f804d1ffe3fe412e8ff11eea03bc7fe80b1852e0ca42718916809b011402386370112012405880c9050a09f4150844b0c2201340dd884717c213dc226832c854340c436f902e850b115407790068193011412e8088816b0a14412404d847e0754064882522b245841798905009902c631b88b7222a04dc81a8517206102260248fe9008e01140448fdf0c7e18f431c8fe31fde3fac09b84b70bb23a5c37a80871fc1022602280491fd2011c30880b11fc60a8431a8feb016a1c1422e8405079e0f4c74b8fe1002613fc1d284350112454a150c04500923fa47f78137096e176474b808700923fa4022804701623f8c7f781370bb23a5c7f083d3069d0a1e27b892c81633fa4308863b0c6e3fac05885d91d2e1b04143843508722f847f0428787ea0aa20f2c453078d02c67f4863701623faa08bc2a105720a32051c7d1231e41ca024c0a3008a011c31686310c5e18cc0248fff1ff612ec7f94049808e18bc05183e9008e18b405181170962011422e823f07f2012208bc045008e18c405181772021028e0518047008a18b4318862f0c660a1c08b81e51ffe40d47c2823f080a13fc81b829711463aa42f4843506850796319862f0c5a18c4143811703ca3fec22086df1ffa119e27f8404809308fc22e885d0c1e01243e8873726e50796319862f0c5a18c4143811703ca) (ReplayFast.packedGroup 6 0x407282c904523a1c0ea8172806b00d412e803a814711740518370806b00ec01a80790092190c0728179045e4e8c74582270ec508be74580cb1f8d05e600082c9007700ec01a821b02f23b3c10cc1d5086d05e610d80790092071c0728e8d07aa07540bc8cbe83a71a0c7e9418d839e0d0201dc0790092086c34f80790092000410d8035038e039401d8fd10452223c0c68fd28077039401d862d0cea1a2c30f88310c3e006c3218d6908720e2c114879701320abc15f85431a2e08ec11b81cf03a60c54271871f052609ac70280db079e016201dcfcf06e2117421c918f083900d6195817f06560c2c03c8049006a086c34f800106f6086c03c8049043212340bd874506321964158822f01ca3f4401d8fd2845f3bb44478eee843318c4013821903aa0394117421987120862195c30b006a0cac12e8ecb06fe032c85c8319217600ec15e90bc865701e405b8048861f1e34476879286170c2c1308000861701e40248001059202da01ac07904360c2c1148099055e345c0ea80351dbd0c2e000826100f2000410d90dd05930dfc38a429d802e024a10dc079042303a402441b18c424e82090c3ab0d1611ac12c825f127104367d986e11f5900060908079000201248a4926d02760a4c157810d124e01e40008049060a3d5c7af817718563daa0c7c18f23b606c202fc06300be09b477441d18cea1ec419583c083230de45f74121824201e4000804922920c1409d8293021a084433a935d0be207447a0822908720e2c1b0819083a305dc7a48d4d1a960b4c0e8421180f20004024810d22920a4c09d821102863d82108c079000201248a48293060a050c61581771edd050e11f8142837714641c9416b8bf21b8c14e414b88be085a0a1d1b90fa9048603c80010092048409dc22b0b1e03fc18283270b41048603c8001009204347aa914924da0c1414982af024208a40c8881b22c2445445a81b70dc61b8411a8f5d1eb60b0433d86cf04d504861578f59047e06dc8e68c2b0cae3d72086c0790002012493682af26fe445c9a2409d842643b204dc4650839000603c81ab037600040868121005e0274108809b027603940ea8f031df60f6c07b82bd0a223c246ed887d1e0d04ee0ea802f075604941c083d5081e044c09d864d151d04ee0998135162e2c8c3c48b2702d6052a089c45d061502760dd82bd0242000404e80e51e0e00ec784409d82260274086800103760dfc18c80e51e0a119c77d4113813a043400081bb057a0394089412180f206ec15e8001021a048404d80e51cea3c0c78480fd0fa204ec77d801300fe223c783413b8b6e22849ab4121821a00040dd809d057a039473a811302763bea089cf0902260b24783411386fe0c641e18f04821b00040dd8113021a049401782728227000408980e51ce9044e0dd8001022604b4086411380020c3c04e825d037504360728efc813b000403c809b81ca3bfa01dc6df028500d60bf8ed6800304840dd821b00020e8c072803507f100e631b8444806b0494139400180f206ec090821b079a06ac108812501ca3a2c01a8fc50c9a03f41ed80f70fa21f941d8803b00721444089809b013a04340858a8d000e000444283990f4d0f3609280e51f6e09ce326891a843709cc1d1821a872b1f7c172c4390a22443a10dc273037601e410d427380f206ec172817f04e618849d183e284e701e40dd82e501ca0f9a123c0e51f8904ee2f481d9002609cc1ff412182420e8c12380790275091e09083a300f206ec090821b81ca0af43218fcb048e4e8c3b186df0435091e11e81250c9a0eac0d5825f04b23f1c1ca846b048e144455084dd02660f345d443e9a18a1b7c863412187d20ff403c81bb027604940108a3d0a62159c2bd8585024201b41fb83c708a60eb209dc0e502763f121fec0e507d20fe609d8fba87d306ec03c83e90c424e8c22b82e507c703941f143e981ca01e40dd817f05ca0f9e12e8fa887c73ef41a8c46506790b96072817f1f6d07f633a837904260d4417281fd091d0e561ca8fc687831ec433a839d07731e3c2d687a2876f1b8487e4031855e06dc11a867b0d7a12d401884930baa167a07ec1d7104220b407e43a388be0cf611e80b50382463c0528135084506ee074833d03750e263e9876c845f10647e741c781ca3f0a0ddc0e51e01038e0d581d507cd037e37186e11ee1034627584e91f9102de07481ba80f311f403c408d81ca3e4a03dc0e51f1501e603c807b01c60e347f3407981a202dc068891f01a201e403d867901be023480240df80f201ec0688069012e19e41be81c72022037c14241c7838e08bc14d9027204a3a840cec23f0595034623e807900f60e34114819d1e29032e11480d0810b49c4042860a80f70e341c4934b0cf201ec04683a280f70e241d1807b0c8e01941be871501ce037c740407b8746032c1c4867901ce3ddc03d8f7887470e24073833d1de90e7e01584ac828f1b8424d40b78b221b14034837d028e0c1405b925084db4524136926c872b11ac62f80b4871b01ac2c8837d028e49b4182800d020605221c4c4c301c50e1631d87f486a71b840a2404b87aa012a117c6310d7d051611f814510b906b628d8212828b0f0489840e380f21f1a05ac82d107e118a03cc065047201e407480b50cf2049407280e3011a3eb2071c37d0e2a019407280df1d19))) (q (ReplayFast.packedGroup 6 0x8ac270833f0af6137427c82e3125a0f1c25f84b907ee04bc0b7915f0466095c04a83650b5d09b609d804c849b03947c3423781ca01320ffc583117d04f60ff91c4825b0f842c9400188fa0004096813d0001059607280448073163403586aa8003237c01c800102ca089e09d821b809a042e0728f8c800314c419f8165000200d484d40018a620cfc0b28001027609cc298833f02ca05fc01a909900561934085855905e20fdc1e3845300b908667fd8217805622c2107c5bd0cd505560468fea80033ccc0008f24827b04f40aa41e1839e2f3a0ebc82d107e201a0c3c1a7120206a20b2c18702ca04f618482a700220a3c51e813d123505960c3812d082e0556298802b09ba16642d3855b02aa0f1a09fd1cd039904b60b2802b0a62006409684e1027e02ba0c7c2931199061e0c7803503ae14c40c38a3d09ba1f5c79041d78072063c01a813b0c9a083c0f081d6841f04ec20b818f06a201320f0c4170276013401a8531088a00ac8e3810b09ba47b4157855909c617f41788eb707ee0f1c229833c83af061c82741cb81ca3e5a0e0c3dd04c5063e079818f0a62061c11581979fe203947cc418f8a621f7a0c6c293008504fe1f984f7074e04fa0c3c531025a08ac139415d89ee111a0aac531062100b601681ca81ef1ec407b414b8506065a0a1c01704dd05063018186809f18c402740f1802e03c208cc63104f504161bf91e481fb110c0a04035830a00d207bc635119103ce31f893081c715f427e40c181ce3e2a054c6e120f5029606a81bc80e300d4060906d00e23c9c232824500f202d419e83ad038201242b380a5060a0574031814880e302a401a80c120da08fc03882cb04c23aca054c0350912412a02bc05701520f1a065c2af042d0306060807106f600d40658f27016a21a49ad8eb30042200c01a807900cd032e03887eb00e2030401a907119a205ec2aa8027091a0e04321826100c23e3c7598415102e077c2e9870f080641bc1a68105049a09ac14640c180e21d1431b867506f6190c01a904b0e5a237444790710f620acc0be8f27115e0a241a74071806a415c038904b01821bd483640c1806a415c038904b07a6030479380f30169030601a8079017305cc0334071806a415c03c84891e4e117c19e8049240e052a033c7c70091017e11f850680770d0c6de40358076017c000848900f204ec024803501ca16cc15e837f00023ed438a8e8701ee0aa41ed87350e4e09fa01ac001091200d409d807900920cb412e803500f2019a01dc05f0076000405c80710182032c071803b000201e424481730d3e0122071c071072e0302065c489072e432a060c001007600d403c90ff02e63f34072804880e300ec22e80c103ae08fc28b80710f3e046441688290f821b1c3e8918f225e30dc1d888430846088c34e83d90b2e16fc17987311856398428e40c1883200ec01a8001047e117403c81cf01c6215c1e78fcd188a039416440b980be00ec01a8001012e01e48758e431c8202e424490bf0b6e0f4c07e87d110d24d5c1d8894b0a7e171c24e859d08d902e601d803500f20554875405f8182017c05c80cb00f204ec0248001088a14c431b84dd01b6097408fc0e51f61032e03c813b0092000412e80e509123ea205cc05f007600d400080790172012493682af22920a4c0b9892721fd02e601d800101ca086405c405f80f2032c024813b00f2032c024803b006a08fc8a4926d05260abc02f81d7031d017e02f90de8197055406540db947a15ec2988479050d02e605c8e8c8197036c01a800101ca0dfc38a80cb1d1d036e01a803b03b9030603c80c1023e036c024411f823e01e40728fb7088a18dc7e3411f807601e40e340c182aa030206dc03b000201e4136813b21ba098476f40c1807601e401a90eb00cf04ec123804c807700ec10d80c100ce01e408f406780f2000401a80e9009249b41368067055e050c0b98ef080cf008c1d58067229249b4182874302da0a4c15782bf10a649943b08589064a073c007803f24e2036c0b988570cba1c3c248411f81d201248a482b524d9030610d818d00f2030416f82271d99030607e87d1006a000403c82df0e2a030411b90c6818306ac28c8e5b076a0f3c22981e110ae047c060820e831b00d403c818d046e43da0c6c2b1006a01e4000818d21e605cc108418d8dc61e7c0c6855085bf03f43e89357098e16da164d2070091086e073821a856300d403c82271dc108ee2b880488437086c03c82378be2084210dc237006a000410d914905260ac41308e8f04763a52158cfbb1f8208ee8d086e30d7508de03c822784da08420d9c45d01f101c611f845d036500d601a813b00e1050e0bc845d09a63632038c22700e200d41368142845f144415788b88287000401a9149052605cc0a18eea844f01c401a8001044e08bc13680e724da05cc1638e9109663a52117c07901ce09b4745422780e2000401a806701ce08bc1bd8027044e0032117c26d1d11089e182806702da142442992650b0201dc0eac2e3037905e622e823f16ad03e645b8b53227213441da40bd81ce3eaa05cc2611f7101c6000803524da452416f801b00ce05b415f80b91006035403880f9017901c606a830500ce215c204840702da214c32e807124c905ce936914905be0afc05c4035806a00ee2448000806b00d401d80790092) (q (ReplayFast.packedGroup 6 0x19c0008f8b02760ac2065c3bf20bd0326089907080cf0464065811b20964184087903f0872019c79383dd1112026a033c11b0232418434580c9021e40fc044811320e2223c837850900ce0dec938926d22920c140b68853063e0afc135858104f2075208dc68b0192044c08c824501ce05dc7cb40cb8912043c08c80cb207e3c9c8308465067a04947f340cb821e122408c824522da1f1c07380491dee49b423280ca82330e3403c8153021f1a2c0874113823205a2087c0f3019300dc16f403987aa0b1201bc037007204ec0aa40a387ba0eb443b81f0811b0f543e5408586fe021403440398756023420b80c904be117401b80390276013432680a3021e096478f8243154204d409984a4821f04ec326845d1262043c61486331e42144479483d319fa21c458083728193023422e8417006e046c064811302760134051824c82270b0c148856b05e6482c0fc85a3046a10e489640c9806e046c0468039014603240898eaa81930af422e83ab0226032475d411387aa044a064c2c30ad624c4319813b091603248cb83ed02a210d40a583568237023401b8039082e035e09d82f50099023601b8227006e035c46a864d057a19e42c581fb0836023418782c30a9613b4389814c821f0b0c61482910a22043a06bc91f006d027e28885c8811b01e433c858b0836198c78f85110bae2ddc2b2408586fe16343ae808502b21d6c08d852308d100de01b8302810f01e41c68fde806f021c1378087006e027c20b9269207e08fc0468f2702420b3a046c45d011a21c44149373045e444204fc087071a4182043c087082e08440438179082e0ad2043c24501d2039c1c68f72806f0c0c043841700ce00dc0439269013e05e4759409f813e49a422e86a710e21fa48978b0102f20c2c793409f88ba0944046887110524dcc35385111d5620d445c408d9602139201bc039006d021e178838d059100e604f80870072035c046804c82bf1b7c0af40d78276027e043906d2602021e0b1803905c6013410d80a3049a058c04f80870a960b0c2b580d68437058c01c82e30435043e1798564813f058c01c82e3009a086c051809f04990326161829105e6152c75c82ad0dbe0b9c0649130813f1014233854b00520b0c3dc82910ad6043c17982ad0a220b9c9b985a310e208d404f42e38276058a097d12f160204ba0b1c03905c60c443e3804902c640fc22e8125824a122493680cb1e4d0c46934806685c7058c01c82e3042205e607381788617018c09741799f0e05e42f88f9682f31464903817885c700e415ac0e924d20122128c2c302da22e427688fa82c700e40b1906083071b84833416380720912048c23f04a1014688a81cc807300e41c682f0807300e4391818280730eac01c82bd056900e620b806b007216340b182e309be1384028810b09f6112421685db0932024425a82bd0b750bc613780e92695050e032814285c7099c498420983be082216fcf8b01ce415a03dc07b1fc50ac60728fe28217042c158822705930914830425787b6095a158c07922da0ac2034c069229d0ad67cb80e51fdd0ac603c903f0cee00e40a9423387a608ca154c60f0fa221a41ba423384661f0a12bc3310761042e085825704890a1e0748044848b039c7c6417f87b620da095c4eb1b21042e0bf810b027604aa0b1c58d09be13842a9806b09f611240b1412ba0ae4184835906d02563c9c122904b0ce60f7443b42459e4e11ac122846f1d6601ac0c8412ba0d604ac82583d3050e017c759428786fa006c401412b82563acc13fc1df07b600ea085c2570216011213dc6df057a41a2139c2bd20bd050e224801702860cdc474426f8f8e3f9a12bc07902fd091e0728f94846722846c8415f82be22da0f2c46b048a11ba0bfd03d071a054a0b7d16d207d058e234842c82a709347ef40938006001c049412f87de1194121884b1021048e26a84cd22fd036e0738f9c811301c401a906a80af1b041fa4001800214c426e80db09c60cfc46f817f004e229c6688123011204bc0a9803503ca015c0b190f71dce11c42a24163800214c4668817f11be137427181230112009c453822b067e036c0978153008a00d40f2805702c6091c116816f1dc5058e87a90f902c63b920f2d06520d2418c0b7906682a714c446f808902fe048c0008cd1004e229c19f84dd09c6036c0979099213e427436f860f10d2054c1308ec0825f431c861907f218a05bc86040898002009c1bd884f025e048c11981e502fe00d4298800109ba036c27184e10ace009c4538cd10b3215642ad8089021e0f1c15784530846220c88a82570dbe41dc2fe8eba84af41e483a81cd1d7108ce298800109ba138c19f817f004e229c0f2808904661b7c85690471d92198414b8fa68467237c298822b009a0cfc0728fa483cb0984000412f8246000429884dd01b6138c2708567067e05fc01388a719a204bc0f280570b32121c2ac83c7021e114c157842311062c0488a823317c6435445f8ed484673b4c86981cd21ad07962988001004e229c19f84dd01b6048c27085672112421c36f859916a6121c0f2412f825e00d4826904f20a2414c0b7c755047e1b7c364890d226104be81c9089210e420c19482971f31015e000853109ba036c013837b002200342cc83fb00ad048e000853109c205fc01388a702460004013853119a2) (ReplayFast.packedGroup 6 0x42fc382815f21960f048674103a4da0abc0318305002a025414f82a3248a17c415f8103033600fc0a480c70ace073c14181b5179e490c4168435231e108412640b5812a3b3c24480b4833344048818fcd0dbe066217ec2f101ca0bd67e8815f1fa50bc6814815f205501d603a8338816b02547678ed91dbe02d473e42ef90620c220e3c1c700890b8621c81fe8573039c7d741dd83ba4092146c6510d3109e60228f7d03b640a20c3c18705c20a32083cb49116a22dc8e688ab020d098e00a839e84af126c77d414380d22d2432d81431e09089e1d292290751059e0b38666819f39d40678f02841f0254066849b1e01081607280cd09363c520f4c66501ca46ec81241d9853e135a0e0c4f31b221ba40cc8ee88343188c14f8205034d066686f8101219102d600c862908ee02d20a5c1cf0791041e89c8256814719dc9cf409588fa0dfc05182cf0296028c0f581e905c6041c00a8291051e0ae400e813d007e02540cc80dd03b2114425c8058820f0b8c0a580a3020e07ac0f4801503820ae414481a0838300740f5801500020a341b1829f027a00fc04a819901ba083a04ac19b007e037404a410783d60b8c17340a3802a028c93683c5020e08aa051c27903d60b8c1738001002a0c2415e80a305ca089c7db81c11df9089e00082270936039423f42279e9a39ec7a888a51ea5028e15e81eb05c60b9c00a830904f20b94177826307ba028c1138fc484c715dc7818f091cea098c3e542ef85de028c0b242ef8aee1f2c072849e84f30dfc000814b002a0c2415e915105de126c17890bb0dbe09e2177c2ef1df50bc605183e909350bbe0728f0e85cf00543118043053e22620f4c5af03d10b96030801506fe453a0a5c14b05c70c04171414b802a04ec314804305460a7c05784f70b8a00fc0cd80c707fe052a09ec03f033604f2171c2bf05210b7e17f829085af033477a407f80fe05760ae81fa847300640344003800608e2162c37f00b5098e1e982630abe1cd497a42b1a1d60ac41e9803a856343ac876808321e109b633c872f0bba0d2a131c2c5117d08f629983ba83771ed40dd423b86f6009a0ebc67906cd07460cd81a482b718d4177408387a618d43d88083055e47c43a585110ea610a49ab4083836a020c41285111156056a0ddc3b90f2906063d886750dfa07440d440fb80ca03ea0bec23f1025050e3e991cd100d03ee33c818080eb18a422e81d70fa2463c1d88075108503de31780fa804f009c928402d8c7e00b207ac001028501a61be80688153058c81f40318062058c78f807901523c9c77b80cb81ca09b2064c677036102a6018850280e31d5416b80f50df500c606580a90062415c0a6821d20c218dc1bd8163207e47bc038872b111e0322054c16322da00c40608135043a0914054837b0c6e19d430e8163047a05f43d885750d6203dc147845305e606ec8e9417d89361b8c18340a9806202a40a3905c815305f408980a882fb01e4074804924da0abc2654087860a05f2018c0cb02c600dc0438031207e01e4830845f01124da4825823b20e2098c9b584391106443c88a873526fd08ee01b807920c202249b4904b0f620b9421841fd8cee0bf2018c03102c645b20d8c2fd021500c60d8803101ce05ac7cb4031810e06c401b80310377105c2b38571073a0c1402440318f6218d433a845f082e0eac21186dd1106144488a838f23e210c401841b180f20912043c0cb02c606c4043903f00f21454131408782c607f48228087037603a42f88fde837706ec8234087a07a03a404341fd8362058c0fe823b0152117c0b5936b20a508ee22f823b0dc20ac41d68877099e23d211dc0370cea1ec422f807902fa2d4c182823a83fb01e40a39066836300dc0658163036240fc03c906126d202220d8c379006e19d41d5816303624d74085816b035a411a0d8c163036207f405480f883fb058c03c81b1006e0eac0fe82df0a221b8447a82b110ed06c61bc8037075606c408542df80f200dc1d581fd0a224162158c3dd2089098e825831320c1032e000826305be032c27f8f8b276a0ac2065c00105be058c81d905d0942032a16fc03705be19dc20b82630002058c17142df82c6098c1df803700020b7c9b480a302150b8e9ae810a85bf40f42b082e2859b0c6408542c5a39a089a131c00100ce058c1df8001058a40ec82483dd00f2098c82a42c586fe19d4162862d059a0b8c16f8b4907ba11f481e42df85ce01e416f42e7a0d21b7c83342e381461e2c16fd0470dbe4112162c0010216117c051903907424102051c45f0145019e01b8066856b1b7c3c5411f823e402213cc001077e42f2138c7d30fa909be0ac90ca84d71b8437190da849b43c436f90ee845f10ac872422790d60f2a10dc46b00b904be3f4812e842311ac7e3420f881601620aec4fb0b16106c138815c81f3117c07c41f980723eb2078c61701e107d675083d5200901ae2c6806b0cee1aaa0f8c02924b9027e270809f09bd075611593b50b1e05b42968523091217aa0b1c0f302c506ce43184aa82f31b8c1db41698dc61b848744163856e058c0ac806780ce416a0b1c03702b318e449840a98dc602a20aac1b309a613548c3415181ca40a20a6c06720d904d60339300826703a47c04125816e4042090c43f116d046e107866c823307d401f410f87b6164a033c68b006e)))) (q (q (ReplayFast.packedGroup 6 0x1a240928199016a041a02bc0ad0022015c00d8091071a02dc041865b01d20b5a05bc0e700ad02b602b8091000a01d600d821d071a039c03a40578122018c002801b043a0e3404a805703b206d4151812f0279015e092868900ae0bd40cc4057824a1a240728056813b02d41024091800a06bc00d407581d2033c740406381f6006a02bc2f1204900ee00a81d08037006c04a805700760db4908809101ce03a402287ab1f0900ee00a80630036001402b81a105c607ac01f80750c2e18c408680e701d200ec02240738ade0a42031c0570be20a1c2f8801b000a015c08980e901ce00ee7c081551ef100160fb8073000a00ec0d080630251015e00d805700660a9c976828f03d60abc1808117007e080444e8225242202542a1823f067102461538623024e0cbc1ac862f02be05d43d087dd0f021de415d868f007e08042b940338c5a00ca02bc0150036015c04a809d038e07ac0d08073012a0b8c01f80750c6202d4081812501ca02447e7409d83d6006c0d0805700e6043430b807505c600fa03ac62304020694140811a80e707dc00281a103d601cc097803e80e718b4311820100e61b3c2de866c80af015c00d81290c46076438d819a80c7188c0c083010335015e00a801b0be2068404a81eb0e3600fc10081c70076188c0d28c2b044a188c04a82f3044220ec089805701ca02dc07b8fce80af409c07b9010807718bc31181f70cea1ec400580050012057c37e81a103d60c04144803f23e21d2c10086cf0aae19b492386b28067189c33a82ee80370a9400d8057012a00ec30a8629006605e40318187012a00ec30a862900ae006c073803280c7025401d86150c52015c00d803300c603440738e8b1f923f141168fca80c7006c02b80950076185431480bd006743bc8758fc3049a42fc279849b0cca3d5438a8ede8037015c01d81eb0c26006c0868063006600bc0a880e7015900ce30981eb021a01d404e80e7116e056c0999115039a00ca03ac6290ca1018e00d80570076185404a819d0936018c03a87151e0101d604a862900ea184c0f5810d0c1e21a40728278833b025401d80570036184c0f580b5021b49b418283eb010d01d686790cb083e051200dc0570076006c086807502a3039c07481ba813b1b8c370808306de40da03ac0750139043601d8057003602740088629030a043445b849b11e61944309926d010e151c15787a51e923d1c6bf8f42813b054404e80e70106056c307886901d24d6c7bf409d8c2a49b48a482af033e49c4073809c82a318a43098611030a04340738e871f6a3ebc08387ab00563ea2086c6e30dc2113a00dc68b00ae00ec04a806300ea04347e981d30316126c00d8f00821b007407287e280eb1854167406380ae00ec3148095021a1a6434480631f9a074c21c81b280c7025401d86290d121a6403184f302a1018e04a803b0c52015c34c807500c607a2086c6290c2a184c04a818524da452404382af033e1e94938810d033a0ccc21c849b036e13cc0e941b78e5607fc776419d833a06dc39585fd1dd906de36f84cb09063d7a0ced1030bfa3bba086d0cf219a12547a04057807618540ce8057021a039c7e486e1030f126c38a8efe821b015c0ce8187007606dc0e4813301d205540898f78815b18a430a8095021a02b412b41c981ce015a0dbc0110c2649b40438547055e1e940738147047e06dc4149115186e22dc34e86e108ca3c1a0a3cfd9028e3c1202bc09500ae3f0c2f8816480af06740178187007618a430a8095030a17c40e480e51f9a3f3c7d687150872015c78041c98c2a1fdc81290270872015c142419d830e00ec3148095033a07242f88286839318a42f880e701d219440ddc2d31f0506760dd90eb1dbe43b40ce90be837717c4344811300ea42d48658705219106a67e7819d1f59061e28d803b8076061c00881d90352066c180828e830f00ec0c341b5802207640d4819b046204be180812e830f06ac00a8187034d05d618082c10515057e002804280770a8c14f803b02930b8c09e412f8cea06ea081d0110122409a05ac1d300c7018c36f815080c70394815403b8206018c0a4801500760a7c15180b5025e22dc5a491150fa6201c099412f8dc21aba05ac745016a03a4067cf831efe3de41048f8480c7052400a803b24da0abc08180cf025e1b840318fc8825f2f3c5a481cf03be1f4c0d2815f1fa9018e0318fd91fae1c140e68fbf105221240978f06819f49b41578015053e0a8c33a80b5010e020c067415f844a469a0a4c03b0292040c0adc0e91d01052600a803b053e0a8c93682af02063a4c74786e10cb639d44248e8910ba072474880b51d29040e073803a819f1ed40cd81e1034902d61e0828902b50276041849b019d020e371867e8077025404181c7010600ec04a8113013a025401587e2813b00ac0728fd303a605d2041d1bb0077025405a8103007601d487790eb21ba057c0ef82b080eb0e04092807505fa066203ac1dd03be1c140418338807702540a4807521d642fc86e81df07b60de401d809c8293049417e81dc80eb025434c8379042602540928015012a01d2081c0950d1102d604a926d055e02d4081814921de43ac7e184f30bf905261c0926d055e02542f882e10331040e76c8edf1dd20f4c1de843918b639f40b98eea816b0c1404a82a3016a040c86690c9216a) (q (ReplayFast.packedGroup 6 0xba417681a68193058c039c00300e502e62088f9c815b0b8c60c807b8a960c740f6407781b6425a027c04f08261b641b5877326c20502009c013015a01dc0098035017101de03d86370026006c01a8f8a802701ec31c801301ae0e3403b407b81ce004a03bc6390c5a18d431b801300ee0364071807b215a42640b58f3680f718e400980db0c7218d431b807b002601dc06c80e3019205ac06a80e909520642071d09502ee422a06cc48900f5035e0748f7481ab083473c40d1a56a4e148a3407780ee004c31c80db002618e407380e9071a3dd2066c0e51fe501de31c8637002636ec066807b0026081c31c862d184e01dc31c92250c6a18e493682af01120f6c28c8e5b10e6209c55980cf81ce3e92066c0130c6e18e46dd86110c3218e403d80130c6a007400c80e907a212a48d740c98c7218d4009808981ce3e9a00ec0190dc61b8418490b2802718b431c80892142007405486350c6e01ec06080190612429485386df211a186430892711e6a004c2bf9096803b18e4044862d0c6e01ec0648619211a428484b801d09123cd200ecf9f003a21fc072886d1fee458497c401d87b63b0c00e80e510063fda009c45f07a205fc0098ec2819303c403d40898036022203dc02700f6039c31c8f9900f6039c31b86391f3601ec073862d0c723e8403d80e70c6a18e47d383d30aa201ee31c8f9f0c7218b431b80c901ca3fdc0b9807a819318e41c680c19fee02fe0728f9e817b006c05a40898c6e18b431c80350112042a05acf9901ce4202052cdbb211902360728ffe810b0ca49ac887c80f7425c846908121420bdc79a4079879e33f203bc0e71d0901360738e8e804f00d4026802700ee087403c407780360874000814c804f01dc0138079803604d2013c077003600c4026817b079e009c03c935f02563e3203cc01b0dc601e4018800106f602f48348319056501e600d8439006205ec1e7838710ce2c0426a8420804f013403b801b00620dec074827d004e005c475407780360134000814d009a006c018817b079e1234000906106f601e4825843910920e1c7c7886701ca2c040248421037a159c03b860a80f3006c018817b000241841f8808880db0354991404d80f22454026801b00da415c00d80c080db006c026803100f201b4046808500f5023600d920320a901e6026806d011a00d400d90570dc6417c03c90550be23e2c1b78048811b00d4026801b011a0dfc05a8f8b01ca04ec13e408d8036417436f8272809b006c03c8035003601b402680bf011a0b2400d936b1a6617842298eb31f1e006c01880e5014a09f2046c01b006e00c40d5837f240606c4046914d1d6102fe026801b00da02fc064906100360912064c01b0c1e21a4699906f03b63e3a05fc04d00da006c307918f10d200c41bf808d11861c54758404d809a02e600d8037017200c205ec18320c1013600d803700da06ac1bf80bd059a0dfc00d80370fbe10e428886b902760c6473b804c817b006c05e827b20cd02f600d813b009a03947ca82bd111e3e5a05bc2b9219101b603680a3803600d4018406d806a006c244806d2096006c47540878cea1ec4043406d816e03bc01a837f003606ac051806d082e0322036c01b1f1208dc030c02306fe1c5403080e302da2464296852300da036405f40b7803601e405b80350036035a05bc2bd003606ac09d804d006a019c9b4810b016e039409b8f96816f006c01a80b7003600d40e540b78dbe091a05ac417003606ac08581fd00cd02b600d8078814700dc824409d84ce041204ac3d31c2a1bcc22f8f048123117c43b8889274e23d2045c2031ab501fe17681a280eb188c1be80a280e718a403f40698046213a031c6d7178d017e030808a80af159c04f405183323ba200dc01b00a20db4361405180ae014402f80e700a3014403a80578036015c0288063071a01a40418145026501a6073806380c6014402b801b0cf2025403481d31f9e448417981eb09b501a604a801b071a19e403486110c461afc0be8689016a0394972902480d3006c33c8537012a006c1c68689016a03945a49025027e409a031c05100d2018c00d838d01ce03a43288e811ef23e140a78f8280d30144031801b0cf20e3404a80650d12049403481d303f101a604a801b071a19e403280e50fde3a8480280392021018e00d86290032014402b806300d2020c0a1406981ce018e00d801900a2015c33c838d012a02d40f5806905c605f45cd807280bf006c02b805f071a03a41a98f8280bf004404a8fcf019a051a028c0510022006c1be8065235d014602b801b06fa19e402d805100c6017c1c68133047e056c04880e905963dfa048c01b071a1942031c05700a2039c02fc01b06fa19e402d809500be3f340d48e8c80bf006c1be867900b6044c04a801b071a1a240729025204e40440fa805e80a3006c1be867900b6015c1c6862900320e14028806301d201a47bf8e811ef23e040f28ef480c7015c0738051803618a41c2837d0cf2016c04a80511f9a3a347e7827f1f71014604a838d06fa19e402d823902fa082c111868901ca20ec8128051204d015e048800500c6006c10e8057013a004400d80cd01ce020c12b860f09361f447848f0311523bf204ec057012201d6008801b071a025404e81d3041d015e02b86110122018c002801b043a19e41c6809500ea) (ReplayFast.packedGroup 6 0x38e23582430c1e04843e883b1079e0904360800f1196420a064c037045200bc01380e3001e117404a80c9006e1b9444780f500920c9c08782d51086108c08f829706d1047e179828f0e860ab41b2832506461b5c0988194821f00bc01380c9006e3e8408782bd026903d637281d481c700bc01380c9082e0472064c0370206090c064841b045214449cc8cc112210326081800f04e2024204ac095006e006c03b800d003603bc7cc80e502763fc204ac02f001a009c03b80ef2106043c75e821b00fb0024053406d857a4222017c06d01de01f4017802700ed00be036807d005e00dc00d80190c5242a40c68095057a42c204ac4610c5204e2017c07d005e22d48b08229249e009c7d1407d80da058c3148019005e010c057829309c601f45e980f51ece1e2c879407d885603bc5e980f500061e2c87c832921f500be15e800d005e01f40138163216101f603680ef001a00bc36f8027027601dc064804901ca3f62036c00d0276047a017c02f21b21b7c3bd8305023d00be077802f0dbe3f6409d80e5089500be7ed813b01ca40d2006c095004e0034854802f006e0a9403b847d001e10e422e841d110245bc0ed8fa0805f009c04a800d04ba00bc099807d0b1a01b2006c00d015b0adc01b409588fa02541528027006e097415b800e812b0254056801b00ee003607084a706fe045c00a802903e20b0c006864d01c502b601b81630b6601da04ac095006e02b40b185b3025311f400740ad87a610e41de86cb12960b4436f886903c616cc05380091d8e10ac77940a7856e040a04ac12905ca0f4c01486c3027e000c0dc80a721f61b7c0568094827f0f4c1de800282530b9400d83d302060ef423e8104815b0f4c816886907bd025604a8e14807f096c01b403d98320bec17184a7007a02b401f81290c9904d60048ec882670a8476241198266152c161825102da22442b5811882670bfc904412f857a0184844812b8dbe01da094c2490b4500ee0f6803a824f11ac6058c3702fe3b441219230822b0454129823503250496124824f007d047648f800e822f00944274061854a03bc0ac8061022e032e0658f988237002475e411781de05640308035022d01860ac8027001e0184013815904ba054a030c06104ba00c208bc0272071044600084c301f203b207dc5110ace4612071c0e3111502561c08095042203ea085c41d0136114c12590a28213026c91540338226429a002c0330009011e02388d0820f1b8403b40838106074a067c35d019d03f607780fc820b006c00740df8006037a02bc3d500ae466205cc0e70171040601a803681ff178c2ef81c281f3247c007848904ba41f2076c0a9000240ea075c0f902050376109909481ab1b8407c40cf86b60d2418d40b9875602e40898fa7000205dc7cf40b99f3600047cf80e923763dd2055c01b0dc2023e184807680ff00047cd80ef00ee008e372802300fe003a011c2bd1f4e1b7c0118fa31f4e1b7c2204023811e008c15e8fa70d16062a04fd36901de01dc081808f056a039411e813b1ffd023e077810300ee0ad415e8fa68117009c0074081857a425203ec3d5013d01de06790a51f4a039409d8ffc80db3e8402cc0e51ff1015633e8ff6801f003c03b40458912040a017c02f1f3a039407f8044805f427401780b9213900be37086df005d003e0078f9c805f427c15e9096801f04ec0b2400980121c52005c439212d0026007802f0c2a0de4004837f0202002c0c2801b00b2080c06a85050116135c02a807d010210ec14c82eb125224944a08937128e16942a780eb01d90166005861503d60522023c04721161194848404788d6117c84d400b804e0df430c800b008e0dfc08080be80170164005837f02020df403b400b86fe040402c8379016a0dfc080805906f602948a482930016040402c810308be00c41b982290155017e1638fa680b3028c005c059001601b202cc059060a1d0a02cc1050202003c02c8255007e0be40ab86a900bd0166004837900160df4007827701ba09d402c808f244612e42dc8450820b0d1c16f41018c2a186419d816281e7098476140ed85b2211408e835503cd037e0b180e105c610ac16180f3095e058c01485cb070603b406f8f651cfa3d7c78086df07b61ad4080887d0a223d040e78295018e15cc26c85a281bf037c25e851901ce39d435a8f02805b0b0c01640df82c60e0c06f40fd80262372027c0fd043a013a081c00308b103ee77d8f03012a3bfa076c0030a1501ee180807a80ff162c40081fb083615e416e84f705b609b2001c00300e3058c09d864d007b482c0f581ed094e00a4292854b18320b0c2d1803d01da01fa001c00301463be411580e51e19000e29980a300063cec77c80e501fe3c32001c07101463cf40008f310dca1b7c08193691e7203ec310800302b9040e0518f3d0dbe3cbc081803108223be2081c0a31e7a1b7c0008f3100e2188c9d18f39088211f479940fb88823cca038c00101463cc479e8f3701f601c479d40fb81de028c79b8f2f0002028c79883d3013e163c07d40718dbe22ec46088b711e6028c03880fb9e1a039477c40718dbe028c46a822b0b1e3ccc77c8511088201c442c8f390f2e1e941d740f79f46084c7d340bf81d202fa03fc1090222144c174807e81c7001c46c810881b70b0c17c82a30515036600991ee81ab))) (q (q (ReplayFast.packedGroup 6 0x39c072830500a21ba40dc9026801b008c00584a7058600942b58291024a01ec0e240038046002c000842b00060e0c07080110d160054006828d0042007c093825101bd00862158383005a0056000841f04d6433a008c00104de039c0ac8fb0801b000405b400b8016008c00080bc8017008c005800d002200540554011802a002c00d8011004213a40474021820a006c0738b33086a1ef47ba401181d2002a006c0230016006c0068305242201dc00880b9003d00461c880d50ace214c081400d80364892005c00d0002006c008800f054a01dc36f90a7001600844338b01083a00cc04391bb2146117400f40338002006c06040218002006c0ed8f9e8023006c0078011004200046058b0106f6006c00780151092040c0058001003606cc04d90a103ee428a010c00100363b0c0078011031201dc307886900420f7c7cf40218002006c761800f079e002c0008c0b1602008400d810b0012040a008c0010036007c6058b010bc23b0c00f801b00120c4c081400d801a000400d80111d8619e4032803904c6007a008c0010036004402a8001003602fa006c2a10002006c761867906fa0a9403b86df214e016c8508113003e00340d690a2801b0f8400d81b90019008e0008163004e05ba00bc001002e008c05a4017922a005c371822901ce017c04c40178002005c00f803500ee1b7c01940358002005c00f802b045203f40df90a3001e122414e8103084a428200bc91506f208a400b8489020600dc007803b006a00f437180e701ed00f600082290912040c01b800f002e00ec01a837901b2428a01dc001122a1884312810700ee428436f821b214e146c85140378002245411482a1006e184c310862507ae041c2298ec31082428201bc0f10fe900d6155912900a5008e01180e7006a035c0114035804624541c68123001d008e0008023001e00d414d821d1d86428c09690a1006e09948534037922a1b7c0eb8076806b08a401a801f0002008c007806505423b0c33c804a804700041148439006a21a48c78037003e0c4c21e8022806f00048c7837308a610e41148037002618c485190a1055604b407980a6806f10e443486fe806b208441f88fe804701f4761401f804e000400f81630149007e00a8035003e008c184800121c61b7c1174023806a03840008035003e005418490e3085643945f1912f004642d4017c629005d007e073801e805f129c90581eb0075007e00082a5006a10ac0b4802f094e1dc401b8fa91f763efc7e0843b0d2203a43aa86651ef2251c744801f066900de01a801506f203a40f88f78806b000400d80a4805f000400a801b005e034c846402f8036000c6dd402380020e0400d908d05863ee408a81c0800b0a8c18b4003802a034a000c02f01460af400080230006001483e909501de01dc36f8034800b00141148023005e040c01b8091025100de00288230fa623fa001c003004600bc0818395025100d648a80048007001448a80230002020401180030dbe01dc23e8060800b00bc01180030062006c01a8037007a003c33b8075000a00fc7d082a91c2a10d42298065085d00fe0028003005e00c400d8023007a003c03a806b006e00d41198058800b000c01780310036008c01e800f00d600140cb403d806e008c01780310036040c01a878a806f008c0178031003600047cd800520fa00d401b807709e600f41bb800e807b00bc01880230002006c7cd800300d6033201bc001004600bc018801b1f36000c345837f00c2189c33b861d013a03940584035805e00c400d802302520014011802f0062006c0818003082e018403b86df006e00f484480351f4d00f6011802f0036040c22f80030cea105c03082c50ad203ec1dd4037805e00c400d80230006105c0308077000a000483e8f9b212a13cc05d8568800b00bc018801b0046000c000837f01de18a403b8037001e001436f809f01b900160178031003218a405784e30036008c0218293006e003c00283bf004603bc03b802f020600043c586c9211e1d5484a4005805e00c40028002806f00bc0398030806b0c4c8bd81da805f009c244891f05ca002401181110046003c0178eab00ae40e2017c0030046003c12e812f1229008e0ac8003805e008c01f802305220c042b582e70005008e23e8023008e00f401a80cb007a00d4007802f008e097401b4035808e04040174023805e011c01b8035005e011c077803d00ee000c310830d027601240728022808f000c311801500860a8c15f82e6805f00bc01ec0c5000500be000802f004e4242017c027057a000484a847d001e00bc36f807701de0a9483e825d00cd00be1bf8269026e0036034810280070004006837f005e000c08b82b700cd00be04b8070801b009c0068001211e0004013802f01f20b9481d402f8002009c8488003005e0a9403b803d04d211f4045403d80021b7c040402f8002424412186c1098603b4114805d0d0e114c0238435042900360178071001900be00680ad001a009408c803c801b00bc006802701a201b40379083023a02cc08d406f819200bc03680d1004e183c3e8811d00de17d42b3843509c20584288807880db009c00680950dbe01b403f813b057a0232068c0c9004e003404a802f0206090c23580e30dbe01b412c86e5000200643148073015e097c27d80d100862f2c0b386e71791) (ReplayFast.packedGroup 4 0x73c0428089214d004e000821d214603a410c40078006081c001800b0022007c00c801b00ee001c0b091fd265e0f3c27180150002006c00590a70026428200ad1fd09c605841e7801f00324cbc00d800b00ee039c7d08fa700270ca40c7887c800f000c0088007003e00ac0504007886a000c0058105001a4c6400080030022007c04984350036002c03b8105001a004c2888007214e428460588b722a61d5489788b311e61ce400a90a30d261a3410f814b0c9d0056314840c800f18a4206800b086a03a400d8019000e005408180e704763dd200ac00b020a454c00d8465031642c2009c0010022007c00180072492185c93184350016006c082800d0026040c60591531602119485181eb021a0422009c0191091004600680030046000400d800b017e0d1400d800b003218a41bc927102060e341e88104801b0004001800b001a009c05486e3208d0036005801b003a0004005801b214e081c095400b805e058a001c00b05860034001802300160384009802903de004400a83e48023004c0f992ed01c2056400840158c7e03fc067831b01b605c2009c0c30002005400987ce802b038497687ff0023000400f842b01be004400a83d307aa013402840158002007c30787d11b220ecc1d884c708d63f3c0e091048023000400f80830522)) (q (ReplayFast.packedGroup 3 0x8c0018001003218a40038043053e1c6c00240018046000c314800706f2084c00080030016008c00d800f003e428485180091d860f6c0dc804480130004011801b0006002c85090a30d820034082800f003e1174314801900860a8c14f8009027a097c12c860106be018a007c113000d003615080230006003400c862900ca11248df839b0002000c01180190c52081c113400d800608e40114007804e0004001800b000e411c0548011003e00c40208177001d001e008801f001a000c005801b0032001c426820700ee013c00980150002428407482171ff10056000801b0016040c00c8629064208948a380c70526) (ReplayFast.packedGroup 1 0x138003002e0002001c163030a000600080230006002c00681050032006c003837901ce03a40558f75022649c4075801e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43694 : (runProg 6 (evenMask 217) (s43694,get4 s43694 0) p43694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h70 h74 h75 h89 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u6 := (R u70 Z247 70)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u85 := (R u21 Z1042 21)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s43694 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7444,(R u65 Z19 65)⟩,⟨Z1028,Z4938,Z1028,Z1028⟩,⟨Z1857,Z5622,Z1857,Z1857⟩,⟨(R u112 Z2480 112),Z6440,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u70 Z289 70),Z3661,Z7590,(R u70 Z289 70)⟩,⟨(R u96 Z1242 96),Z5163,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z5801,Z2016,Z2016⟩,⟨(R u54 Z2754 54),(R Z6749 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R u75 Z548 75),Z3862,Z7820,(R u75 Z548 75)⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5338,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2176,Z6000,Z2176,Z2176⟩,⟨(R Z2971 u50 50),(R Z7046 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4780,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u125 Z2331 125),Z6298,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u125 Z3140 125),(R Z7198 u74 74),(R u125 Z3140 125),(R u125 Z3140 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7465,(R u65 Z118 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4982,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5678,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2551 113),Z6558,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3739,Z7612,(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5227,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2038 48),Z5827,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2819,Z6786,Z2819,Z2819⟩⟩,⟨⟨(R u75 Z600 75),Z3984,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1549 96),Z5376,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2218,Z6116,Z2218,Z2218⟩,⟨Z2998,Z7085,Z2998,Z2998⟩⟩,⟨⟨(R Z930 u81 81),Z4808,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1759,Z5511,Z1759,Z1759⟩,⟨(R u48 Z2361 48),Z6326,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u125 Z3191 125),(R Z7221 u74 74),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩⟩,⟨⟨⟨Z175,Z3525,Z7495,Z175⟩,⟨(R u21 Z1163 21),Z5058,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1946 u6 6),Z5744,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2626,Z6601,Z2626,Z2626⟩⟩,⟨⟨Z349,Z3793,Z7742,Z349⟩,⟨(R u89 Z1399 89),Z5265,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2076 112),Z5862,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u54 Z2841 54),Z6810,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R Z665 u73 73),Z4596,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),Z5404,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2248 48),Z6154,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3032,Z7130,Z3032,Z3032⟩⟩,⟨⟨Z972,Z4851,Z972,Z972⟩,⟨Z1801,Z5558,Z1801,Z1801⟩,⟨(R u48 Z2403 48),Z6365,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7263 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3620,Z7539,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,Z5092,Z1201,Z1201⟩,⟨Z1991,Z5776,Z1991,Z1991⟩,⟨Z2670,Z6645,Z2670,Z2670⟩⟩,⟨⟨Z398,Z3828,Z7778,Z398⟩,⟨(R u96 Z1444 96),Z5308,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5946,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u49 Z2901 49),Z6857,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z739,Z4753,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5437,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2285 112),(R Z6198 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,Z7154,Z3075,Z3075⟩⟩,⟨⟨Z1002,Z4894,Z1002,Z1002⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R u112 Z2435 112),Z6396,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3351,Z7401,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,Z7449,(R u65 Z27 65)⟩,⟨Z1034,Z4946,Z1034,Z1034⟩,⟨Z1864,Z5634,Z1864,Z1864⟩,⟨(R u112 Z2484 112),Z6535,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u70 Z293 70),Z3670,Z7595,(R u70 Z293 70)⟩,⟨(R u89 Z1281 89),Z5189,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2020,Z5807,Z2020,Z2020⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R Z6755 u74 74),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3873,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1520 32),Z5345,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2185 u74 74),Z6014,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2986,(R Z7051 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4785,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5485,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u125 Z2337 125),Z6311,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨(R u125 Z3147 125),(R Z7205 u74 74),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3501,Z7471,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5007,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1912,Z5692,Z1912,Z1912⟩,⟨(R u113 Z2558 113),Z6570,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z330,Z3759,Z7619,Z330⟩,⟨Z1348,Z5233,Z1348,Z1348⟩,⟨(R u48 Z2045 48),Z5835,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2829,Z6791,Z2829,Z2829⟩⟩,⟨⟨Z621,Z4164,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5386,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2226,Z6132,Z2226,Z2226⟩,⟨Z3003,Z7089,Z3003,Z3003⟩⟩,⟨⟨(R Z934 u81 81),Z4818,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1763,Z5534,Z1763,Z1763⟩,⟨(R u112 Z2375 112),Z6340,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3229,(R Z7248 u74 74),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z181,Z3572,Z7522,Z181⟩,⟨Z1180,Z5063,Z1180,Z1180⟩,⟨(R u70 Z1957 70),Z5753,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2647,Z6608,Z2647,Z2647⟩⟩,⟨⟨Z353,Z3810,Z7748,Z353⟩,⟨(R u75 Z1406 75),Z5270,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2089,Z5868,Z2089,Z2089⟩,⟨(R u54 Z2852 54),Z6816,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R Z670 u73 73),Z4720,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z5414,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2255 48),Z6160,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3046 u121 121),Z7135,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z985 u81 81),Z4861,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1814,Z5563,Z1814,Z1814⟩,⟨(R u48 Z2407 48),Z6373,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7269 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3639,Z7544,(R u65 Z233 65)⟩,⟨(R u32 Z1210 32),Z5100,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1995,Z5785,Z1995,Z1995⟩,⟨Z2675,Z6664,Z2675,Z2675⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3832,Z7794,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1451 96),Z5317,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2144,(R Z5964 u74 74),Z2144,Z2144⟩,⟨Z2949,Z6863,Z2949,Z2949⟩⟩,⟨⟨(R Z747 u11 11),Z4758,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1651 96),Z5464,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2300,(R Z6205 u74 74),Z2300,Z2300⟩,⟨Z3086,Z7160,Z3086,Z3086⟩⟩,⟨⟨Z1014,Z4901,Z1014,Z1014⟩,⟨Z1843,Z5583,Z1843,Z1843⟩,⟨(R u48 Z2462 48),Z6412,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3385,Z7405,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3462,Z7454,(R u65 Z64 65)⟩,⟨Z1038,Z4957,Z1038,Z1038⟩,⟨Z1868,Z5648,Z1868,Z1868⟩,⟨(R u113 Z2506 113),Z6541,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u70 Z297 70),Z3686,Z7601,(R u70 Z297 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5212,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2024,Z5813,Z2024,Z2024⟩,⟨Z2797,(R Z6760 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3878,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1530 32),Z5359,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨Z2990,Z7073,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4795,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1751,Z5496,Z1751,Z1751⟩,⟨(R u125 Z2341 125),Z6315,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7209 u74 74),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩⟩,⟨⟨⟨Z158,Z3510,Z7477,Z158⟩,⟨(R u70 Z1138 70),Z5016,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1922,Z5706,Z1922,Z1922⟩,⟨(R u113 Z2604 113),Z6575,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z336,Z3763,Z7628,Z336⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨(R u112 Z2058 112),Z5849,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,Z6798,Z2833,Z2833⟩⟩,⟨⟨Z628,Z4220,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5391,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u75 Z2230 75),Z6140,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3011,Z7098,Z3011,Z3011⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4827,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5547,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2385 112),Z6344,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u125 Z3248 125),(R Z7253 u74 74),(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩⟩,⟨⟨⟨Z186,Z3595,Z7528,Z186⟩,⟨Z1192,Z5068,Z1192,Z1192⟩,⟨(R Z1971 u118 118),Z5759,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6624,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3818,Z7755,Z378⟩,⟨(R u32 Z1420 32),Z5275,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u9 Z2096 9),Z5872,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2876,Z6844,Z2876,Z2876⟩⟩,⟨⟨(R Z693 u6 6),Z4737,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u32 Z1628 32),Z5421,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2266,(R Z6174 u74 74),Z2266,Z2266⟩,⟨(R Z3051 u121 121),Z7142,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z990,Z4867,Z990,Z990⟩,⟨Z1820,Z5569,Z1820,Z1820⟩,⟨(R u48 Z2411 48),Z6377,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3326,(R Z7275 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3645,Z7550,(R u70 Z281 70)⟩,⟨(R u32 Z1219 32),Z5117,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z5792,Z2004,Z2004⟩,⟨Z2679,Z6696,Z2679,Z2679⟩⟩,⟨⟨(R u9 Z465 9),Z3850,Z7801,(R u9 Z465 9)⟩,⟨(R u96 Z1458 96),Z5326,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2153,Z5973,Z2153,Z2153⟩,⟨Z2956,Z6870,Z2956,Z2956⟩⟩,⟨⟨Z774,Z4763,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5470,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2313,(R Z6218 u74 74),Z2313,Z2313⟩,⟨Z3100,Z7170,Z3100,Z3100⟩⟩,⟨⟨Z1018,Z4911,Z1018,Z1018⟩,⟨Z1847,Z5597,Z1847,Z1847⟩,⟨(R u112 Z2472 112),Z6420,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3394,Z7413,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3488,Z7459,(R u65 Z71 65)⟩,⟨(R u21 Z1044 21),Z4969,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1873,Z5668,Z1873,Z1873⟩,⟨(R u113 Z2513 113),Z6546,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z308,Z3713,Z7606,Z308⟩,⟨(R Z1328 u25 25),Z5221,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2028,Z5819,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),Z6780,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z588 u11 11),Z3883,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2203,Z6110,Z2203,Z2203⟩,⟨(R Z2994 u121 121),Z7078,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z924,Z4802,Z924,Z924⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u48 Z2351 48),Z6321,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u54 Z3175 54),(R Z7217 u74 74),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3517,Z7491,(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1152 21),Z5030,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u54 Z1930 54),Z5723,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z345,Z3769,Z7737,Z345⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5260,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2067 112),Z5857,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2837,Z6803,Z2837,Z2837⟩⟩,⟨⟨(R u9 Z637 9),Z4392,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1579 32),Z5396,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u75 Z2235 75),Z6144,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3020 u51 51),Z7103,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z967,Z4832,Z967,Z967⟩,⟨Z1797,Z5551,Z1797,Z1797⟩,⟨(R u112 Z2389 112),Z6361,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3264,(R Z7258 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z190,Z3616,Z7533,Z190⟩,⟨(R Z1197 u85 85),Z5072,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1981,Z5766,Z1981,Z1981⟩,⟨Z2666,Z6638,Z2666,Z2666⟩⟩,⟨⟨(R u70 Z383 70),Z3824,Z7764,(R u70 Z383 70)⟩,⟨(R u32 Z1430 32),Z5288,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2110,Z5922,Z2110,Z2110⟩,⟨(R Z2890 u118 118),Z6849,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u70 Z706 70),Z4744,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1642 32),Z5429,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2275 112),(R Z6182 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3060,Z7148,Z3060,Z3060⟩⟩,⟨⟨Z995,Z4878,Z995,Z995⟩,⟨Z1826,Z5575,Z1826,Z1826⟩,⟨(R u112 Z2431 112),Z6388,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,(R Z7287 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3654,Z7561,(R u70 Z285 70)⟩,⟨(R u96 Z1235 96),Z5150,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z5797,Z2010,Z2010⟩,⟨(R u125 (R u113 Z2724 113) 125),Z6735,(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨Z472,Z3858,Z7812,Z472⟩,⟨(R u89 Z1498 89),Z5333,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2165,Z5992,Z2165,Z2165⟩,⟨Z2965,(R Z7040 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4774,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5474,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2326,Z6293,Z2326,Z2326⟩,⟨(R u125 Z3133 125),(R Z7193 u74 74),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩,⟨⟨Z1023,Z4927,Z1023,Z1023⟩,⟨Z1852,Z5611,Z1852,Z1852⟩,⟨(R u112 Z2476 112),Z6433,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3432,Z7417,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7445,(R u65 Z20 65)⟩,⟨Z1029,Z4942,Z1029,Z1029⟩,⟨Z1858,Z5624,Z1858,Z1858⟩,⟨(R u112 Z2481 112),Z6444,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u70 Z290 70),Z3663,Z7591,(R u70 Z290 70)⟩,⟨(R u96 Z1244 96),Z5164,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,Z5803,Z2017,Z2017⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R Z6750 u74 74),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u75 Z555 75),Z3863,Z7821,(R u75 Z555 75)⟩,⟨(R u125 Z1508 125),Z5339,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2179,Z6002,Z2179,Z2179⟩,⟨Z2983,(R Z7047 u74 74),Z2983,Z2983⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4782,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5480,Z1723,Z1723⟩,⟨Z2332,Z6300,Z2332,Z2332⟩,⟨(R u125 Z3141 125),(R Z7199 u74 74),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3496,Z7466,(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4984,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5679,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2552 113),Z6560,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3741,Z7614,(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1338 89),Z5230,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2039 48),Z5832,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2821,Z6787,Z2821,Z2821⟩⟩,⟨⟨(R Z617 u74 74),Z4032,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z5377,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2219 75),Z6118,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2999,Z7086,Z2999,Z2999⟩⟩,⟨⟨(R Z931 u81 81),Z4812,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R u48 Z2362 48),Z6328,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3210 u118 118),(R Z7223 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z177,Z3536,Z7497,Z177⟩,⟨(R u21 Z1164 21),Z5059,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1951,Z5745,Z1951,Z1951⟩,⟨Z2628,Z6603,Z2628,Z2628⟩⟩,⟨⟨Z350,Z3794,Z7744,Z350⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5266,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2083,Z5863,Z2083,Z2083⟩,⟨(R u54 Z2843 54),Z6811,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R Z666 u73 73),Z4612,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),Z5405,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2249 48),Z6156,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3035,Z7131,Z3035,Z3035⟩⟩,⟨⟨Z980,Z4852,Z980,Z980⟩,⟨Z1808,Z5560,Z1808,Z1808⟩,⟨(R u48 Z2404 48),Z6367,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7265 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3632,Z7540,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1203 32),Z5093,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1992,Z5778,Z1992,Z1992⟩,⟨Z2671,Z6648,Z2671,Z2671⟩⟩,⟨⟨Z404,Z3829,Z7779,Z404⟩,⟨(R u96 Z1445 96),Z5309,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u49 Z2907 49),Z6859,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z740,Z4754,Z740,Z740⟩,⟨(R u96 Z1647 96),Z5453,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2286 112),(R Z6200 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3077,Z7155,Z3077,Z3077⟩⟩,⟨⟨Z1005,Z4897,Z1005,Z1005⟩,⟨Z1838,Z5580,Z1838,Z1838⟩,⟨(R u112 Z2436 112),Z6409,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3352,Z7402,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,Z7450,(R u65 Z30 65)⟩,⟨Z1035,Z4951,Z1035,Z1035⟩,⟨Z1865,Z5638,Z1865,Z1865⟩,⟨(R u112 Z2485 112),Z6536,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u70 Z294 70),Z3672,Z7597,(R u70 Z294 70)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5192,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2021,Z5809,Z2021,Z2021⟩,⟨Z2787,(R Z6756 u74 74),Z2787,Z2787⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3874,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5346,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2186 u74 74),Z6016,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2987,Z7068,Z2987,Z2987⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4786,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5486,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u125 Z2338 125),Z6312,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨(R u125 Z3151 125),(R Z7206 u74 74),(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3503,Z7472,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5012,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1918,Z5697,Z1918,Z1918⟩,⟨(R Z2574 u118 118),Z6572,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z332,Z3760,Z7620,Z332⟩,⟨Z1351,Z5234,Z1351,Z1351⟩,⟨(R u48 Z2047 48),Z5836,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2830,Z6793,Z2830,Z2830⟩⟩,⟨⟨Z622,Z4196,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5387,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2227,Z6134,Z2227,Z2227⟩,⟨Z3005,Z7091,Z3005,Z3005⟩⟩,⟨⟨Z936,Z4819,Z936,Z936⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u112 Z2376 112),Z6341,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3232 u61 61),(R Z7249 u74 74),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩⟩,⟨⟨⟨Z183,Z3589,Z7524,Z183⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨(R u70 Z1959 70),Z5754,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2648,Z6614,Z2648,Z2648⟩⟩,⟨⟨Z360,Z3813,Z7750,Z360⟩,⟨(R u32 Z1414 32),Z5272,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u9 Z2090 9),Z5869,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u54 Z2853 54),Z6839,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z677,Z4732,Z677,Z677⟩,⟨(R u96 Z1605 96),Z5415,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2259 48),Z6161,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3047 u121 121),Z7138,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z986 u81 81),Z4863,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨(R u48 Z2408 48),Z6374,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3318,(R Z7270 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3641,Z7546,(R u65 Z238 65)⟩,⟨(R u32 Z1212 32),Z5105,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z5786,Z1996,Z1996⟩,⟨Z2676,Z6668,Z2676,Z2676⟩⟩,⟨⟨(R u9 Z460 9),Z3842,Z7797,(R u9 Z460 9)⟩,⟨(R u96 Z1452 96),Z5320,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2145,Z5969,Z2145,Z2145⟩,⟨Z2950,Z6865,Z2950,Z2950⟩⟩,⟨⟨(R Z749 u11 11),Z4759,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1652 96),Z5466,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2304,(R Z6206 u74 74),Z2304,Z2304⟩,⟨Z3087,Z7161,Z3087,Z3087⟩⟩,⟨⟨Z1015,Z4903,Z1015,Z1015⟩,⟨Z1844,Z5584,Z1844,Z1844⟩,⟨(R u48 Z2465 48),Z6414,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3388,Z7407,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3463,Z7455,(R u65 Z65 65)⟩,⟨Z1039,Z4959,Z1039,Z1039⟩,⟨Z1869,Z5649,Z1869,Z1869⟩,⟨(R u113 Z2507 113),Z6542,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z298 70),Z3703,Z7602,(R u70 Z298 70)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨Z2025,Z5814,Z2025,Z2025⟩,⟨Z2807,(R Z6761 u74 74),Z2807,Z2807⟩⟩,⟨⟨Z565,Z3880,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5360,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2192,(R Z6102 u74 74),Z2192,Z2192⟩,⟨Z2991,Z7074,Z2991,Z2991⟩⟩,⟨⟨Z920,Z4798,Z920,Z920⟩,⟨Z1752,Z5499,Z1752,Z1752⟩,⟨Z2343,Z6316,Z2343,Z2343⟩,⟨(R u125 (R Z3156 u121 121) 125),(R Z7211 u74 74),(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩⟩,⟨⟨⟨Z159,Z3512,Z7483,Z159⟩,⟨(R (R Z1143 u85 85) u118 118),Z5019,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1923,Z5707,Z1923,Z1923⟩,⟨(R u113 Z2605 113),Z6576,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3764,Z7630,Z340⟩,⟨Z1378,Z5257,Z1378,Z1378⟩,⟨(R u112 Z2061 112),Z5852,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2834,Z6799,Z2834,Z2834⟩⟩,⟨⟨(R u9 Z630 9),Z4224,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1576 32),Z5393,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u75 Z2231 75),Z6141,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3012,Z7099,Z3012,Z3012⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4828,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5548,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2386 112),Z6349,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u125 Z3251 125),(R Z7254 u74 74),(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z7529,Z187⟩,⟨Z1193,Z5069,Z1193,Z1193⟩,⟨Z1977,Z5760,Z1977,Z1977⟩,⟨(R (R Z2652 u50 50) u51 51),Z6630,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z379 u6 6),Z3820,Z7756,(R Z379 u6 6)⟩,⟨(R u32 Z1424 32),Z5281,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u9 Z2099 9),(R Z5887 u74 74),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2885,Z6845,Z2885,Z2885⟩⟩,⟨⟨(R Z695 u6 6),Z4738,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1632 32),Z5422,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2269 112),(R Z6177 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3052,Z7143,Z3052,Z3052⟩⟩,⟨⟨Z991,Z4871,Z991,Z991⟩,⟨Z1821,Z5570,Z1821,Z1821⟩,⟨(R u112 Z2428 112),Z6378,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,(R Z7276 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3647,Z7553,(R u70 Z282 70)⟩,⟨(R u32 Z1221 32),Z5137,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,Z5793,Z2006,Z2006⟩,⟨Z2680,Z6704,Z2680,Z2680⟩⟩,⟨⟨(R u9 Z466 9),Z3852,Z7804,(R u9 Z466 9)⟩,⟨Z1466,Z5327,Z1466,Z1466⟩,⟨Z2156,Z5974,Z2156,Z2156⟩,⟨Z2958,Z6879,Z2958,Z2958⟩⟩,⟨⟨Z777,Z4766,Z777,Z777⟩,⟨(R u96 Z1656 96),Z5471,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2317,(R Z6220 u74 74),Z2317,Z2317⟩,⟨Z3101,(R Z7188 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z1019,Z4916,Z1019,Z1019⟩,⟨Z1848,Z5603,Z1848,Z1848⟩,⟨(R u112 Z2473 112),Z6422,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3395,Z7414,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3489,Z7461,(R u65 Z115 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4970,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5669,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),Z6548,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z309,Z3719,Z7608,Z309⟩,⟨(R Z1329 u25 25),Z5222,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2029,Z5824,Z2029,Z2029⟩,⟨(R Z2811 u53 53),Z6783,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨(R Z590 u11 11),Z3884,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1535 32),Z5373,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2206,Z6111,Z2206,Z2206⟩,⟨(R Z2995 u121 121),Z7079,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z925,Z4803,Z925,Z925⟩,⟨Z1756,Z5505,Z1756,Z1756⟩,⟨(R u48 Z2352 48),Z6322,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u54 Z3176 54),(R Z7218 u74 74),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3519,Z7492,(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1159 21),Z5034,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u54 Z1932 54),Z5727,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z346,Z3771,Z7738,Z346⟩,⟨(R u89 Z1390 89),Z5261,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2070 112),Z5858,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2838,Z6804,Z2838,Z2838⟩⟩,⟨⟨Z647,Z4512,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5397,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2236,Z6145,Z2236,Z2236⟩,⟨(R Z3021 u51 51),Z7104,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z968,Z4837,Z968,Z968⟩,⟨Z1798,Z5552,Z1798,Z1798⟩,⟨(R u112 Z2390 112),Z6362,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7259 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z191,Z3617,Z7535,Z191⟩,⟨(R Z1198 u85 85),Z5074,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1988,Z5767,Z1988,Z1988⟩,⟨Z2667,Z6639,Z2667,Z2667⟩⟩,⟨⟨Z385,Z3825,Z7766,Z385⟩,⟨(R u32 Z1431 32),Z5290,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2130 u121 121),Z5930,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2891,Z6852,Z2891,Z2891⟩⟩,⟨⟨(R Z720 u74 74),Z4745,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1643 96),Z5430,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2279 112),(R Z6184 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3061,Z7149,Z3061,Z3061⟩⟩,⟨⟨Z997,Z4879,Z997,Z997⟩,⟨Z1828,Z5576,Z1828,Z1828⟩,⟨(R u112 Z2432 112),Z6389,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,(R Z7288 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3656,Z7564,(R u70 Z286 70)⟩,⟨(R u96 Z1236 96),Z5152,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2013,Z5798,Z2013,Z2013⟩,⟨(R u54 Z2748 54),Z6739,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z475,Z3859,Z7813,Z475⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5334,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2167,Z5994,Z2167,Z2167⟩,⟨(R Z2967 u50 50),(R Z7043 u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4776,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u125 Z2327 125),Z6294,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u125 Z3134 125),(R Z7194 u74 74),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨Z1024,Z4931,Z1024,Z1024⟩,⟨Z1853,Z5616,Z1853,Z1853⟩,⟨(R u112 Z2477 112),Z6434,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3433,Z7419,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z7446,(R u65 Z23 65)⟩,⟨Z1030,Z4944,Z1030,Z1030⟩,⟨Z1860,Z5628,Z1860,Z1860⟩,⟨(R u112 Z2482 112),Z6533,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u70 Z291 70),Z3665,Z7593,(R u70 Z291 70)⟩,⟨(R u96 Z1245 96),Z5185,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z5804,Z2018,Z2018⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R Z6751 u74 74),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u75 Z557 75),Z3866,Z7827,(R u75 Z557 75)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5342,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2183,Z6006,Z2183,Z2183⟩,⟨Z2984,(R Z7049 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z883,Z4783,Z883,Z883⟩,⟨(R (R Z1733 u33 33) u50 50),Z5482,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u125 Z2333 125),Z6309,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u125 Z3145 125),(R Z7200 u74 74),(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7468,(R u65 Z126 65)⟩,⟨Z1095,Z5001,Z1095,Z1095⟩,⟨Z1899,Z5681,Z1899,Z1899⟩,⟨(R u113 Z2556 113),Z6562,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3756,Z7615,(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1340 89),Z5231,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2041 48),Z5833,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2822,Z6789,Z2822,Z2822⟩⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5380,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2223,Z6120,Z2223,Z2223⟩,⟨Z3000,Z7087,Z3000,Z3000⟩⟩,⟨⟨(R Z932 u81 81),Z4813,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1761,Z5526,Z1761,Z1761⟩,⟨(R u48 Z2363 48),Z6334,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,(R Z7224 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z179,Z3564,Z7498,Z179⟩,⟨Z1167,Z5060,Z1167,Z1167⟩,⟨(R u70 Z1954 70),Z5746,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2645,Z6604,Z2645,Z2645⟩⟩,⟨⟨Z351,Z3799,Z7745,Z351⟩,⟨(R u89 Z1401 89),Z5267,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2084,Z5864,Z2084,Z2084⟩,⟨(R u54 Z2844 54),Z6812,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R Z667 u73 73),Z4620,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),Z5412,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2253 48),Z6157,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,Z7133,Z3044,Z3044⟩⟩,⟨⟨(R Z983 u81 81),Z4854,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1812,Z5561,Z1812,Z1812⟩,⟨(R u48 Z2405 48),Z6368,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7266 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3633,Z7542,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1206 32),Z5095,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1993,Z5783,Z1993,Z1993⟩,⟨Z2672,Z6658,Z2672,Z2672⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3830,Z7780,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1446 96),Z5312,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2138,Z5960,Z2138,Z2138⟩,⟨Z2946,Z6860,Z2946,Z2946⟩⟩,⟨⟨(R Z745 u11 11),Z4755,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1649 96),Z5455,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2287 112),(R Z6202 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3078,Z7156,Z3078,Z3078⟩⟩,⟨⟨Z1009,Z4899,Z1009,Z1009⟩,⟨Z1839,Z5581,Z1839,Z1839⟩,⟨(R u48 Z2460 48),Z6410,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3357,Z7403,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3456,Z7451,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1036,Z4953,Z1036,Z1036⟩,⟨Z1866,Z5643,Z1866,Z1866⟩,⟨(R u112 Z2487 112),Z6538,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u70 Z295 70),Z3680,Z7598,(R u70 Z295 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5194,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2022,Z5811,Z2022,Z2022⟩,⟨Z2795,(R Z6757 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3875,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1522 32),Z5351,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2187 u74 74),Z6017,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2988,Z7069,Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4789,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5487,Z1749,Z1749⟩,⟨Z2339,Z6313,Z2339,Z2339⟩,⟨(R u125 (R Z3152 u121 121) 125),(R Z7207 u74 74),(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,Z7475,(R u65 Z130 65)⟩,⟨(R u54 Z1113 54),Z5014,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1919,Z5702,Z1919,Z1919⟩,⟨(R u113 Z2602 113),Z6573,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z333,Z3761,Z7621,Z333⟩,⟨(R Z1359 u74 74),Z5237,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2048 48),Z5837,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2831,Z6796,Z2831,Z2831⟩⟩,⟨⟨(R u9 Z624 9),Z4200,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1561 96),Z5388,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2228 75),Z6136,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3006,Z7092,Z3006,Z3006⟩⟩,⟨⟨Z941,Z4820,Z941,Z941⟩,⟨Z1770,Z5543,Z1770,Z1770⟩,⟨(R u112 Z2377 112),Z6342,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3234 u61 61),(R Z7250 u74 74),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩,⟨⟨⟨Z184,Z3591,Z7525,Z184⟩,⟨Z1184,Z5065,Z1184,Z1184⟩,⟨(R u70 Z1963 70),Z5757,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6616,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R Z374 u6 6),Z3816,Z7751,(R Z374 u6 6)⟩,⟨(R u32 Z1418 32),Z5273,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2093 9),Z5870,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2865,Z6840,Z2865,Z2865⟩⟩,⟨⟨Z678,Z4735,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5416,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2260 48),Z6163,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3048 u121 121),Z7139,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z988 u81 81),Z4865,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1817,Z5565,Z1817,Z1817⟩,⟨(R u48 Z2409 48),Z6375,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3320,(R Z7272 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3642,Z7548,(R u70 Z276 70)⟩,⟨(R u32 Z1215 32),Z5107,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2001,Z5787,Z2001,Z2001⟩,⟨Z2677,Z6690,Z2677,Z2677⟩⟩,⟨⟨(R u9 Z462 9),Z3847,Z7799,(R u9 Z462 9)⟩,⟨(R u96 Z1456 96),Z5323,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2146,Z5970,Z2146,Z2146⟩,⟨Z2952,Z6866,Z2952,Z2952⟩⟩,⟨⟨(R u75 Z761 75),Z4760,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1653 96),Z5467,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2306,(R Z6208 u74 74),Z2306,Z2306⟩,⟨Z3092,Z7167,Z3092,Z3092⟩⟩,⟨⟨Z1016,Z4904,Z1016,Z1016⟩,⟨Z1845,Z5585,Z1845,Z1845⟩,⟨(R u48 Z2467 48),Z6416,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3392,Z7408,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3465,Z7457,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1040,Z4960,Z1040,Z1040⟩,⟨Z1870,Z5652,Z1870,Z1870⟩,⟨(R u113 Z2509 113),Z6543,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u70 Z299 70),Z3704,Z7603,(R u70 Z299 70)⟩,⟨Z1325,Z5217,Z1325,Z1325⟩,⟨Z2026,Z5815,Z2026,Z2026⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6762 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,⟨(R u32 Z1532 32),Z5362,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2197,(R Z6104 u74 74),Z2197,Z2197⟩,⟨Z2992,Z7075,Z2992,Z2992⟩⟩,⟨⟨Z922,Z4799,Z922,Z922⟩,⟨Z1753,Z5501,Z1753,Z1753⟩,⟨(R u48 Z2349 48),Z6318,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u125 (R Z3157 u121 121) 125),(R Z7212 u74 74),(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩⟩,⟨⟨⟨Z160,Z3514,Z7484,Z160⟩,⟨Z1148,Z5020,Z1148,Z1148⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6578,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z342,Z3765,Z7734,Z342⟩,⟨(R (R Z1381 u11 11) u25 25),Z5258,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2064 112),Z5854,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2835,Z6800,Z2835,Z2835⟩⟩,⟨⟨(R u9 Z631 9),Z4240,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1577 32),Z5394,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2232,Z6142,Z2232,Z2232⟩,⟨Z3015,Z7100,Z3015,Z3015⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4829,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5549,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2387 112),Z6350,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u125 Z3252 125),(R Z7255 u74 74),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩⟩,⟨⟨⟨Z188,Z3614,Z7531,Z188⟩,⟨(R Z1195 u85 85),Z5070,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1978,Z5764,Z1978,Z1978⟩,⟨Z2664,Z6632,Z2664,Z2664⟩⟩,⟨⟨(R u70 Z380 70),Z3821,Z7757,(R u70 Z380 70)⟩,⟨(R u32 Z1425 32),Z5283,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u9 Z2102 9),Z5895,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2887 u118 118),Z6846,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R Z697 u6 6),Z4740,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u32 Z1633 32),Z5423,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2273 112),(R Z6178 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3054,Z7145,Z3054,Z3054⟩⟩,⟨⟨Z992,Z4874,Z992,Z992⟩,⟨Z1822,Z5573,Z1822,Z1822⟩,⟨(R u112 Z2429 112),Z6380,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,(R Z7279 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3649,Z7554,(R u70 Z283 70)⟩,⟨(R u96 Z1229 96),Z5143,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,Z5794,Z2007,Z2007⟩,⟨(R u125 (R u113 Z2718 113) 125),(R Z6731 u74 74),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R u9 Z469 9),Z3854,Z7805,(R u9 Z469 9)⟩,⟨(R u21 Z1474 21),Z5330,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2162,Z5975,Z2162,Z2162⟩,⟨Z2959,(R Z7038 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4769,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z5472,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2318 u61 61),(R Z6224 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3103,(R Z7189 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z1021,Z4923,Z1021,Z1021⟩,⟨Z1850,Z5608,Z1850,Z1850⟩,⟨(R u112 Z2474 112),Z6424,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3397,Z7415,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3491,Z7462,(R u75 (R u65 Z116 65) 75)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4971,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5671,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6554,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z310,Z3726,Z7609,Z310⟩,⟨Z1333,Z5224,Z1333,Z1333⟩,⟨(R u48 Z2032 48),Z5825,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6784,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z591,Z3885,Z591,Z591⟩,⟨(R u96 Z1546 96),Z5374,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2212 u11 11),Z6112,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z2996 u121 121),Z7080,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z927,Z4806,Z927,Z927⟩,⟨Z1757,Z5506,Z1757,Z1757⟩,⟨(R u48 Z2359 48),Z6323,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3181 u61 61),(R Z7219 u74 74),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨Z173,Z3521,Z7493,Z173⟩,⟨(R u21 Z1160 21),Z5053,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u54 Z1936 54),Z5733,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u113 Z2616 113),Z6592,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z347,Z3773,Z7739,Z347⟩,⟨(R u89 Z1397 89),Z5263,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2073 112),Z5860,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2839,Z6808,Z2839,Z2839⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5399,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨(R Z3023 u51 51),Z7105,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z969,Z4848,Z969,Z969⟩,⟨Z1799,Z5555,Z1799,Z1799⟩,⟨Z2401,Z6363,Z2401,Z2401⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7261 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z192,Z3618,Z7536,Z192⟩,⟨Z1199,Z5078,Z1199,Z1199⟩,⟨Z1989,Z5773,Z1989,Z1989⟩,⟨Z2668,Z6640,Z2668,Z2668⟩⟩,⟨⟨(R u70 Z391 70),Z3826,Z7769,(R u70 Z391 70)⟩,⟨(R u32 Z1432 32),Z5305,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5938,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2892 u118 118),Z6853,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z724,Z4750,Z724,Z724⟩,⟨(R u96 Z1644 96),Z5433,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2280 112),(R Z6194 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3066,Z7150,Z3066,Z3066⟩⟩,⟨⟨Z998,Z4883,Z998,Z998⟩,⟨Z1831,Z5577,Z1831,Z1831⟩,⟨(R u112 Z2433 112),Z6391,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,(R Z7290 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3658,Z7588,(R u70 Z287 70)⟩,⟨(R u96 Z1238 96),Z5154,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z5799,Z2014,Z2014⟩,⟨(R u54 Z2749 54),Z6741,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z478,Z3860,Z7815,Z478⟩,⟨(R u125 Z1502 125),Z5336,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2168,Z5996,Z2168,Z2168⟩,⟨(R Z2968 u50 50),(R Z7044 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4777,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5477,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2328,Z6296,Z2328,Z2328⟩,⟨(R u125 Z3135 125),(R Z7195 u74 74),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨Z1025,Z4932,Z1025,Z1025⟩,⟨Z1854,Z5618,Z1854,Z1854⟩,⟨(R u112 Z2478 112),Z6435,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3434,Z7420,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z7447,(R u65 Z24 65)⟩,⟨Z1031,Z4945,Z1031,Z1031⟩,⟨Z1863,Z5630,Z1863,Z1863⟩,⟨(R u112 Z2483 112),Z6534,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u70 Z292 70),Z3668,Z7594,(R u70 Z292 70)⟩,⟨(R u96 Z1247 96),Z5186,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z5805,Z2019,Z2019⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R Z6754 u74 74),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨(R u75 Z558 75),Z3868,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1519,Z5344,Z1519,Z1519⟩,⟨(R Z2184 u74 74),Z6008,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2985,(R Z7050 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z894,Z4784,Z894,Z894⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5484,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u125 Z2335 125),Z6310,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R u125 Z3146 125),(R Z7202 u74 74),(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,Z7470,(R u65 Z127 65)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5002,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1905,Z5684,Z1905,Z1905⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,Z3758,Z7616,Z328⟩,⟨(R u89 Z1342 89),Z5232,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2044 48),Z5834,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2823,Z6790,Z2823,Z2823⟩⟩,⟨⟨(R u9 Z619 9),Z4124,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1558 96),Z5381,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2224 75),Z6130,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3002,Z7088,Z3002,Z3002⟩⟩,⟨⟨(R Z933 u81 81),Z4816,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1762,Z5529,Z1762,Z1762⟩,⟨(R u48 Z2364 48),Z6336,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,(R Z7225 u74 74),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z180,Z3566,Z7499,Z180⟩,⟨Z1173,Z5062,Z1173,Z1173⟩,⟨Z1955,Z5749,Z1955,Z1955⟩,⟨Z2646,Z6606,Z2646,Z2646⟩⟩,⟨⟨Z352,Z3800,Z7746,Z352⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5269,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u9 Z2087 9),Z5865,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2846,Z6814,Z2846,Z2846⟩⟩,⟨⟨(R Z669 u73 73),Z4664,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z5413,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2254 48),Z6158,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3045,Z7134,Z3045,Z3045⟩⟩,⟨⟨(R Z984 u81 81),Z4860,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1813,Z5562,Z1813,Z1813⟩,⟨(R u48 Z2406 48),Z6372,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7268 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3635,Z7543,(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z5098,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1994,Z5784,Z1994,Z1994⟩,⟨Z2674,Z6660,Z2674,Z2674⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3831,Z7783,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1450 96),Z5313,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2141,(R Z5962 u74 74),Z2141,Z2141⟩,⟨Z2947,Z6861,Z2947,Z2947⟩⟩,⟨⟨(R Z746 u11 11),Z4757,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1650 96),Z5459,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2295,(R Z6204 u74 74),Z2295,Z2295⟩,⟨Z3080,Z7159,Z3080,Z3080⟩⟩,⟨⟨Z1010,Z4900,Z1010,Z1010⟩,⟨Z1840,Z5582,Z1840,Z1840⟩,⟨(R u48 Z2461 48),Z6411,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,Z7404,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3460,Z7453,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1037,Z4956,Z1037,Z1037⟩,⟨Z1867,Z5647,Z1867,Z1867⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6540,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩⟩,⟨⟨(R u70 Z296 70),Z3684,Z7599,(R u70 Z296 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5198,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2023,Z5812,Z2023,Z2023⟩,⟨Z2796,(R Z6758 u74 74),Z2796,Z2796⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3877,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1523 32),Z5353,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2188 u74 74),Z6020,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2989,Z7072,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4793,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z5490,Z1750,Z1750⟩,⟨(R u125 Z2340 125),Z6314,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u125 (R Z3153 u121 121) 125),(R Z7208 u74 74),(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩⟩,⟨⟨⟨Z141,Z3506,Z7476,Z141⟩,⟨(R u70 Z1133 70),Z5015,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1920,Z5704,Z1920,Z1920⟩,⟨(R u113 Z2603 113),Z6574,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z335,Z3762,Z7627,Z335⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨(R u48 Z2050 48),Z5848,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2832,Z6797,Z2832,Z2832⟩⟩,⟨⟨(R u9 Z625 9),Z4212,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1574 32),Z5389,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2229,Z6138,Z2229,Z2229⟩,⟨Z3009,Z7097,Z3009,Z3009⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4821,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5544,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2378 112),Z6343,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3235 u61 61),(R Z7251 u74 74),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨Z185,Z3593,Z7527,Z185⟩,⟨Z1191,Z5066,Z1191,Z1191⟩,⟨(R u70 Z1968 70),Z5758,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6620,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z377 u6 6),Z3817,Z7752,(R Z377 u6 6)⟩,⟨(R u32 Z1419 32),Z5274,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2095,Z5871,Z2095,Z2095⟩,⟨Z2873,Z6841,Z2873,Z2873⟩⟩,⟨⟨(R Z692 u6 6),Z4736,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u32 Z1627 32),Z5417,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2261 48),Z6164,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3049 u121 121),Z7141,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z989,Z4866,Z989,Z989⟩,⟨Z1818,Z5568,Z1818,Z1818⟩,⟨(R u48 Z2410 48),Z6376,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3322,(R Z7274 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,Z7549,(R u70 Z277 70)⟩,⟨(R u32 Z1218 32),Z5111,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2002,Z5788,Z2002,Z2002⟩,⟨Z2678,Z6692,Z2678,Z2678⟩⟩,⟨⟨(R u9 Z463 9),Z3849,Z7800,(R u9 Z463 9)⟩,⟨(R u96 Z1457 96),Z5324,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2150,Z5972,Z2150,Z2150⟩,⟨Z2953,Z6867,Z2953,Z2953⟩⟩,⟨⟨(R u75 Z767 75),Z4761,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1654 96),Z5469,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2310,(R Z6212 u74 74),Z2310,Z2310⟩,⟨Z3099,Z7168,Z3099,Z3099⟩⟩,⟨⟨Z1017,Z4906,Z1017,Z1017⟩,⟨Z1846,Z5586,Z1846,Z1846⟩,⟨(R u48 Z2471 48),Z6418,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,Z7409,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3467,Z7458,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4965,Z1041,Z1041⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u113 Z2511 113),Z6544,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z300,Z3708,Z7605,Z300⟩,⟨Z1327,Z5219,Z1327,Z1327⟩,⟨Z2027,Z5816,Z2027,Z2027⟩,⟨(R (R Z2809 u51 51) u53 53),Z6779,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z585,Z3882,Z585,Z585⟩,⟨(R u32 Z1533 32),Z5363,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2201,Z6109,Z2201,Z2201⟩,⟨(R Z2993 u121 121),Z7076,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z923,Z4800,Z923,Z923⟩,⟨Z1754,Z5503,Z1754,Z1754⟩,⟨(R u48 Z2350 48),Z6320,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3158,(R Z7213 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3515,Z7486,Z161⟩,⟨(R u21 Z1149 21),Z5028,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u54 Z1927 54),Z5721,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u113 Z2613 113),Z6580,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z344,Z3767,Z7735,Z344⟩,⟨(R u89 Z1388 89),Z5259,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2065 112),Z5855,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2836,Z6802,Z2836,Z2836⟩⟩,⟨⟨Z634,Z4288,Z634,Z634⟩,⟨(R u32 Z1578 32),Z5395,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u75 Z2233 75),Z6143,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4831,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5550,Z1796,Z1796⟩,⟨(R u112 Z2388 112),Z6352,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3262,(R Z7257 u74 74),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z189,Z3615,Z7532,Z189⟩,⟨(R Z1196 u85 85),Z5071,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1980,Z5765,Z1980,Z1980⟩,⟨Z2665,Z6637,Z2665,Z2665⟩⟩,⟨⟨(R u70 Z382 70),Z3823,Z7763,(R u70 Z382 70)⟩,⟨(R u32 Z1426 32),Z5287,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2104 u33 33),Z5914,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2888 u118 118),Z6848,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u70 Z705 70),Z4741,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1636 32),Z5427,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2274 112),(R Z6180 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3055,Z7146,Z3055,Z3055⟩⟩,⟨⟨Z993,Z4875,Z993,Z993⟩,⟨Z1824,Z5574,Z1824,Z1824⟩,⟨(R u112 Z2430 112),Z6386,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,(R Z7280 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3651,Z7555,(R u70 Z284 70)⟩,⟨(R u96 Z1232 96),Z5147,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z5795,Z2009,Z2009⟩,⟨(R u113 Z2719 113),Z6734,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z471,Z3855,Z7806,Z471⟩,⟨(R (R Z1489 u25 25) u61 61),Z5332,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨Z2164,Z5990,Z2164,Z2164⟩,⟨Z2962,(R Z7039 u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4773,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z5473,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2319 u61 61),(R Z6228 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3104,(R Z7192 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z1022,Z4926,Z1022,Z1022⟩,⟨Z1851,Z5610,Z1851,Z1851⟩,⟨(R u112 Z2475 112),Z6428,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,Z7416,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3493,Z7464,(R u65 Z117 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4981,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1895 u5 5) u53 53),Z5676,(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z320,Z3733,Z7610,Z320⟩,⟨(R u89 Z1335 89),Z5225,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2035 48),Z5826,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2818,Z6785,Z2818,Z2818⟩⟩,⟨⟨(R u75 Z599 75),Z3886,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1547 96),Z5375,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2217,Z6114,Z2217,Z2217⟩,⟨(R Z2997 u121 121),Z7082,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z929,Z4807,Z929,Z929⟩,⟨Z1758,Z5508,Z1758,Z1758⟩,⟨(R u48 Z2360 48),Z6324,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u125 Z3190 125),(R Z7220 u74 74),(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩⟩,⟨⟨⟨Z174,Z3524,Z7494,Z174⟩,⟨(R u21 Z1161 21),Z5056,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u54 Z1941 54),Z5743,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2617 113),Z6596,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z348,Z3774,Z7741,Z348⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5264,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2074 112),Z5861,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2840,Z6809,Z2840,Z2840⟩⟩,⟨⟨Z664,Z4576,Z664,Z664⟩,⟨(R u32 Z1582 32),Z5402,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2243 48),Z6148,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3025 u51 51),Z7128,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z971,Z4850,Z971,Z971⟩,⟨Z1800,Z5557,Z1800,Z1800⟩,⟨(R u48 Z2402 48),Z6364,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7262 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z193,Z3619,Z7537,Z193⟩,⟨(R Z1200 u85 85),Z5089,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1990,Z5775,Z1990,Z1990⟩,⟨Z2669,Z6644,Z2669,Z2669⟩⟩,⟨⟨(R u70 Z392 70),Z3827,Z7776,(R u70 Z392 70)⟩,⟨(R u96 Z1440 96),Z5306,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z5942,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u49 Z2895 49),Z6856,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z738,Z4751,Z738,Z738⟩,⟨(R u96 Z1645 96),Z5436,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2281 112),(R Z6196 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3074,Z7152,Z3074,Z3074⟩⟩,⟨⟨Z999,Z4888,Z999,Z999⟩,⟨Z1833,Z5578,Z1833,Z1833⟩,⟨(R u112 Z2434 112),Z6392,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,Z7398,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3660,Z7589,(R u70 Z288 70)⟩,⟨(R u96 Z1241 96),Z5161,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,Z5800,Z2015,Z2015⟩,⟨(R u54 Z2750 54),Z6742,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R u75 Z545 75),Z3861,Z7819,(R u75 Z545 75)⟩,⟨(R u89 Z1504 89),Z5337,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2170,Z5998,Z2170,Z2170⟩,⟨(R Z2970 u50 50),(R Z7045 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4779,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5478,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u125 Z2329 125),Z6297,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u125 Z3139 125),(R Z7196 u74 74),(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩,⟨⟨Z1027,Z4933,Z1027,Z1027⟩,⟨Z1856,Z5621,Z1856,Z1856⟩,⟨(R u112 Z2479 112),Z6436,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3436,Z7421,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43694 ok43694)
