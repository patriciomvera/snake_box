import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s21139 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 9372080992216517935150) (lf 1597579) (lf 1597579)) (node (lf 3288670225) (lf 5460875833932270125068) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771093) (lf 9076861049233799479378) (lf 134704738771093) (lf 134704738771093)) (lf 140204578889967)) (node (node (lf 44531361898505) (lf 1071945231127920648) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416639145) (lf 8781325800401094754324) (lf 12416639145) (lf 12416639145)) (lf 8389369885) (lf 3227973)) (node (node (lf 14698373259) (lf 801729254424723478) (lf 14698373259) (lf 14698373259)) (node (lf 1564833) (lf 1071939182068793366) (lf 1564833) (lf 1564833)) (lf 16846266603) (lf 927848736225869854)) (node (node (lf 828759099802173576) (lf 1318980) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 990906280989769868) (lf 134151828045866) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007157) (lf 9372026936926361485336))) (node (node (node (lf 1155211) (lf 8043708259921224646714) (lf 1155211) (lf 1155211)) (node (lf 102266796671155) (lf 97865930522636) (lf 102266796671155) (lf 102266796671155)) (lf 122609976631495) (lf 2105585)) (node (node (lf 679959) (lf 945844441829752844) (lf 679959) (lf 679959)) (node (lf 12819325099) (lf 8781451901190661357588) (lf 12819325099) (lf 12819325099)) (lf 14967070935) (lf 3424597)) (node (node (lf 8117414157133615890572) (lf 801732003941990438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 9003083047152732979222) (lf 46734412161093) (lf 46734412161093)) (lf 8389501005) (lf 1144024269602144328)) (node (node (lf 1417261) (lf 1126008769299300422) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 8781713126461723738162) (lf 122609439694991) (lf 122609439694991)) (lf 1684415537855774774) (lf 7379481342685233922078))) (node (node (node (lf 95118293049483) (lf 9372026965513663807564) (lf 95118293049483) (lf 95118293049483)) (node (lf 16443220149) (lf 7748380186566983991310) (lf 16443220149) (lf 16443220149)) (lf 8120901657) (lf 3490065)) (node (node (lf 30238650343447) (lf 1157518572252381198) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107357) (lf 129752305074196) (lf 12685107357) (lf 12685107357)) (lf 1827033) (lf 3482023)) (node (node (lf 270365) (lf 1125991177113255974) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 7453376409769309945894) (lf 48933166964805) (lf 48933166964805)) (lf 1648379043718479918) (lf 6862891436130552741904)) (node (node (lf 15906218125) (lf 1157555960211685458) (lf 15906218125) (lf 15906218125)) (node (lf 14027448525) (lf 1108000964973576260) (lf 14027448525) (lf 14027448525)) (lf 9445854497302812229816) (lf 8855220876281263800364))) (node (node (node (lf 1216014783430656015) (lf 9298140915524447191126) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 135801968418983) (lf 8707809036785230168078) (lf 135801968418983) (lf 135801968418983)) (lf 16846135515) (lf 3457321)) (node (node (lf 84628054252200188107194376) (lf 1157559254183215118) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 17114325179) (lf 7748380190965030502422) (lf 17114325179) (lf 17114325179)) (lf 1892547) (lf 3441021)) (node (node (lf 161631833538599) (lf 1157533967831318578) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634004080183119200394) (lf 137450094542886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13577380161132323012656) (lf 9371729694952907980816)) (node (node (lf 105015105904783) (lf 1157560360137310318) (lf 105015105904783) (lf 105015105904783)) (node (lf 981902380739748034) (lf 115462277578826) (lf 981902380739748034) (lf 981902380739748034)) (lf 9372081034555501002938) (lf 8855337970971087274030)))) (node (node (node (node (lf 40133852274697) (lf 9371783759039157452854) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702697) (lf 666609715228344332) (lf 11879702697) (lf 11879702697)) (node (lf 9003002018649834406036) (lf 135256305746036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310257855)) (node (node (lf 97316511015053) (lf 725160913262510092) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622745) (lf 747678906567671828) (lf 12416622745) (lf 12416622745)) (lf 14832853149) (lf 3293511)) (node (node (lf 119859250954378) (lf 909815645481811990) (lf 119859250954378) (lf 119859250954378)) (node (lf 1548449) (lf 111060741341206) (lf 1548449) (lf 1548449)) (lf 16040943819) (lf 878301994572759086)) (node (node (lf 1342104577880981547) (lf 1157536168196784198) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1062970472298815628) (lf 11945934898) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 134706483601589) (lf 7600770212876601507868))) (node (node (node (lf 11476787339) (lf 8043744288718243676218) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 108861046964236) (lf 1482805) (lf 1482805)) (lf 135804653068439) (lf 3449251)) (node (node (lf 29139004497941) (lf 1071945231396356108) (lf 29139004497941) (lf 29139004497941)) (node (lf 16845856947) (lf 909808493555908628) (lf 16845856947) (lf 16845856947)) (lf 14967038159) (lf 3408225)) (node (node (lf 10551960966121102950414) (lf 891803996489564198) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 179225630408775) (lf 765703200681836582) (lf 179225630408775) (lf 179225630408775)) (lf 132507057627309) (lf 1080977173353726030)) (node (node (lf 11879686315) (lf 13557309514) (lf 11879686315) (lf 11879686315)) (node (lf 8191291231262545068174) (lf 9076897060438632464434) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204310192311) (lf 9371729702649489375262))) (node (node (node (lf 112711552868493) (lf 8855401038958056620110) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239992635415) (lf 97866064740366) (lf 30239992635415) (lf 30239992635415)) (lf 14564384921) (lf 3490073)) (node (node (lf 100615985504407) (lf 891801246435426318) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091061) (lf 137448886583316) (lf 16980091061) (lf 16980091061)) (lf 1810649) (lf 3252619)) (node (node (lf 1319069) (lf 909820594022334506) (lf 1319069) (lf 1319069)) (node (lf 972891882211819656) (lf 9076689888258703278118) (lf 972891882211819656) (lf 972891882211819656)) (lf 140203773485263) (lf 7379409277394614468624)) (node (node (lf 25841409253391) (lf 15839010924) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432137) (lf 16509747268) (lf 14027432137) (lf 14027432137)) (lf 69827377979483) (lf 9371873825534146887724))) (node (node (node (lf 113811198697611) (lf 9372026973210245202010) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802505322647) (lf 134149948997646) (lf 135802505322647) (lf 135802505322647)) (lf 16846151899) (lf 3309867)) (node (node (lf 119307280507017) (lf 765700457271476244) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819226783) (lf 93468555034646) (lf 12819226783) (lf 12819226783)) (lf 133056612319426) (lf 3383707)) (node (node (lf 100067236446375) (lf 11946696754) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710789) (lf 8781451913285289263146) (lf 59928551710789) (lf 59928551710789)) (lf 1153054011731607728) (lf 7600959357463881646096)) (node (node (lf 131403384938639) (lf 5460875831733246869512) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 130855440597066) (lf 1744981) (lf 1744981)) (lf 68727732084845) (lf 8043708253324154880046)))) (node (node (node (node (lf 110512261177481) (lf 9371873831031705026614) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686289) (lf 8781316788803793485836) (lf 11879686289) (lf 11879686289)) (lf 1761367) (lf 2105473)) (node (node (lf 6493974569610265067656) (lf 1157516373094875148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 9002758786880050085908) (lf 1531963) (lf 1531963)) (lf 16980353229) (lf 3195211)) (node (node (lf 10478164998020239958036) (lf 10805755926) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 2105529) (lf 130851950936086) (lf 2105529) (lf 2105529)) (lf 15772246187) (lf 963877534318641198)) (node (node (lf 96218878664843) (lf 17248600134) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556239) (lf 108863597101106) (lf 61028197556239) (lf 61028197556239)) (lf 1117027414004367540) (lf 9371765730346996776988))) (node (node (node (lf 13624500363) (lf 8855365006862502707272) (lf 13624500363) (lf 13624500363)) (node (lf 12685058227) (lf 666610814739972110) (lf 12685058227) (lf 12685058227)) (lf 9076798002144061571222) (lf 3178765)) (node (node (lf 117110136316053) (lf 1157560353560641548) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124077) (lf 1071938082557165588) (lf 4094124077) (lf 4094124077)) (lf 14966972575) (lf 3244399)) (node (node (lf 12819095703) (lf 945847192018108454) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 7305712385186817523750) (lf 127008023109831) (lf 127008023109831)) (lf 1080994218401956012) (lf 1117009268907638868)) (node (node (lf 15906218155) (lf 1157555959674814538) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092016033906830) (lf 13556596804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9150697582724241866934) (lf 9372026940224896368670))) (node (node (node (lf 918828891648401546) (lf 9298140911126400680014) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957927) (lf 945833992576860174) (lf 101717107957927) (lf 101717107957927)) (lf 14564270233) (lf 3490077)) (node (node (lf 100066162573463) (lf 945844441963970574) (lf 100066162573463) (lf 100066162573463)) (node (lf 4228341815) (lf 9224434967738883866644) (lf 4228341815) (lf 4228341815)) (lf 1777873) (lf 3449251)) (node (node (lf 12081004712) (lf 1071950180607967274) (lf 12081004712) (lf 12081004712)) (node (lf 118761216090248) (lf 8707809049979369701414) (lf 118761216090248) (lf 118761216090248)) (lf 9372026984762366017742) (lf 6420241635954756255760)) (node (node (lf 91277957943850287122137102) (lf 17248977012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399313) (lf 1099009158747635780) (lf 14027399313) (lf 14027399313)) (lf 1702429936633724986) (lf 7600878309163263246382))) (node (node (node (lf 927837190414786698) (lf 725156514947497992) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 9076653869361651925142) (lf 9224470993237368012814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16846119115) (lf 3359023)) (node (node (lf 7969822190145161576584) (lf 891801246838079508) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 516153) (lf 8781451902290172985366) (lf 516153) (lf 516153)) (lf 16577847527) (lf 878297595049787416)) (node (node (lf 1384489) (lf 1157555958064201778) (lf 1384489) (lf 1384489)) (node (lf 130306155323595) (lf 11409063978) (lf 130306155323595) (lf 130306155323595)) (lf 16443662547) (lf 9372026932528314974224)) (node (node (lf 8781442908838841073806) (lf 9076464691784659927048) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 9003074068540780544074) (lf 64327135043605) (lf 64327135043605)) (lf 139105067180221) (lf 9150548926545760272430)))) (node (node (node (node (lf 109962438246537) (lf 9372026953419035902006) (lf 109962438246537) (lf 109962438246537)) (node (lf 1466419) (lf 9002686724887965515788) (lf 1466419) (lf 1466419)) (lf 65426780905495) (lf 1056881)) (node (node (lf 188437) (lf 88520081833996) (lf 188437) (lf 188437)) (node (lf 12685107371) (lf 9002776801278559600660) (lf 12685107371) (lf 12685107371)) (lf 6376087583) (lf 3195219)) (node (node (lf 12684861589) (lf 1157560354231730198) (lf 12684861589) (lf 12684861589)) (node (lf 9445588753034933305504) (lf 8781713111068560949270) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 7584194605) (lf 927851487487967304)) (node (node (lf 837765199746654346) (lf 1157555959406379078) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405666967751) (lf 129754318340146) (lf 131405666967751) (lf 131405666967751)) (lf 69827109511255) (lf 9372026939125384740892))) (node (node (node (lf 42334217707533) (lf 9372026963314640552008) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622741) (lf 9002677718788222386190) (lf 12416622741) (lf 12416622741)) (lf 5973401685) (lf 3244303)) (node (node (lf 116560313385109) (lf 1157507577135939598) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389107757) (lf 108861583835156) (lf 8389107757) (lf 8389107757)) (lf 761937) (lf 3342703)) (node (node (lf 14966841503) (lf 1071947981584711718) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575462789314) (lf 945847186716393510) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 69826572574799) (lf 6862873421732043227152)) (node (node (lf 15906250925) (lf 1157560357721391178) (lf 15906250925) (lf 15906250925)) (node (lf 5436448785) (lf 1107996566926999620) (lf 5436448785) (lf 5436448785)) (lf 13872528070710125068344) (lf 9372026945722454507560))) (node (node (node (lf 25840603766799) (lf 9372062995410194464846) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 108861181181966) (lf 135802102669479) (lf 135802102669479)) (lf 12765696389844770185298) (lf 3227943)) (node (node (lf 117659959279767) (lf 1157554856136638478) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341855) (lf 9224470996535902896148) (lf 8523341855) (lf 8523341855)) (lf 1712289) (lf 3219847)) (node (node (lf 1368103) (lf 1125993376136511530) (lf 1368103) (lf 1368103)) (node (lf 181425459003467) (lf 129753513033766) (lf 181425459003467) (lf 181425459003467)) (lf 9372026984762097385646) (lf 7527055287578597376016)) (node (node (lf 131403519221927) (lf 1157555961956515948) (lf 131403519221927) (lf 131403519221927)) (node (lf 1522266157846528083) (lf 115462009143366) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 138005018534075) (lf 7600896323561772761134))) (node (node (node (lf 9346855575561) (lf 801729253485199368) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 675621312529612820) (lf 3825541145) (lf 3825541145)) (lf 8389369941) (lf 3440961)) (node (node (lf 14698127499) (lf 1071945231933227028) (lf 14698127499) (lf 14698127499)) (node (lf 96718788214909369626001440) (lf 909809593067536406) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16577781927) (lf 954870333855924252)) (node (node (lf 12416524455) (lf 1157562555134066738) (lf 12416524455) (lf 12416524455)) (node (lf 130305886871693) (lf 111062083518506) (lf 130305886871693) (lf 130305886871693)) (lf 16577880243) (lf 7600770210677578252312)) (node (node (lf 3288719405) (lf 97865662087176) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530389) (lf 135254024044626) (lf 119311307530389) (lf 119311307530389)) (lf 9445872510601273245884) (lf 9150666020136072118318))))) (node (node (node (node (node (lf 1589386) (lf 9371765743541136310324) (lf 1589386) (lf 1589386)) (node (lf 7583703081) (lf 9002650696090946486284) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206549) (lf 134156257230956) (lf 134705007206549) (lf 134705007206549)) (lf 140204578889919)) (node (node (lf 82208726765350394861289480) (lf 1157559253780561928) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639129) (lf 9076473705580984451092) (lf 12416639129) (lf 12416639129)) (lf 14832853205) (lf 3162439)) (node (node (lf 102265185861770) (lf 1157522970835828758) (lf 102265185861770) (lf 102265185861770)) (node (lf 2105535) (lf 1098960780235669526) (lf 2105535) (lf 2105535)) (lf 15906726091) (lf 963877533244899358)) (node (node (lf 1400875) (lf 2105412) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 9003074050948594499626) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8389599349) (lf 9372080980121890029592))) (node (node (node (lf 11476770955) (lf 8855364999165921312826) (lf 11476770955) (lf 11476770955)) (node (lf 133053122248883) (lf 9076599801972504543244) (lf 133053122248883) (lf 133053122248883)) (lf 135804116164807) (lf 3219847)) (node (node (lf 679987) (lf 17248124940) (lf 679987) (lf 679987)) (node (lf 16845889723) (lf 9076599806370551054356) (lf 16845889723) (lf 16845889723)) (lf 14967070927) (lf 3539291)) (node (node (lf 1302559) (lf 1157522971909570598) (lf 1302559) (lf 1302559)) (node (lf 5167980613) (lf 9076897045045469675542) (lf 5167980613) (lf 5167980613)) (lf 7315497005) (lf 954875284275494988)) (node (node (lf 59926403964941) (lf 1157562556476244038) (lf 59926403964941) (lf 59926403964941)) (node (lf 131406606491847) (lf 9003074055346641010738) (lf 131406606491847) (lf 131406606491847)) (lf 136905775308983) (lf 7600842271570151194654))) (node (node (node (lf 112711552835723) (lf 9372062994310682837068) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443154581) (lf 91268994875406) (lf 16443154581) (lf 16443154581)) (lf 14564384981) (lf 3408153)) (node (node (lf 47830836387863) (lf 801729253887852558) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091067) (lf 130851816718356) (lf 16980091067) (lf 16980091067)) (lf 1827025) (lf 3506545)) (node (node (lf 270361) (lf 801734202965245994) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 7748524314949199642662) (lf 40136939708425) (lf 40136939708425)) (lf 1648386740299874350) (lf 7600761199080276983824)) (node (node (lf 130304812884109) (lf 1098993768604794962) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448521) (lf 15838576708) (lf 14027448521) (lf 14027448521)) (lf 1153058410315055288) (lf 9371765739143089799212))) (node (node (node (lf 1216014783430770703) (lf 9371927891819419615318) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 135801968418967) (lf 8781596013080202592270) (lf 135801968418967) (lf 135801968418967)) (lf 122610245066955) (lf 3522857)) (node (node (lf 84122774184073) (lf 1157560353694859278) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292335) (lf 91269531746326) (lf 12819292335) (lf 12819292335)) (lf 1990891) (lf 3473789)) (node (node (lf 100617059377319) (lf 909824992068845618) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 801734196724121642) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13577380161132188794928) (lf 9371765723749927010320)) (node (node (lf 131403384971407) (lf 1157562559563251828) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771796639938) (lf 8707809069770579001418) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9372081034554964132026) (lf 9371846805035894243374)))) (node (node (node (node (lf 40134926082057) (lf 9371846809433940754486) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 7453151215494289850380) (lf 11879702673) (lf 11879702673)) (node (lf 1098997070630109332) (lf 137455329034356) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 9445881521099733975230)) (node (node (lf 114908697059469) (lf 1157506477490077708) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622837) (lf 7748380189865518874644) (lf 16711622837) (lf 16711622837)) (lf 14832804045) (lf 3342663)) (node (node (lf 119859250970762) (lf 1157536164975558678) (lf 119859250970762) (lf 119859250970762)) (node (lf 2105533) (lf 9002920917566147346454) (lf 2105533) (lf 2105533)) (lf 16040943787) (lf 900827139535339566)) (node (node (lf 163830319906859) (lf 945864784204152902) (lf 163830319906859) (lf 163830319906859)) (node (lf 1695823) (lf 1071954575231582258) (lf 1695823) (lf 1695823)) (lf 136905641074869) (lf 9371720694350722990108))) (node (node (node (lf 13624270987) (lf 9298122885732774887482) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136852) (lf 115458116829196) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 135804116066455) (lf 3482023)) (node (node (lf 46731190542357) (lf 1157555955514064908) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856939) (lf 945837291111743508) (lf 16845856939) (lf 16845856939)) (lf 17114587351) (lf 3440993)) (node (node (lf 10551960982613844549654) (lf 1157533967026012198) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 179226167279687) (lf 7748398214159633039398) (lf 179226167279687) (lf 179226167279687)) (lf 139104127393965) (lf 1135020368882270286)) (node (node (lf 97318390292621) (lf 17248632906) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 9224471013028577312818) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 135805189939383) (lf 7600959365160463040542))) (node (node (node (lf 112711552966797) (lf 9298122896727891165262) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 8707664921597154050062) (lf 65424633258023) (lf 65424633258023)) (lf 14564368585) (lf 3391773)) (node (node (lf 118208171548823) (lf 1157533965415399438) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992669) (lf 8781713109969049321492) (lf 12684992669) (lf 12684992669)) (lf 1810641) (lf 3277175)) (node (node (lf 1319065) (lf 945849391041364010) (lf 1319065) (lf 1319065)) (node (lf 114362699792520) (lf 111061815083046) (lf 114362699792520) (lf 114362699792520)) (lf 131407411798191) (lf 7526983229984559317008)) (node (node (lf 61026049810471) (lf 17248911468) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948557) (lf 16778215492) (lf 16174948557) (lf 16174948557)) (lf 69827377979451) (lf 9372026947921477763116))) (node (node (node (lf 113811198828687) (lf 9372063014101892137072) (lf 113811198828687) (lf 113811198828687)) (node (lf 135801968320663) (lf 8781713106670514438158) (lf 135801968320663) (lf 135801968320663)) (lf 138003407855819) (lf 3326251)) (node (node (lf 101715094446217) (lf 1157518572655034388) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325167) (lf 801723201607843862) (lf 17114325167) (lf 17114325167)) (lf 958573) (lf 900827137522073616)) (node (node (lf 126455515512999) (lf 17248436274) (lf 126455515512999) (lf 126455515512999)) (node (lf 42336231399437) (lf 9002812842170206535722) (lf 42336231399437) (lf 42336231399437)) (lf 1153054011597390000) (lf 7600977371862391160848)) (node (node (lf 131404458745999) (lf 5534689829625983565832) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 134153975529546) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792886373586534460) (lf 9150512897748741242926)))) (node (node (node (node (lf 110512261243017) (lf 9371900852629469298742) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686381) (lf 9076464693983683182604) (lf 16174686381) (lf 16174686381)) (lf 65426781003847) (lf 1056895)) (node (node (lf 7674638256168252850316) (lf 765700456734605324) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67623924949035) (lf 765693305077186580) (lf 67623924949035) (lf 67623924949035)) (lf 14832738461) (lf 3244363)) (node (node (lf 10478164998020239958028) (lf 17248206870) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 134150485868566) (lf 1450145) (lf 1450145)) (lf 1941613) (lf 963877534855512118)) (node (node (lf 102815948431499) (lf 1062958374515998790) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197523471) (lf 111062620389426) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513849524) (lf 9371783744745506291740))) (node (node (node (lf 1155085) (lf 9298086864632337252424) (lf 1155085) (lf 1155085)) (node (lf 12148170901) (lf 81373390077966) (lf 12148170901) (lf 12148170901)) (lf 9076770979996205891734) (lf 3293453)) (node (node (lf 117110136348821) (lf 1157562552583929868) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107771) (lf 1098959680724041748) (lf 8389107771) (lf 8389107771)) (lf 17114587295) (lf 3260783)) (node (node (lf 14966579351) (lf 1157540564095877158) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489772093634) (lf 7453286337776762372134) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1135037413930401964) (lf 1135026965952036954)) (node (node (lf 103915460059277) (lf 1098989370558283850) (lf 103915460059277) (lf 103915460059277)) (node (lf 7583965263) (lf 1062960569982206020) (lf 7583965263) (lf 7583965263)) (lf 9372058511608756486326) (lf 9372080983420424912926))) (node (node (node (lf 918828892453707914) (lf 9371927887421373104206) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957911) (lf 9530015758) (lf 101717107957911) (lf 101717107957911)) (lf 9150562459341049888920) (lf 3408159)) (node (node (lf 117658348617879) (lf 10805690382) (lf 117658348617879) (lf 117658348617879)) (node (lf 4228341807) (lf 9076870022348193775636) (lf 4228341807) (lf 4228341807)) (lf 2105561) (lf 3473785)) (node (node (lf 1409192) (lf 1157559256062263338) (lf 1409192) (lf 1409192)) (node (lf 1663051) (lf 8781596026274342125606) (lf 1663051) (lf 1663051)) (lf 9372026984762366017710) (lf 7600833256674315042832)) (node (node (lf 97318524510351) (lf 16510099574) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174948497) (lf 1108016358136594500) (lf 16174948497) (lf 16174948497)) (lf 139105067163835) (lf 7896026214343152943150))) (node (node (node (lf 927837191354318991) (lf 1157502079175065608) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651826838) (lf 6124994653782087483412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9224371956933029675210) (lf 3424565)) (node (node (lf 7969822190145161560200) (lf 909815645347594260) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 516145) (lf 9076599807470062682134) (lf 516145) (lf 516145)) (lf 16040911047) (lf 954870333587488792)) (node (node (lf 10920724719606218145800) (lf 1098976176418750514) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912724082829) (lf 1062942977796112426) (lf 114912724082829) (lf 114912724082829)) (lf 16443662515) (lf 9372080975723843518480)) (node (node (lf 8781505959783715651726) (lf 9224038644374604775432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632852) (lf 129756465823826) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513900345131196) (lf 9371909855430677545006)))) (node (node (node (node (lf 109962438312073) (lf 9372062982216054931510) (lf 109962438312073) (lf 109962438312073)) (node (lf 102816619602099) (lf 91268860657676) (lf 102816619602099) (lf 102816619602099)) (lf 119311441748167) (lf 2105599)) (node (node (lf 417813) (lf 141296639967244) (lf 417813) (lf 417813)) (node (lf 16845873339) (lf 801722102096216084) (lf 16845873339) (lf 16845873339)) (lf 6376054815) (lf 3227987)) (node (node (lf 14832345237) (lf 1125988427595989014) (lf 14832345237) (lf 14832345237)) (node (lf 1630403) (lf 9003074039953478221846) (lf 1630403) (lf 1630403)) (lf 68727060930637) (lf 954873085252239432)) (node (node (lf 1053937981860438154) (lf 1157559257941311558) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 122609439695047) (lf 130853829984306) (lf 122609439695047) (lf 122609439695047)) (lf 69827109511223) (lf 9372062967922403770396))) (node (node (node (lf 42334217805837) (lf 9372081006510169096264) (lf 42334217805837) (lf 42334217805837)) (node (lf 16443187381) (lf 675618013994729486) (lf 16443187381) (lf 16443187381)) (lf 8120901719) (lf 3293455)) (node (node (lf 116560313417877) (lf 747686058359308302) (lf 116560313417877) (lf 116560313417877)) (node (lf 8389107741) (lf 111060607123476) (lf 8389107741) (lf 8389107741)) (lf 729169) (lf 3408241)) (node (node (lf 105014031999119) (lf 1157555957258895398) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575865442498) (lf 11140628518) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 69826572574767) (lf 7526956208386795044880)) (node (node (lf 130304007577741) (lf 17248698450) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965257) (lf 14093533252) (lf 7583965257) (lf 7583965257)) (lf 136905775554777) (lf 9372080988917983051816))) (node (node (node (lf 43432789811215) (lf 9372081009808703979598) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015642841255) (lf 111060204470286) (lf 105015642841255) (lf 105015642841255)) (lf 138003542139091) (lf 3260711)) (node (node (lf 13745439023113) (lf 1071945231530573838) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 6567788570245471715350) (lf 12819325111) (lf 12819325111)) (lf 9445732885817342951584) (lf 3277179)) (node (node (lf 30239724216359) (lf 97867339956274) (lf 30239724216359) (lf 30239724216359)) (node (lf 181425459019851) (lf 130853024677926) (lf 181425459019851) (lf 181425459019851)) (lf 9372022478413690945710) (lf 7600842263873569800208)) (node (node (lf 105015105904807) (lf 1157559260491448428) (lf 105015105904807) (lf 105015105904807)) (node (lf 120410953392339) (lf 129755660517446) (lf 120410953392339) (lf 120410953392339)) (lf 138004481663163) (lf 8855274920576303972398))) (node (node (node (lf 26939175854093) (lf 891801246032773128) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 7453160227091591118868) (lf 8120639529) (lf 8120639529)) (lf 6241820701) (lf 3473729)) (node (node (lf 12550660235) (lf 747686058896179222) (lf 12550660235) (lf 12550660235)) (node (lf 1564861) (lf 945838390623371286) (lf 1564861) (lf 1564861)) (lf 15503777959) (lf 981891931620196380)) (node (node (lf 11342766217) (lf 108862456250436) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323533) (lf 115460130095146) (lf 130306155323533) (lf 130306155323533)) (lf 16846315731) (lf 7600842268271616311320)) (node (node (lf 3288719377) (lf 945830694041976840) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206611) (lf 137453047332946) (lf 134705007206611) (lf 134705007206611)) (lf 2089087) (lf 9298239972726016966702))))) (node (node (node (node (node (lf 1122313) (lf 9372026952319524274228) (lf 1122313) (lf 1122313)) (node (lf 7583703057) (lf 5534689831825006821388) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269854716114) (lf 134156391448686) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 140204578824383)) (node (node (lf 82209907429036952849055752) (lf 725157614727577612) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 9224047658170929299476) (lf 16711622839) (lf 16711622839)) (lf 14832853197) (lf 3211591)) (node (node (lf 119857371906186) (lf 891801246972297238) (lf 119857371906186) (lf 119857371906186)) (node (lf 1548473) (lf 1107967979624628246) (lf 1548473) (lf 1548473)) (lf 15906726059) (lf 954870334661230632)) (node (node (lf 32438747504683) (lf 141303082745924) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132620) (lf 909824986230325298) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727597867093) (lf 6346391615862070296604))) (node (node (node (lf 13624254603) (lf 9298086856935755857978) (lf 13624254603) (lf 13624254603)) (node (lf 133053390684339) (lf 891789696731480076) (lf 133053390684339) (lf 133053390684339)) (lf 118211661586583) (lf 3350935)) (node (node (lf 1220629) (lf 1062938032141598732) (lf 1220629) (lf 1220629)) (node (lf 12550824107) (lf 9224173758960495902740) (lf 12550824107) (lf 12550824107)) (lf 17114587355) (lf 3318163)) (node (node (lf 52228882882575) (lf 91270270189606) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463857270853) (lf 9224470997635414523926) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 68726792233005) (lf 963883583041880142)) (node (node (lf 11068316686594672508940) (lf 945866983227408458) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131405532684431) (lf 9003083062545895768114) (lf 131405532684431) (lf 131405532684431)) (lf 135805995245751) (lf 8043564129339985739806))) (node (node (node (lf 95118293082253) (lf 9372081008709192351820) (lf 95118293082253) (lf 95118293082253)) (node (lf 9002857885867424759956) (lf 765690006542303246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564384969) (lf 3424537)) (node (node (lf 3691241495) (lf 88520216051726) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 134150351650836) (lf 12685058221) (lf 12685058221)) (lf 2105567) (lf 3539313)) (node (node (lf 270353) (lf 141298653233194) (lf 270353) (lf 270353)) (node (lf 12101460473106039095304) (lf 108862791794726) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 140203907735783) (lf 9371648630159615164432)) (node (node (lf 8707709976289488486540) (lf 1157560358258262098) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16174948559) (lf 15972810820) (lf 16174948559) (lf 16174948559)) (lf 1153058410180837560) (lf 7600977387255553949740))) (node (node (node (lf 96216999387275) (lf 9372026971011221946454) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015642742935) (lf 129751902421006) (lf 105015642742935) (lf 105015642742935)) (lf 14967070931) (lf 3195179)) (node (node (lf 101715094462613) (lf 725162013311025172) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 9076545764274534137878) (lf 12819292319) (lf 12819292319)) (lf 1925315) (lf 3506557)) (node (node (lf 127005875314855) (lf 945853789087875122) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 97867943788586) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192107217) (lf 7527109330774125920272)) (node (node (lf 105015105872015) (lf 1157562559697469558) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089990970819895490) (lf 9002956974950468698186) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9298289549712696230074) (lf 9371864819434403758126)))) (node (node (node (node (lf 92919001391241) (lf 9371864823832450269238) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686383) (lf 81373255860236) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364884) (lf 9003083094431732973676) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445881521099197104318)) (node (node (lf 97316510998665) (lf 1157507577001721868) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 91269397528596) (lf 12416524441) (lf 12416524441)) (lf 16980353237) (lf 3490121)) (node (node (lf 1286173) (lf 945844442500841494) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 115458787917846) (lf 1515697) (lf 1515697)) (lf 16846250187) (lf 927848737299611694)) (node (node (lf 163831125213227) (lf 1157540566243360838) (lf 163831125213227) (lf 163831125213227)) (node (lf 61028197556295) (lf 1107983372787417138) (lf 61028197556295) (lf 61028197556295)) (lf 1135043461982863572) (lf 7600842270470639566876))) (node (node (node (lf 1400971) (lf 9371909862027747311674) (lf 1400971) (lf 1400971)) (node (lf 12416622771) (lf 8707809035685718540300) (lf 12416622771) (lf 12416622771)) (lf 9076798002144061571270) (lf 3514795)) (node (node (lf 99516339658901) (lf 1098966829160628236) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150620029098) (lf 9932668948) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 14967038111) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 909818394999078950) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167328839) (lf 93469628776486) (lf 179226167328839) (lf 179226167328839)) (lf 1135039063399416012) (lf 1144027568137027662)) (node (node (lf 12684992683) (lf 1157554860163170378) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125297806) (lf 13288128580) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9372063017957968363734) (lf 8043708244528061857822))) (node (node (node (lf 774704907479523466) (lf 9371909873022863589454) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258007) (lf 8781451897892126474254) (lf 65424633258007) (lf 65424633258007)) (lf 16711885013) (lf 3440925)) (node (node (lf 118209782161559) (lf 909815644944941070) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 9003074038853966594068) (lf 16980091053) (lf 16980091053)) (lf 2105565) (lf 3408249)) (node (node (lf 1319057) (lf 11409825834) (lf 1319057) (lf 1319057)) (node (lf 118760746303624) (lf 8781559997477323096102) (lf 118760746303624) (lf 118760746303624)) (lf 140203773452495) (lf 8043492064049366286352)) (node (node (lf 61026049810447) (lf 17248927854) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432081) (lf 1099008059235991620) (lf 14027432081) (lf 14027432081)) (lf 68727731871803) (lf 9372080991117006307372))) (node (node (node (lf 783713206245908618) (lf 9372081028500401651824) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010591510958326464662) (lf 9003074035555431710734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14698569931) (lf 3391789)) (node (node (lf 6789122479188201341064) (lf 801729254290505748) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114325151) (lf 97866601611286) (lf 17114325151) (lf 17114325151)) (lf 892997) (lf 927848735286345744)) (node (node (lf 126456052383911) (lf 1062947379399721010) (lf 126456052383911) (lf 126456052383911)) (node (lf 59928551710733) (lf 909820588183814186) (lf 59928551710733) (lf 59928551710733)) (lf 16577896691) (lf 8043708236831480463376)) (node (node (lf 7010555477762724118670) (lf 7453151213295266594824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 46734814781461) (lf 135253487173706) (lf 46734814781461) (lf 46734814781461)) (lf 139105067245805) (lf 9298086850338686091310)))) (node (node (node (node (lf 92369178460297) (lf 8855401025763917086774) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879653521) (lf 6567716507153875517452) (lf 11879653521) (lf 11879653521)) (lf 47834326425623) (lf 1056893)) (node (node (lf 7674638256168252850312) (lf 801729253753634828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107379) (lf 93468420816916) (lf 12685107379) (lf 12685107379)) (lf 16980353181) (lf 3293515)) (node (node (lf 85837127663781805736230924) (lf 1157559254720086038) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105521) (lf 135249997512726) (lf 2105521) (lf 2105521)) (lf 8389533805) (lf 1144021519950659638)) (node (node (lf 129205167038635) (lf 1157554859894734918) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 115460666966066) (lf 114912858300615) (lf 114912858300615)) (lf 1135043461982617780) (lf 7600977378459460927516))) (node (node (node (lf 24740957921293) (lf 9371873840927309676616) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154611) (lf 8707529813608332689422) (lf 16443154611) (lf 16443154611)) (lf 9076798002144061472918) (lf 3326221)) (node (node (lf 98966516727957) (lf 725160913396727822) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389107765) (lf 1107966880113000468) (lf 8389107765) (lf 8389107765)) (lf 778329) (lf 3285391)) (node (node (lf 12819095695) (lf 17248337958) (lf 12819095695) (lf 12819095695)) (node (lf 963883583378350274) (lf 97867675353126) (lf 963883583378350274) (lf 963883583378350274)) (lf 1135039063399170220) (lf 1144046259834699888)) (node (node (lf 130303739125901) (lf 1157559258209747018) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465169) (lf 1071967769371164740) (lf 5436465169) (lf 5436465169)) (lf 113643749955258445950812216) (lf 7600842277067709333544))) (node (node (node (lf 918828892453732493) (lf 9150666037728258162766) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669491) (lf 1071934784022282254) (lf 135802102669491) (lf 135802102669491)) (lf 1794139) (lf 3522847)) (node (node (lf 117659959230615) (lf 17248141326) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228309039) (lf 9224443974938138624020) (lf 4228309039) (lf 4228309039)) (lf 1777825) (lf 3506553)) (node (node (lf 1474728) (lf 1107978977626996778) (lf 1474728) (lf 1474728)) (node (lf 50033081294923) (lf 9002956955159259398182) (lf 50033081294923) (lf 50033081294923)) (lf 8855513644349823500462) (lf 9371720687753653223440)) (node (node (lf 131403519221931) (lf 17248993398) (lf 131403519221931) (lf 131403519221931)) (node (lf 8855378520966094717072) (lf 1126030756914511940) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 139105067032763) (lf 9150404811357684154414))) (node (node (node (lf 927837191354310794) (lf 725162012505718792) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 6272568606372032331796) (lf 8120639543) (lf 8120639543)) (lf 6241869901) (lf 3350935)) (node (node (lf 10671595659) (lf 945844442366623764) (lf 10671595659) (lf 10671595659)) (node (lf 499761) (lf 9224173760060007530518) (lf 499761) (lf 499761)) (lf 16040911015) (lf 963877532842246168)) (node (node (lf 1333096279248805896) (lf 1157559256599134258) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 130306960629963) (lf 1071950177185071146) (lf 130306960629963) (lf 130306960629963)) (lf 16846348531) (lf 7526974227183351070744)) (node (node (lf 8781505959783715618958) (lf 82472499068936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400518164) (lf 130855977467986) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445872513900345000124) (lf 8855419035764380090414)))) (node (node (node (node (lf 900812294652559497) (lf 9372080996614564446262) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 133603213615283) (lf 93467883945996) (lf 133603213615283) (lf 133603213615283)) (lf 119311441748119) (lf 2105597)) (node (node (lf 679957) (lf 891801246301208588) (lf 679957) (lf 679957)) (node (lf 12819325107) (lf 97866467393556) (lf 12819325107) (lf 12819325107)) (lf 6375989279) (lf 3293523)) (node (node (lf 12684861581) (lf 765703206922960934) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 9076861016248450646038) (lf 1663171) (lf 1663171)) (lf 68727060930605) (lf 963880284506996808)) (node (node (lf 1053944578930204810) (lf 1107994370789785670) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131405532717255) (lf 134152364916786) (lf 131405532717255) (lf 131405532717255)) (lf 66528440148023) (lf 9372080982320913285148))) (node (node (node (lf 1207006484530069517) (lf 8855365009061525962828) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 134702591025301) (lf 82472901722126) (lf 134702591025301) (lf 134702591025301)) (lf 8120901717) (lf 3375377)) (node (node (lf 1237015) (lf 1157516373229092878) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 8707773011286746021908) (lf 12685107381) (lf 12685107381)) (lf 106390194915959185433296928) (lf 3441009)) (node (node (lf 8191210140627843072142) (lf 1157559255793827878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 1071947978161815590) (lf 1646665) (lf 1646665)) (lf 62129856700463) (lf 5829873768000938803216)) (node (node (lf 12684992653) (lf 1157554860700041298) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 1062964968028782660) (lf 5436416017) (lf 5436416017)) (lf 136905775554745) (lf 7527055302971760164908))) (node (node (node (lf 43433863553039) (lf 9372026969911710318676) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841239) (lf 9002920913168100835342) (lf 105015642841239) (lf 105015642841239)) (lf 14832853203) (lf 3309863)) (node (node (lf 84628054252200188107210772) (lf 1157555955648282638) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325103) (lf 747680006079299606) (lf 12819325103) (lf 12819325103)) (lf 1925351) (lf 3391869)) (node (node (lf 161631296618535) (lf 141299190104114) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416455883) (lf 134151559610406) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 8043564121643404345360)) (node (node (lf 96218744414351) (lf 1157560360003092588) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 130855172161606) (lf 133605092925651) (lf 133605092925651)) (lf 9372081034555501134042) (lf 9371783754641110941742))) (node (node (node (lf 44531361898509) (lf 10805641224) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639513) (lf 82473304375316) (lf 8120639513) (lf 8120639513)) (lf 8389369933) (lf 3547567)) (node (node (lf 14698143883) (lf 1157516373765963798) (lf 14698143883) (lf 14698143883)) (node (lf 1564857) (lf 10066886678) (lf 1564857) (lf 1564857)) (lf 1108016365720617126) (lf 878297595452440606)) (node (node (lf 11879653513) (lf 111061479538756) (lf 11879653513) (lf 11879653513)) (node (lf 130306960629901) (lf 8707809052178392956970) (lf 130306960629901) (lf 130306960629901)) (lf 16846315699) (lf 9371729699350954491928)) (node (node (lf 3288702993) (lf 9127362568) (lf 3288702993) (lf 3288702993)) (node (lf 121510330785941) (lf 8781713144053909782610) (lf 121510330785941) (lf 121510330785941)) (lf 69827243729007) (lf 9372026949020989390894))))) (node (node (node (node (node (lf 22541666230281) (lf 9372080995515052818484) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879702701) (lf 6124985642184786214924) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217428) (lf 135255903092846) (lf 990910679573217428) (lf 990910679573217428)) (lf 140204310388927)) (node (node (lf 79724190736521) (lf 1157503178955145228) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622761) (lf 6567788569145960087572) (lf 12416622761) (lf 12416622761)) (lf 16980353243) (lf 3227975)) (node (node (lf 119859250970780) (lf 1157533965952270358) (lf 119859250970780) (lf 119859250970780)) (node (lf 1548465) (lf 1125982378402545686) (lf 1548465) (lf 1548465)) (lf 16846282987) (lf 954870334929666092)) (node (node (lf 1342104577880981547) (lf 909835987185123398) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1062970472097464460) (lf 945853783786160178) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727597867061) (lf 7526983236581629083676))) (node (node (node (lf 1171595) (lf 9371873833230728282170) (lf 1171595) (lf 1171595)) (node (lf 133053390700723) (lf 945832893065232396) (lf 133053390700723) (lf 133053390700723)) (lf 135804116164759) (lf 3416479)) (node (node (lf 1946361877) (lf 1157554856002420748) (lf 1946361877) (lf 1946361877)) (node (lf 138001260109995) (lf 891794094777991188) (lf 138001260109995) (lf 138001260109995)) (lf 14967070879) (lf 3375457)) (node (node (lf 10551816850933027094542) (lf 141298384797734) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1630279) (lf 6567806593440074252326) (lf 1630279) (lf 1630279)) (lf 130307900154029) (lf 981897981551394894)) (node (node (lf 11068532865974057410572) (lf 1157540566511796298) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8781650092566125297862) (lf 9076870038840868192306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140204310323415) (lf 8855220868584682405918))) (node (node (node (lf 112710479126669) (lf 8043744299713359953998) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 801718803561332750) (lf 1499191) (lf 1499191)) (lf 16711885015) (lf 3473689)) (node (node (lf 5838725143) (lf 141296774184974) (lf 5838725143) (lf 5838725143)) (node (lf 12685058205) (lf 135249863294996) (lf 12685058205) (lf 12685058205)) (lf 1826977) (lf 3228023)) (node (node (lf 1319071) (lf 891806195512819754) (lf 1319071) (lf 1319071)) (node (lf 118761216090310) (lf 8781541983078813581350) (lf 118761216090310) (lf 118761216090310)) (lf 132507191861423) (lf 6346391609265000529936)) (node (node (lf 1433647) (lf 1157562557281550418) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 16375513156) (lf 14027448465) (lf 14027448465)) (lf 2056315) (lf 8855364991469339918380))) (node (node (node (lf 113810124972175) (lf 9372081014206750490710) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 130851414065166) (lf 135802505322663) (lf 135802505322663)) (lf 138003676356811) (lf 3244331)) (node (node (lf 119307280507029) (lf 747686058761961492) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325175) (lf 765694404588814358) (lf 17114325175) (lf 17114325175)) (lf 1990851) (lf 3359103)) (node (node (lf 127005875364007) (lf 1157540564901183538) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 8707664936990316838954) (lf 1679437) (lf 1679437)) (lf 132507192107185) (lf 7822257235954015617040)) (node (node (lf 131404458746023) (lf 76974940848136) (lf 131404458746023) (lf 131404458746023)) (node (lf 1089990970954113218) (lf 129755928952906) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9372076526007534436538) (lf 7896134300734210031662)))) (node (node (node (node (lf 110511187435657) (lf 7896134305132256542774) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686313) (lf 8707529812508821061644) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716052) (lf 9224471044914414518380) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 9445881518900173848766)) (node (node (lf 114908697043081) (lf 747686058225090572) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 8781397857995132813332) (lf 16711622825) (lf 16711622825)) (lf 14832803997) (lf 3162443)) (node (node (lf 51129237020685) (lf 1157540563022135318) (lf 51129237020685) (lf 51129237020685)) (node (lf 1515681) (lf 129752439291926) (lf 1515681) (lf 1515681)) (lf 16846250155) (lf 954870335063883822)) (node (node (lf 163831125229611) (lf 13288874054) (lf 163831125229611) (lf 163831125229611)) (node (lf 43435743043599) (lf 1125997771565334578) (lf 43435743043599) (lf 43435743043599)) (lf 1135043461982863540) (lf 9371729701549977747484))) (node (node (node (lf 1663115) (lf 9372026955618059157562) (lf 1663115) (lf 1663115)) (node (lf 101716973740181) (lf 134149814779916) (lf 101716973740181) (lf 101716973740181)) (lf 8191327264458147414166) (lf 3547567)) (node (node (lf 117108525703317) (lf 1157559254048997388) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548349) (lf 1062930883168206868) (lf 1548349) (lf 1548349)) (lf 17114587343) (lf 3211631)) (node (node (lf 10671546511) (lf 1157536166049300518) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 801731997700866086) (lf 127008023060679) (lf 127008023060679)) (lf 1135039063399415980) (lf 963886881576763476)) (node (node (lf 11611234445) (lf 1071967772794011722) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125265038) (lf 945866977925742660) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372063017957968363702) (lf 9371873817837565493278))) (node (node (node (lf 918820095555379338) (lf 8855419053356566134862) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 65424633159703) (lf 9002812826777043746830) (lf 65424633159703) (lf 65424633159703)) (lf 14564368537) (lf 3473693)) (node (node (lf 118209782210711) (lf 1157536164438687758) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 9076861015148939018260) (lf 16980091037) (lf 16980091037)) (lf 1810593) (lf 3424633)) (node (node (lf 12148121769) (lf 17248370730) (lf 12148121769) (lf 12148121769)) (node (lf 972891882211819656) (lf 115459861659686) (lf 972891882211819656) (lf 972891882211819656)) (lf 131407143362735) (lf 9371702673355143708688)) (node (node (lf 61026049777679) (lf 16375881844) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 1108015258624950340) (lf 16174948553) (lf 16174948553)) (lf 69827243499579) (lf 9371756733043346669614))) (node (node (node (lf 927828394321764490) (lf 9372081032898448162936) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9076653869361651925158) (lf 9003083042754686468110) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16846119123) (lf 3457325)) (node (node (lf 7969822190145161576596) (lf 88520618704916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9371806279240076607646) (lf 8707664925995200561174) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 958533) (lf 963877532305375248)) (node (node (lf 126456052433063) (lf 1157554858552557618) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551661581) (lf 945849385739649066) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147) (lf 9371873810140984098832)) (node (node (lf 8781505959783715651750) (lf 81372987424776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135158293) (lf 137452510462026) (lf 64327135158293) (lf 64327135158293)) (lf 139105067180253) (lf 9371873826633658515502)))) (node (node (node (node (lf 109961364504713) (lf 9371909859828724056118) (lf 109961364504713) (lf 109961364504713)) (node (lf 16174686377) (lf 82472767504396) (lf 16174686377) (lf 16174686377)) (lf 65426781003799) (lf 1056889)) (node (node (lf 7674638256168252833928) (lf 1157522970164740108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 138001394393267) (lf 8707628896098669903892) (lf 138001394393267) (lf 138001394393267)) (lf 6376087639) (lf 3342667)) (node (node (lf 10537312397) (lf 1107974029086474262) (lf 10537312397) (lf 10537312397)) (node (lf 2105505) (lf 137449020801046) (lf 2105505) (lf 2105505)) (lf 7584194637) (lf 954870335869190202)) (node (node (lf 129204227498123) (lf 1071965573770756166) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300559) (lf 9002956961756329164850) (lf 114912858300559) (lf 114912858300559)) (lf 2023543) (lf 9371873816738053865500))) (node (node (node (lf 42333143965709) (lf 9371909869724328706120) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573461) (lf 8781316789903305113614) (lf 134702322573461) (lf 134702322573461)) (lf 9076798001593970114710) (lf 3211535)) (node (node (lf 116558702772373) (lf 725162012908371982) (lf 116558702772373) (lf 116558702772373)) (node (lf 4094009373) (lf 1125981278890917908) (lf 4094009373) (lf 4094009373)) (lf 761945) (lf 3309935)) (node (node (lf 14966579343) (lf 1157554857747251238) (lf 14966579343) (lf 14966579343)) (node (lf 1035941177416278210) (lf 8781451911086266007590) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1957999) (lf 1144052856904466556)) (node (node (lf 11879686285) (lf 1107996569813041226) (lf 11879686285) (lf 11879686285)) (node (lf 7583965261) (lf 1098989367538040900) (lf 7583965261) (lf 7583965261)) (lf 13872528070710259286072) (lf 9371765736944066543656))) (node (node (node (lf 1171471) (lf 9298239990318203011150) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1098956382189158414) (lf 101717107859607) (lf 101717107859607)) (lf 67626072694859) (lf 3211559)) (node (node (lf 963870386419859607) (lf 1062938032275816462) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228309023) (lf 9076897043945958047764) (lf 4228309023) (lf 4228309023)) (lf 2105553) (lf 3187075)) (node (node (lf 1474732) (lf 1157560355573907498) (lf 1474732) (lf 1474732)) (node (lf 181424653697099) (lf 9076743931454231822374) (lf 181424653697099) (lf 181424653697099)) (lf 9372026984762365821102) (lf 7379481334988652527632)) (node (node (lf 97318524477583) (lf 17249026170) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 111063962566726) (lf 1728595) (lf 1728595)) (lf 140204578791643) (lf 9371765740242601426990))) (node (node (node (lf 1187857) (lf 765700456466169864) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 6567716511551922028564) (lf 8120639541) (lf 8120639541)) (lf 8389369947) (lf 3408193)) (node (node (lf 12550643851) (lf 17248190484) (lf 12550643851) (lf 12550643851)) (node (lf 466993) (lf 891795194289618966) (lf 466993) (lf 466993)) (lf 16577781959) (lf 900827138327379996)) (node (node (lf 11879653543) (lf 1157560356110778418) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849485) (lf 1098971775351947306) (lf 121509793849485) (lf 121509793849485)) (lf 16577880275) (lf 6420178589958019465240)) (node (node (lf 8781505959233624260750) (lf 801715505026449416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771155) (lf 134154512400466) (lf 134704738771155) (lf 134704738771155)) (lf 9445872513899808129212) (lf 9371927869829187059758)))) (node (node (node (node (lf 9597722763) (lf 9371864826031473524794) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 801717704049704972) (lf 133603213631667) (lf 133603213631667)) (lf 135804250415303) (lf 2105593)) (node (node (lf 417815) (lf 1157536164304470028) (lf 417815) (lf 417815)) (node (lf 138001528610995) (lf 8707664924895688933396) (lf 138001528610995) (lf 138001528610995)) (lf 8523603999) (lf 3391829)) (node (node (lf 14832345229) (lf 1157518573862993958) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 9224434968838395494422) (lf 1728707) (lf 1728707)) (lf 62129722466349) (lf 1080973874818842696)) (node (node (lf 1053944579064422538) (lf 1157560357452955718) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 113813078204559) (lf 137450899849266) (lf 113813078204559) (lf 113813078204559)) (lf 69826975031351) (lf 7527046288075924013086))) (node (node (node (lf 1207006484530167821) (lf 9298086866831360507980) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12685058197) (lf 747675608032788494) (lf 12685058197) (lf 12685058197)) (lf 8120901705) (lf 3408145)) (node (node (lf 2080579607) (lf 765700456868823054) (lf 2080579607) (lf 2080579607)) (node (lf 12685107373) (lf 115458653700116) (lf 12685107373) (lf 12685107373)) (lf 1827037) (lf 3457393)) (node (node (lf 270367) (lf 1157560355305472038) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 1098969576328691750) (lf 44535120453701) (lf 44535120453701)) (lf 69826438094895) (lf 6420169578360718196752)) (node (node (lf 15906349229) (lf 1071972170840522834) (lf 15906349229) (lf 15906349229)) (node (lf 7583965201) (lf 1071972167417741380) (lf 7583965201) (lf 7583965201)) (lf 1153058410315284664) (lf 7600842279266732589100))) (node (node (node (lf 43433863667727) (lf 9372081013107238862932) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617327796375) (lf 115458251046926) (lf 100617327796375) (lf 100617327796375)) (lf 14832853195) (lf 3326247)) (node (node (lf 84628054252200188107210760) (lf 1098966829294845966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325087) (lf 7305658333195195957270) (lf 12819325087) (lf 12819325087)) (lf 1990887) (lf 3416479)) (node (node (lf 161631833489447) (lf 891810593559330866) (lf 161631833489447) (lf 161631833489447)) (node (lf 8043708269824413548682) (lf 135251071254566) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 111225898279995991998988336) (lf 8855220860888101011472)) (node (node (lf 131403384971431) (lf 1157562559026380908) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 134153707094086) (lf 133605361377491) (lf 133605361377491)) (lf 9372081034555501134010) (lf 7600959373956556062766))) (node (node (node (lf 26939175854089) (lf 17248092168) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639157) (lf 8707538824106122330132) (lf 12416639157) (lf 12416639157)) (lf 6241755165) (lf 3178821)) (node (node (lf 14698373279) (lf 765700457405693974) (lf 14698373279) (lf 14698373279)) (node (lf 1564849) (lf 1062931982679834646) (lf 1564849) (lf 1564849)) (lf 16040960235) (lf 900827138461597726)) (node (node (lf 12416524425) (lf 115459526115396) (lf 12416524425) (lf 12416524425)) (node (lf 1062970472298815690) (lf 129753781469226) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16309182643) (lf 9371765728147973521432)) (node (node (lf 7583703085) (lf 8707809033486695284744) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319253) (lf 9003074072938827055186) (lf 134704470319253) (lf 134704470319253)) (lf 115457138711704186634616894) (lf 9372062977818008420398))))))
set_option maxRecDepth 524288 in
private def p21139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c30d861f1036188440c861d103a184426b8317062a11e43c8814109020aec2ac85eb05ee09ec13e86dd0dca1edc3bf86270c5a1aec3288563022a0eec1df803310161d8c009809688f319bc05286210c3a11f4296852f0a26186c30f881b1032184437085b90d9a1b3c36a86270c5218b436e86bd0c9211e43bf814301c2001431587630dc708141df856288f3187430d881d0c2202bc0568813100611e415ac2b50bd51b8613e82770efe02b4401466f87e6188430e847d0a5a14bc30d84cd062e0c2c33786e10f22012c09046e18a26186c30f881b0c42206430e881d0c22134c18b831109020aec2f585590dba0bdc13d827d0c4e1edc3bf86bb01e6158c00983bb101519be30d861f1036187440e84d3099a16042c284091025156615d84810b7217ac36685278dbe1b721f9c6210c3a11f4296852f0a26186c30f881b1032207430884cd062e0c2c29387b704f6080c1f980a50cde1b842dc86cd0d9e189c31486dd0d7a158c25c83bf0bd61d8c15d80490ab11b861f980a50c36187c40d84d709a60c5c188843b087e110440b880b0efe03bc21283468cdf187430d861f1036160c40e462b89ae0c5c18a866e87e7184430e861b103a187c40d83d70a4e1edc13d83f30c5519be024809687e7161421e84790b720fcc64586cc8c57187430d861f1036207440988f707fe157a293c6210c3a11f4297861f0c5615c4293462b8c36187c40d861d103a157e2c189d08ab304843c84527829e163a23ec61b0c3e206c30e881d0b0611f428185050a26186c31088190c3a2074308803303821f0c0ff82b9034e19b433786270c561aec37185eb0972157c614881088fb149c23e850309c6144c30d861f0c42206430e881d0c22135c2668317061604843c88481057617ac36e86270d76220c2c68c9b0a6a20340a783b70f6e080c2b1452789c6186c30f881b0c3a2074401858f0b0e1564441447d8a26186c30f881b0c3a207430880a51012200c0ab8587056a09dc293822b101a19cc23e86290dc217aa404c5010a0a186c185830304660ab4404899b92d6253c14989d692eb138c327c61f0c3a090c2c745598ab2029428085050066144c30d861f1036188440c861d103a0c2c18181c10f86055c0ff82b9034e08cc33782ad0c56202432789750b0a204c05880b30efe1e440a18481022925d64f18953052625d22acc0330a26186c30f881b0c42206430e881d0c22134c26681c10f8607fc15c81a70cde103c31588130dc6161423c85ea8aaf156426e85569023186c310881909ae131418a83030a6e07cc1d687d70a7a2042441c61b0e2a135c26288830006266c013802f11c20ea44da838f102124f601480029107186c38a8003115e24f401384fb110605ec0b64cbd805a000a49ec93d0c360c54181802d004e254c47081ed03921f5a441c8e10c36135c18b83151106025403c8762997715f41548226987315cc61c4cb9804e042a65bc6210c3a13fc2964cb589e21542659c2a9020532c6279833a9897135c26983508cbf197c625832a995f109419d4cad804e000a655c6210c3a14142964ca98c3612bc26d44978c2e10ec24b84bc86770c6c19d4c97898a186c64b40f781ee000a653c28d0dcf0a240aa46a78af2089a2ffc4bd0bfe1b9c3534ca581f2000a651c31f085d32860a482c105b60c623bbc05d00b61dda64fc56f09d1226e01080029133226444d8318993b131426383189937122c1c0456b8c4215aa3d5c35d07511de63bc80590ef51e863d5805d00b61e823d5c7ab00b21f7a07ac0f50005326618d8002992f0ea41d785090aa532562bc82249927139c0014c9180420132647c6290d9d323636f866c99171b7c34f4c8989820ea2373c6e90dcd321e2808532853f0a7c12d857d044d32160a58c7309a60c62641c57509d1320627d84e881db052c0764c7f8a0213a248fc91d123e0c6263ec23918f705e40aa4c77816a31dc05d4c79851a31de2278c7298eb08cc05a48eb91d223ac18c4c3586ae30d40c640f1829611440784c73829603c231bc6370db21a42638c4e1000531be31c868698db195c3484c6b80c6196431cc6c90c7131a618e851106c91a1627884e88c471a14311869106ad319e30084f10b65319628384e886670c6c199467b8c32158417c86bf0d8219ea631c57909d13186000833a98bf30d41ac4c5d8cca062a62dc18b187730ec3324c598486055a62bc6210c3a186c42d853b10ad31560e581cf11811f96310861d0c3620043fe851b0fc931062bb8c408d131a943444c5386b6314661a818e8cd707240c746258c4a19aa616cc2d0651313e312865e989b197c1968c4b8c4a1a2a624c6d90c6d311e21280d88d271b243494c458c421874622469d8d4a1a72622c1b10a5d310e0e781609883187c30d8311060616b42d7842704d91b5e12489188c631b5c3184c3f8c3e18741ff858c987b021c00f80709877195c0ae459f8b3e1ffa61cc61f0c3a08d42c74c378d2a0d6a61ac6690d2b1a9434a4c33871a30c61ad8c2f865a30b661286908cff1b5c33f4c2b8c3e186c21185ac98531394613c01f0005309636c86848ccf1b243334c2390a614ec4274c218b5a098c2174c1f89ca138c60ec42507cd306e0b08c198cca195e36c8656982f0e341964c15929e072c4e64c139382072c4994c118146027c499826b121d) (ReplayFast.packedGroup 6 0x2bc13a82d705f2186c310807b100a194c0a0879109ae0c5c18a80dd0ee2024c02b812681bb188430d820103fa1ee40a787ca80f719dc32986430c3a186c310886d057605043c8861f10d6184426b8317062a161c13b80dd0f02202c25a843b087e219441c82f3019603343d880af05ae0be4096805701261dc403d880c85e71e44310861b0e6a134c18b831101de2454292804080f7188430d84d306220bcc100807b0f7204b400987b1019631ca406c61b0c42187c435880b087e20e421d8865096a190c06e878104ee19dc329861d10da0aec0a087910c22223406580cd0f6202bc16b82f9025a080403f87b9002621ca405c61b0c42187c43582770c3a21b42c386cd101318442dc43b9877212dc19041298d52194c30e861b0c4221b424081410f22187c435861109ae0c5c18a859d015e03243d8849b097a04a402b807d01261dc206ec2770282110405480dc8da3187c30d84f904c215e42d7417382e61aae32386c10cc103d60a180f48cf3186c30f862110d6134c262891908621aaa322c2f901be19e436886449007186c310873500051ff6310861b062a0c0c02b81c903da1ff23e1c85d016620123dbc117016d1ece30e861b0c4221b430f886b0b0a161c42e80b110091e46310861b0e6a226a25bc4d7099a12da36fcc1512691a8e01580028c9f188430d84f503d2154a317c99113560e344e645958576045215ac5870569162604383a88a4b135c266866f0701146e31786a2896f00bc1c040f581c20ae408a40418082187430f82430b29010619086210c3a186c1ff804109ca1cd439b84b70a5a146c4de80a312dd0106327804101ea16241a0c17b02a9064630f861b0dbd03d625b852507fe010419086210c3a1d8c057864f09c615b42c4852d03220d0407180d101ea02d21a0c4d3098a10c41a0862a8eff187c30d84f70b5d1d8e30f861b06220c0c136826f0ada13dc36fc42b0b591af607180d48a4b0ffc02083210c3e187426984c506220c0c36f8243187205542c7817b0ada09bc2168191015e27541a0c6210c3e186c1a04041864201044c186bd0dbe134c26b83490c3e187412185950b1e0ffc2b685248d7b1af443f4525898a134c216861b0a4a20dc4ca89bd08262772292c6210c3a186c41d851b1071147e310861d0c36149428f886c896f187c30e8573046e163a0c8c96f13ba0c4418184b68083135c26983510dbe01040c88715848605520c8c31506060c2c1888c8506360604121815709f6000c19c80cd02de0644370c89b0389010618d83150616090c0ab8003016a010401681c48dbf090c17b46d78c3a186c26b84d306a220ec004887e86830d0428d886b0d57167443243418c3e187430d886f0b3a219a092c61d0c3613141818317027a1ecc30f886f0c22135c269834711aa260c4c88913107604941a084bd0b72323c355451f8a3e1f32292c6210c361492367c87f13061af61a189908017188430d87810f7220e4005887e8c7f0ab4081462b92ee1b5c49f45258a3614943e545638c3e187426984cd0b1e16542b884068abf110407045158556177a25bc93704de11e612580ae86430c8430d862110821874422851513950fce21d85b88643186c310861d06160c0c190852d1956140461c82ad1336207a190c61d0c36187c421855f10890bde310861f0c3a163c271852c8573192c36f864283ff070429740af8c42187c30e861b0c22134c266881d1032206c23c880b077610fc19084b70d9e1dfc0a1827d015e1f0c0ff851d0ac61af431486450572156407042b9857200cc30d86cf0efe11e440584d7062e0c540028009012e1d8a15cc61b0c42206423c880b0776187440e80af0f86147430881ff0ac61aec313866d0572069a057c61b0c422064057861d103a0bdc1f94559814a103a17bc61b0d9e1dfc0a18621103218ac3708033009601243c88763040a0bdc31f86270c961562370c0af09ae13341c4462b8c361b3c3bf847910160014004862b0ec51b3e30d86211032187440e84b7015e1b844ed851b101a1b3c38a80030086220a370c4b70642186c30f881b0c3a207426984cd0b0e200c058840e8d9f186c3108819015e1874367881c896f160430d86211032187c40d8479101610fc057861d103a135c26689cb0a3a146c3e1880d071200cc024804b0ec61e4437084b68d9f1f0c28e89ca8643186c40984cd09ae02bc30d861d103a188440c847910160c8440683890066187c40d89cb0a3a1f0c024804b0ec61e4436786e184f609dc3db814f10050c8628d8321130911e623c8005189512de30e861b103a0aec24081450c3e206c30884b68d9f187430d881d057612040a2861f103618442c2843d096f16e425b86cc8cdf00bc00145598c3a186c40e84810576044a23cc0af0c36188440c861d103a135c26684790a3a146c3e1880d071200cc024804b0ec61e440a2820509020aec17b863f096f189c325811288fb010c00142f7806601243b1814505ed11e605789ca87e7203428d89ca85ef0efc04240af88fa144c30d861f1036188440c861d103a184426984cd098a14bc29683f305ee12dc25d843b087a110440b88130efe10142038581015e02c43c8858f057615b42f584310dba038c313862b0d761d8c102856285ef0fcc30e861b0c3e206c40e84d3099a0bdc2c08585080a204a17bc66f014a)) (q (ReplayFast.packedGroup 6 0x53c01a87cc8087187430d84d3099a101c021885e822701041148562808723dc4c183ed1375010662c80430082187430d87370a49044630e861b0221010e30d861d0082010c088c737000503de240859501ee17aa07dc42501a503de37286ad0ca103762b684e880f701ec64c40db84e604bc0fa40cb8a060e22058c31b0ae23072054c6210c3a0c8429a851f015101ee00586210c3e187430d84d7099a131418b831506160c0c065802f004e00b4049807b024212dc19083b701520bdc29a814f0a5a32dc61c84dd09c614041d681f3055a05ac3b180af0b5e02c40a2820501b600dc4488897049622c206dc00b0c3e187430d879b0f3a1e4c3cb878f04ea0acc168853d0cf502c630d874f0ec2056c49a40a98c360c5418588a7038a02a43a2803b0ea902a601b80390f1501f649a89d5049625aa03dc4d7099a0e04020400b86161e4426683170c3618840058799024201ec03e804080f71e4430d862100161e6403d861d10da1cd400180f7019603e441789db10d217344f185010bc501f639a852480f70c2c3c884cd062e186c310800b0f32048430e886d0c3e21ac2c285870f85002e3c8861d0c361884436861f10d6135c18b831506220c2c181800b017a01f404b8c850ee21e0403d8321006e21cc06d800711161ee402088af0b0e20140a785350a3e229a03dc4d70f2201ec040c4cd070101f603d879109ae133403e8381064101f60a0861d0c36188443684810576037408987910e6a135c18b8315061600dc01d87710f96024c08a861b0c42050430e886d09020aec00280fb10ba0374089803b0f960d9c04087810c3e21ac220827d016202a4402807d0b02002c05e861106220c0c289852d0bd630e40a784dd0dba189c36685b50b2e09c4057816d049a093c491407d8c3a186c310886d09020aec00280fb10ba02043c0861f10d6110413e807d0161037630d8621000a03ec42e80810f02187443684810576187c435844104fa02c405284d3099a03742c0840e81bb192c31386cd0c36188400280fb10ba02043c0861f10d6110413e88088163050406e4081801602f430e861b0c4221b415d84810282187c43584d3062e0c4407780b1014a2014088864d0c5219cc04040fb8c36187c310886b087a1874436858500f6002c05e82bb090205043c8861109ae134c2668317062203ec3c080ef014a044432686510c5218b435086e507ea17ac1c0832100820dbc45740fb887a050413e80ab01bb038415c811080f700bc401400b8c42186c30e886d0c3e21ac15d807b0c4e1b7424086110016144c2f5858510ba1604325814109a6133420780a50221002e3c884d7099a0e2400540c98062000a005c07b0c4e002c06480dd06421e44310861b0c3a21b439a861f10d6134c266831506220c2c07d85810b0e201409680a5081209142bf8129114e17a428f8003116607140cb81930bbd04a63c886210c361cd426b8317062a0c2c094412d8c36188430e886d00f6189c190864b090205043c8873509ae0c5c18a830b0b2a04a601b803b0ee21f2c0498115927a071207dc61d0c3618844368321057601ec31386dd0902184429085ea81bb0c8436e861d0c36188443682bb09021e4430f886b0c220c54185885d0b0a10f42f5851f038a037434f864b090205042ca836f07e903763c886210c361cd418a831106160c0c0558781001e000c3b88031006e227c1b488988197144c26b84cd062a0c2c016802f038a0e1428f83208193002c03d86270dba19b430e861b0c4221b424087910e6a187c4358611062a0c2c06e817b0196201415a85130006009c01680c9038a1f2a06ec00b0f22188430d873509ae0c5c18a8019195a024a065c00b00f6189c336861b0c42053c0bd87cb0192188430d87351959032630e861b0c4221b415d879109ae0c5c18a80930ee200d40fe8891034a221c0c187fc8103161c13b822a80fb134c2668558801701ec31384d70c96134c04083510c36188418b831109a6029407987810152201426b83150f22025c3b88839001601f40a780350f95020630d86210c3a21b415d84810282044203ec61b0c42135c18a83170f22025c3b8861d10da0aec240814109a60c4408a8873014a0024079878080f7186c31081410f22187c43584d709a60c5c18a864300f61e04220827d01be001404b877100120d4441c407b8c36188403d88050d9a187c435861d09a60c5c188830300fa03bc3d980b1122a217411b843d010209d405782710ada1632040c3170622134c07787b3122a0c0c30d861f0c4221ac30885b50b2e09c405786790ae230fa03ec6cd0f22186c30f862110d6184426b8317062a032c432843b00fa1dc404b800d0f7209ec45181290b6d01f630d861f0c4221ac065886508761aa4329861d10da12040a087910c220374178827b04ea1ee405782010192038c3d8849b097a04b4040807d10e5037630d862100f6201406588650cee050430e861b0c4221b415d861101ba0be4354861b0c421cd4001861b0c3e1884435843b0c3a21b424081410f22184407d87b109360ee425e40fb8c42186c06480af05a203ec4174201862e0c4426980f30c36187c310886b08761aa430e886d0902050439a8611002620e41de84bd092e126c43487b1024f03f400140cb8c36188433b861d10da0aec0a0861f10d6184406580cd0f62) (ReplayFast.packedGroup 6 0x12ee4c889d5082626ea24dc5391399116624d8459133112e64958413126512de19684b5984a199224dc3910726262224bc2a70bbd12061c782b888b30e3c4d8443f8bfa0eea21ec32d0a820fd4343443b8c42186c10144098c3a186c425884d0b92211a159c61d0c360acc102882d0b9220aa1fac6c90d610fce310861b13c226e44e2838d08ae308c3f442b38c3a186c1598828877f0a940cf43bb92e2028c4e043b786060c4413789991346267c49583b712c10ee62fe86c90d62150a1b7c36f0776267a1b7c36f07710ef642c87eb0a76215217cc6210c360be43f343bb931a105c483436f88261064487424d86de23f4315824d12450ee64e2841512310ede2fe8478870b04bc06c436f8c56092c127890286d326e44c4861b09a6131417b890b086a10643f9434d8fb6172c3fd434b8c3a186c3f787ed068b172c2e48c52867f17f42a143178832093440741758c3e186c0ba42f9909a14ec424417582ea0be42cd85990fa50be630d861f02ea02bc2ce87f285ef04bc03a42f18d22150c168c6d90d5d0ae66268160856f092c4b342b390c2172c43142058b9e173400740a9815231c20fec0f910a6172c42840f98c3a186c41088270b922092054c315040a015c181802d01f207cc054894f09ba188430e84d7099a0084017889f05e226c40e682b30a5e0e144d687e5034607f2159c02d005e0c5426b802109ba188430e84cd056508ae30d800f0fee17343ee42298a721d7c02d87a683fb1f0429c87be81f3081402b802d005e07f2054c20500ae00b44a784dd0c42187430d831506060d4c17b81fd03e6008411480a9056e14bc17c80f905a2073411587ef0fda17243f440f98c360ae43e440a9840a015c18a831709ae00840498229060600b41a981fd03e60bdc4a784dd0c42187407c8101056e14bc05482f905720b44115833f039a1f6219fc1850b961fb215cc4d706a613341c286210f8a1f1c3df853b05710be601084d706a6133426e86210c3a14bc1c28315040a015c181802d03fa07cc4a7839105f20ae416881c90f790be61c8838f127613ec4cc42f7805a0d4c01382f085e70db40d1827a85e3135c26281fd07590816013820485af091c0b04205840a00bc4674205804e0812168c8ab0346276215cc8ab06da2762102c2b706a600b44a78315060607f40f988dd00421374310861d0a5e23641a984d7099a08141c288870396068c1b687bc856f0084016835309ba188430e84d7099a0c54159c30b038a0e04296427b98be063213bc53f0a7a002a13ac7590ed6017c3a5420589ae133426e86210c3a14bc1c284c5110e233c45e88d909ea13ec1b683ad11ba232c1c6820480bb01743a6805f0eb9017602d805d0f4908ae45984dd0c42187426b84cd0a5e0e144ef836d040908a626f84dd0c3a186c2ef81010bb9081619086210c3a20f429c87c50a3a20fa0fec4dd09ae13140fe84f30751080e3ef88350a7620c2100c7a10ed107f6310861b062a0c0c2ab855109ea07b20d2c2110125065e2a083570d2a1ada0c9c4a50c1d0626255842c82eb1f542cf87f082b730640c440eb81d602e2096c34b09a20d32095c3c10f5504961e4848509b504861e88092822b0524090410f819a0a0c08741138256116428d8654822315c418f83ff07c9043e22480ee801f003c30e861b0e6e32b206fc9cd039624d2054c4d7099a0c5418581c5070a02a2042c65f02bd011e27b81108087008c001400f8c3a186c39b831709ae0c5400780950ee6010c46a80791136228a021c00f10fd01062828c44801f0104052861d0c36187c4378005010a044c0218011001e1eec3c1827b01be050c22086ab01c1010e30d861d0ee6051404280470226001402080a50c3e21bc0058611008614dc2b086bf0d8a1b0433e86470cc6037c3dd80130f0609f42af40df84f605d2021c0430c3a186c39b83150606037c0bd84fb02d632f40f940df939a235430e861b062a0c0c06f8934810b001402183270c3a186c30f886f0016184418a830310760eec21f83450d1a1ab436188d5010a1dcc00c820502f6158449a853701bf073c06f4085862e135c18a80850125010602089d111ee043c4c141118aee30aa023c0050082187430d861f10de002c18b84d709a6133418a84bb09720efc1db8773108a024c008800f0092011c01987bb0f061f343ce827b056e03d405581108227002c30e861b040608143dd80110ee5043e020861d0c36134c26683f1021d010e30e861b098a1cdc26b88d51322000c017804282230294087c40f10bd037e0fa8800808726ac1d4838f10b501061858041099a0c5c0218121010b008408840438c3618740208737062e135c26983150622010c07983510f0620ec36b86cf0ee601ec61380948087187430d87371136187430d861f10de010c220827d000a1e740a085810c2216e436a86ad0c92037c05e8041130623dc39b84d709a601ec45183471322043c41d833f195a0492021c0050c3a186c3ce81410082160430f886f0016184418b84d709a60c443c180ef02260d1c007801300f61dcc3dd8033040a0efc13d80850086190421286ad10ce1b541f941138c36187400281130f3a160430f886f0016184441d843f022a1eec101827b0b721b4c360866102e904a60128002822b186c30e8783100e1cdc00680030ee6187430d80211146))) (q (q (ReplayFast.packedGroup 6 0x1484367838d0696037c0bd85e88dd31b8c4e645e9815205ac2f4407d8dd2140c18e86e30152188430e852f034213a4393852102d617a449a8983031613bc33289d10cae30e42b6807d02c11c9e0d084d309ae0d1c39386cf139a10ee310861b087609dc3f085390fc51c9e0bd817101b6253c49a80df18b51ba626284d70dc60ebc372c02b0b311b8e05486210c3613fc2a946df89fe154236ec2850b491b6e2be823304491b6616581c48667112c22183328daf231446384da8dab15ec23783e48da701d403786d18416025a366c07700791b261c683568d87244c48883188d4304d40f28074807f00fc2e686968c8315bc33b45178722073428b4619889203ca2fac6410d861a842fa86c909e613b42bd8bad0c561ad4529838f0c322e2412582b908221b2e237866c8c33186411a86650446195c16b46c98d421b1628383f28c8f068432346c38d4217d40e484ed0d831ad452945f58d4217d431546bf863e226a2fac507063e327c27a85f48d6b0c7c6564071804e01c2358c2c5040e0c62357c4f3066d1ab60518b9a8d5710b406943eb87d62a42319c57d046218ca354c09b15551a9628f865a8c3308d430c46a18d1a1a7e2768bba8d1b13b42758bc70bf219f60518b888cf70f1419b467989d62fda30cc157044a068430c4677846a088a2f1c0a3013a2a1a291c1a3007914662f186968a2f146428b85230a82062c31286b88933071c0c741138932044a33ac3fd07c919ce22a84110cd919c659c81c914a119b62bd83e68cc702240264623871a188c60b4661820a052408f84da8cbf199c30c46558ac219a2329c24f02c114661ab81970d2e14642f1c625031517862f184e30bc119460e6818a8c9b07240b0464b8522091c11346498392062a323c17102a5190e1c78c2f06ad0d061a0817b048205ac0b682e3063119062768bc48c771a5c1ab4635825e01b2319c2970449189e14d86268c5b08ec63d462b89da13ac5e34629879a0252313c2a30631125611f8156859f125416781148c330a440c641d989ea0764307c17702d51836283831b09e6327a305c2bf038917e611a85f78afa0aa411245f589da2cea2f9c021022e04222f5c31b113514fe1b6835684530e3c1964113827e044a0a0c53f045103de0a080f68bd3036c36f45cf8eee1de2290c0db129d0ad60178520828b185c15a4083828a020a070c14301c1173633a86348b8b1a9431944bd8d5212f22e1c6210152186c2a8412b894604aa0c9c61b032506960a681a48243053409045c18c321b8a0c8c0a903210f261e48c9a8b7f09dc62b4097829a025a048c14d012102560a68094812705340494361863a0d8209ec147027915a6310856887c70c7c1f143e1863e0f8219cc31b06710cd618d8334866f0c6c19b43e5863e0f921f3c31f07cd0d9618e836481e7052c07940ef829603ba1afc31d06bd0d8e18e83628b7318742fc45b78c3e17122dac61b0c1d169630f85c28b3f187c2e0455f8c3e16fa28ac61b0c1912e630d860a893718742fb44978c3a17d222cc61d0be50dbe011836e821f052c087443f825e01ba1d8c01f010e01421d5c12f19710bde01382f683ef0ec426183aa83e307c417f81f688131c34396853b0e510da62b884e883fb1ba433840db9322036c054861f0c360da40fe85770b5a109c204896b013e244a204c6d1126907f61b481fd0152187c30d84d3098a157a1ddc50f07750da61b4861d0c36275c287802d0556324c2ef43f3863e0eee2bd84e886d309341b4436f8a0a06d40ce43698b3a0dbc26984c5085a171c06d859f09ae13341d3847307e60da4016840908260eec4d34409899a13142e3847313720eee1c683bb00050da626b859f098a0e9c204845904ee0e3446789b9005a07742fe836887e7133426285c708e6134c21684b9125e0e3420442f99926089a102c0d10b4a034a06dc2f901b602a40ac8c4103fb25ac05189ba81f303e410281fc8777187430d87270e56172439643b7836a0e021b7c59f13990ade00586210c3a0ada17cc61f01b602a430d85790b5e098c2d684d3098a093421741fd8c3a186c0fe42b79046172c42b40db81b609360168175863e000a06dc0db09ca32f206dc59f02b2187430d8cbd09ce036c0ba824d0a2a0eda0bac15901b600040ba819e849b0564181831104de134c262842d062a071c0fa83850499036e2738001063a167c26684c5062a0c44181849708e60a94085819f01b6089a126c159049a0c0c188826f09a61314216836f0c422054057849b0b6905d60ac859f0556134c262842d076e0eec0168303062209bc15b83f318d203fc17c827702ea2714051897685f305641db84d3098a10b41dd83f306060c4413782f901b20dba1f9c15906060c4413784d3098a10b4054862109ae0e2c64b8385049a0dbc2da80af0a76205215bc15909a6131421683b709ae0e9c15b89c7014625e215bc4cd098a11cc0ac83bb06060c4413783f3087e05d4057827705f2104c15b45b5849a0dbc15c459f89ae186c05486210a161544262855303c60ea42cec0310b330c740014595863a02a427445858afe13a22b1cc6b02c11586352863a8abf15e461085ae892f187430d857d092d15663d780590edd14964dc89e50696255a290c46d06c9147e35a86ca8a3b1ad436d451b8ec2016c3d442f985f20eea25cc4b9127d) (ReplayFast.packedGroup 6 0x14d625884b30ab5149e10782bf0621149614083108a3705340a5851a821f051c0a5810e8a43051c0a482a50205146e0bd80148a3305240a58c7483bb0774036443f89ee10fa287c149029602da26dc57f07c5135e1e28547041a15a2269c4fb066d13361e58568898b110c25ec4a9062912ee2358362893f15f4112449d888e169223cc4ab05ce16a425c4477888a114406a443f88560cea21dc5750d090ef6011819b05ba06721d9c48509160f921d2c053009e084404a435587fa0d3605d80b7051231ca005c00b0d610d060058340868b002c33043218016189a092c00b02490c660058ca0862b002c26d431180160c62185c49f05b217fa181c46f02090ade02d805901f10ace28782ab0339002e00589cb09da260a13bc027087d08ae215826e83ff00b40854191884a0f9a087c25f01a1037e010811700a5036e08b80ba819b00bc236836281530e3c049cc2d06ad01960d78152808305ec00d400b8126002c4d5400f84960ae2005c72b00ca13fc020800f0716002c0e386210c3a32dc115852e810331441ab40658016010400784d7012613141d680691931003e007833d01520cda020c04100ca0644049862f010102be0bd81528103002c0e386210c3a148413b804100160c5418180db00ca06440f984e51959019604984d7098a0e9c1d484ff0c9d010606d800b038e188430e8315060607bc27f8191196e14bc1c58367034203e4290400f8152135c2698041130607fc18d80df001e0e2c0c8833b066e0d44057800300160c5418181f3003e0194040817b12ea03340878014801f003c4c180af89de2742007c093135601044a7800f0d02260c310861f0c3a02bc271858d07d20c941b3836b0a6a0704451400f8016071c310861d0cce1a4c0c5800f06ad07fe0ff80930716064431741ff8082253c04989ab0016071c310861d03fe09de297852d045706841b380f883ff134c26b83470082253c04989ab0016071c30e861b098a13fc28083a713ae20d41a28832815f02bc04041918152188430d86de828b13fc27440f98a320d5a06fc00b0152188430d8315060607bc0f684ff074a1542066c0a9062a0c0c0b681ee815f188430e81fe8103024c310861d0101024e4c184ef0126274405786e50a06170c0058315060601040f940af8082002c18a8303015e0e741cf81f2815f140c30e86210a5a0d742e3830b060602bc2b982ad0ada15c426984c5085a12ec15940938a060c744e8809313ad02be2818594812702a464f400b8e6a002a03ec1cf02b9002e396807d063602a400580478a0a13a2008c505036a008c0cd400b801601f418d872d015213a428089d680171ba4005807d06361b8c26b84c501260eb400882770b7d004603e800b09ae1b8c2628093075a02bc00885fd0b8e188430e84cd019a14e43fd85c90fea11cc07f80470282238a066c07d09ae1b8c2628093075a0c6c21d40af8bfa171c26684c5015e033429c80f90a4a011c23940cd8c4218741a640af84ee14ec15b409380fa01ee18d8cac801f06842f4400b877a1cb403e86e30322002c35a804706060a4405484d7098a0eb4657813d001e086c0b780af002201ec45e88e3049e22e2008c31b09ae0c5444d8092801f1314181813d0152135c18a83110446091c139816b066e0cec208800f00f6004404a407b8c3601ec28d87ee80f7186c13b8558801f187c30e84d709a6133426288c111c61b5c2d086c70cce063c277858f0e6d002e2e38191077a08ac10d84cd098a11cc03e831b195a003c03e86e30a2602a430d84d709a6133426283ad01be0cec005843104c21ca42f587f70f9e1fbc1c0807b0b0e0c841aa89b48017037c007800b0c36184412f80cd019e1ca43be87a90fee1f3c3f781430882127423b81450766149c25e422b899a171c262847300fa0c6c37180a90c36135c0b78cad075a1ca43fb87ef0bd60e041908355135506461de872d044e0ef403e831b0dc602a426b84d3098a0644115825f08f210c419d8cad075911e61de822b0e5a0894054816b0d7e188430e84d7099a0e040a7853484570644188830304e601f437180a909ae13141158caf0d6a0eb2115c5c7099a1314239822b07561ca20c8c479077a1b8c2e3872d00fa1334262804703220984239822b0396304c05088fc88f30ef423c8c3912a511e62778944877b11e41de89d48e8b30dc33444798b2e01f43718311060611e413782710b8e0c2c18182ad0152135c26984cd098a05ac0bd8351066e0ce41d680cf084a11cc65c44798152165c2fe874513a205bc27784788e8b1d1403e43bd86221cb403e877f060606441368159008e0ef46088966877b028c050890281bf037c310861f0c360ef23a2c5eb00f511e64938311060609bc23c895c8cdf0c6c3374729862a0c44185830318aa1ca448f473792a60734470472d8e5a1cd60178c9900f91cb630e862109c614b426b84cd03fe0e02395c041129d020629684d701011ca60e681cb11791c9e25a818a8d9f086c0ab45e986ce14d22e5c17b02d516fe2df86210a76172415b8409109d10ee30e87ed0c361fbc2e585c90fb21fa4204c1010005037e13b86210c3e186c3fc85390ffd01f64c8807d09ae1b8c26283a70dd226ac05486210c360e34204898301be13bc4eb89d10697140464f40df89a6135c1a386e3098a01f41d386e90876)) (q (ReplayFast.packedGroup 6 0x155a42ac4ed1705214e2778bde8fcb1f8c3f248518bda14b2427c4ed09de2e8a426c1c118b1212e2768b7e909308d40ab48478d4a1e4a422c2150129117e281845e83270bfc0c948338b1e187c419484389de2fda420c1c914c520fe17685b4901717b44058772907b195c621483b8bda164a41cc81718fa0c4241bc4c709aa10c434048358496310a419c44d0b4920c62768be6905f13bc5c0482d8362054a415c4ef17d520a62768b58904f13b45f9482589de13b4601418f839a063a22fc39507360c541ba845f06c5208e2778ac4904313b4587481f89de2ffa40ec4ed09de2c6a40dc48f080d20662778b1281af091c06b43658a1a0d9240bc1ad0929081e28d8206902b143464148118486204462c4813871610fa408c155034205c462d480f8396062c323815c8c3706bc0ab45cb8afa3192166c591059a163a103c61b0b9605ec057816d02aa081c171828706212036143800a90171774404c2e10b69185e1208156824b14240924341815e172c10383408287185c0a14807839e018a402c24f15450df61bd837c9007108c19d437988e20de2400c47106c51ffe043804e850b0a142db41fd871e30c20e8c1fd03a11ff6149818e8ff718042f347f7867a1fda3fcc47106c91fde03b80188feb07341c9843c8fe7021c02647f186860ca23d9c7b300311fa625f84cb074d03b607680148fcf082c18840ed81da03bc22880188fcb110c20347e3897e132421747e1835606723efc311193a1354217437d86fa0c523eec42506711f6e265848b074918a6026862900a51f2e16382c50f960c1c16382c5012a01323ecc443081d1f560f3816e8fa713443e7c37f07491f3617585ae8f97014c1e6804c84fb0dcc13e432b86860caa269c3ad09a512f61b287770979170e12b85c302d91f2616e816e8f8f12fc260840e8f87132c268840e8acb18042ee44bb87c612ec1f342bb8732159415d46618296052405a44c58416025225dc483081d0e761d484a309521d8a0e1c1c303760c42092c39d06ca04941b0447984c2088a235c6610b611036202844f0169102e241848b06c50f4623584bb098a0d921bbc4550ec50d16215833886171034264840a84fb0ddc18a41d5835607540cd4143828609f215fc2db07a104fe09f830a812300841a240418082024215dc4f308f1010628d804080cb0b7403240f7857603da0cac2bf032910de14084368877141c21d47638afe0f9a2cac5070ec512ee28684ba83bb00a40ee43bf8aea319a0efc1df0b2907fe15281fe859700b41df42b5863e0ad2025c2cb0095162e226858a8f8313ec19d46d785da1b5a3dfc4fb067114860168520856700b415947bd8afe089a3ddc57f04491ee622a841107cd1ece14680ee859b0b343d8c48d09351ebe18d8c8085730e4c0e782b88f5b15e413182228f5715cc2c847a9840e07b23d3c1c102a5191652c8a67071a296a0b1c20905c6058c0f641958bb60654156427d888209f432247a58aea31fa3cec1470292041a3b6c14d028e1eb43b680590fd11e6e27881448f3315dc21183e68f2f0c4c18081ed09ea07ca3c9c5fd0b410de6281802506f20d8a3c8c391039a03e23c7c27f04e51e2e36383148f070a5411246818ef21a023c0c4e119591dfe250842e8097012c31b458b8516162c2db477d8422025a357c44f0809049665881250d5d14e61c881cf0a711de619c83c306751dde1b183c106c91dce280856f0bda17921b4c31f06d11496152802d0466088411284e3077e06740aa820705c606b42924771863a0ad423684e307cd1dbe112827f044d151e16d81570a8e0552262c3c10af60ecc2bd866d098a0f9220ec3f9083a0f823b4c4d9099e0dfc395422b861e051c180814b01a208ac06947638c0232d23b0c4ed13911d7e27788de8ebb104c20a89168eb325cc277895a8eab051c0a5826b01a11d3e0a6814700dd1d364e184ef12fd1cde236898a8e6b0cf400b472d829a0524026472b829a052402740fb828e052c07d401d829a052c0b88007003a21c2394c28302d90a1e143827f02d91ba60e0815687a30c4414a8270834b009c09783ab022b040c24481148037005400d83d103491b9e496824f121110de13f8154886710dc26084328dc70c7c18d831d09520ea4268842c868f136426a83468dbf0c6c18e83c307511b5e259813c8d8f112c22183388cf712fc26583ac8b5306fc0dc83108aaf06dc0de83108aab0b9c25585a90b6911e619d85550aae141c23c43cf879e19ec2b444d389f6134c19d844506a11ac627c8c82824309940b74091812205dc1088152808313d40bd80af0b9607640aa81e700161b9c00a812100811a061a88338890f121c24d466185ce14520edc19d033e06b40d481db062118760d7861c89af0f1426b819b035206c42b5464f836214c230ec19b033a0ef4032420d841a15aa092c4a1024901960d780650c3a055c15e8209062118de24981148c5f123c08a462782ae0a1c0a9462182fe054a30fc17f02a918760d78065050e055a1e7c3cf0ad1186e0bd85fe8c2313d40f4816e8bff054c16281548bd310ac06a4387857a055a1c1c38709960e0a2e4c5af0b66111c2db45c3851a03422dfc4fb02dd165628584f50ab5049622281248b0f0e441ad456d8a3e1aca2a8c4850701151e14085268a770b9406784ad027914e61ad863700c5) (q (ReplayFast.packedGroup 6 0xe9c0f7874f02820704320894912a2247c4a388bf112624640e7878d0eb601e401b88770e6a02a2320c1410382131c26c8007074e1d3c189830103de06840a681490cb6190435589971272236c454838f03921ed2355c64106260c040f7814d0292246435588bb110a072c3dac78d006e1d6a355c313060207bc0a6814902961b9c0c5878d0ef61d6c3328037184a195c447889d003b057400e833d0651196e26384d9074e261c49689af119a0e4c0e7870d0005050618983090281190635588c90f22265a10fc31b09e6172a003c6410a32001c0a383090626052c32d80fb01a217ac0e2821f11f202744df421f8636131c26784f30b960514239821f0f39196e32d876d861e0c2418983010d85196e3208519000e0c6c3b684f30ed205142b9865a8ed30c2418981c500421da23b6c09911f1196e4e784ef130119061158969013e244231fc4c70612133c18082ad08e61e720c3c02700d9001e00381870c82009c115863e8c830c4c180853703de05340a3822b00da18fe461809f116d167e04c88b68a3f051c0a4830906020c0c31f41879932009c0038519116a026445b80fb00bb02744684007800e13dc26384d90a6e015c1d68803098e14dc02e851909b2015c1d68007087e1d2202ec4c709b214dc02b83ad000e10fc27b830f0612133c180826d030e1454156805d0b661e742118472830f001c27b831b06120c4c2ba81870042127e63f81c4830f001c27b831b0aea0c2418984e90a0205063b481c4800f136429b8313000e15a40a0405d898e051c0a48309099e0c04156879d08e60f7c6308102800f1b9c26384d90a6e015c1d68313060207bc0d08147029603ec068822b048e001c0698411093e0a442cd805d0552061c621892d1262115c4a041878cb2196c333851f030e25543c989588b37131c26782a908e5127e26384cf0f3a127c2394007848e1b9c0d0814d0296053c00a80070316199433486570d2a086c621879d125a11542c341418602131c29b85b50dce136402b83ad062607bc26a830f028e052c13981410ef61e8c3f787d10182245c47d859b0bfa092c3f5891b120219042cf46e7861e0c2418983010ed9001e26384d90a6e015c1d68313060207bc1878309129221dc48f8391039e001a0a0c30f060209cc0a68147072205044db86e70fad1db60e681cf123d001e0a6814b0ef61d6c00387b480bb05340a3805d0ed924661c6839111911d163a2818a922b131c0a38149099e041408182ab08e5244e26a84c7028e052c18d831f01a2034c135842c921f07f44af490b87260cb21dbc4d9099e0edc1bf45658aea1592483c3010f52240e4698201829a051c10048fd83920572440c4ef139d21f612186608ec313540a484cf0296198405b824308091d263b0875711c90d263a487a1062613642b584d50692080c4698393131d1e8643e8343131d1d863ab809d12191d5e050809911e91d560e087608e93136426383af09aa0d240a68147132e220446d834304031e84100875700be1d22100c14d028e08020f4c4c7029a051c26c806d00de07a41d3409189aa131c0a384d901211aae35588db1176072c1c680f88d570e3c3c880f9039224e22ecc5d909aa131c0a3814902961ebc18187550d5523de2bc822291cf0a3c45cc20f030119de2b986768c331864068422d82f208b40aa416589be059411147ab91c205bc17483108b7308d43d5448d8afe0b7c45c445b88b216e422d848d0ba1238e2d2849d089a0f8a470c16d041205ba46fc2c307f7116424383fb0935025e10a809691bb110c246831489230b2424b438387820e041c184910a5d11ee23f847b0e450a5e14b849e91b308540a947e785c61f9a46ac5710b251f8627287e0919f008c0d78198919706a4463c17d02a5229e2b98235114d1b6610786d8918313ec10348bd84361d8c2e880b3020e0424013853a8c1f0b1c31743fb87f6228a218c1d70c1d095619f85fd086108be12a822f0445079e0f38120915f139c111822505020c6200dc0e30035225e135816c8f1f15cc112478b8f160eba359c7d90ba315fc1f245c38816225a0a8c23502a11476213826301b110c62e8851d0d65094e12885c304a622ba1f8c7bd0f1e1eea1f7c69107db0b4419f43eb87d62ce459f83ef15110fae1f683eb15150fb61f883ed16a9094e129828901a10cde2198431088a0cda45cc2e5044d22ce0d6823102ad22ae0bb88aa916315fc11148af89be088a455c1a902a5229e2a38224914715c41f2489f89be13741b183e507ce122c44bc44309791596283856491230dac1ac488d822e013a445c2e504dd221e15682df0209220e08b810490ff2dd40e78b288c2b07240e68b528c2707240e78b688b3300bc2cc450d822e18a222fc02f08bd04fe309813e87a314341e840f78c2a03da1ddc31f07751f8601187e083ab008c0ea4801805e20023fcc02f0ff10d1627b834490e7052c0a480b711cd21be08b810280c7018c22a82910246042a436c31b184d205618e881490d713bc53448698ade14043d748678bda17721c4c38906bd21960d88c588c3b008c30e486380520672430c5ed190d151629685450bb9217e2f6852e90bb08ec30f483b8ade20ea400c50d10011fe628687f8856706c4159485b89da2f6a0adc15502ae05c40d0815b02b92166288850316cd215e0aa815702f2) (ReplayFast.packedGroup 6 0xc24189830110e222741a18898800f001c00484f9032a080c09f861103d20984207821a827f065426384d90752080c0048007027e08341018007001213e41a48577062d0d261018007001213e426381470292133c31f84730af2086c082420d898e051c0a484cf00020c7c2398104827f135428d84d9069e13e42cb830f029a051c0a48309099e0c4c18085c70876141c3008595063e244c2ad820d0ec2101c1f887df0a521c6437586f70dfe1c6c390871d08f60ed421c813e84070c4c18084c709b206541d3840903e6001c28d84d5069e15a423c83490a2a0fc410088cd11b62464101447989b20c4c2b484d5069e0fc438c870b0e3e080429e88da8693001c28d800909f2065426384d9074e1024189830103e605bc130840f0006135426c834f06260c040f98309000213a463f81c501220fc42eb820106922312204c14d028e009c0374195800e002423c84230f820654207840888f30c6c0048195081e001c27c8309062618fc63f86e0881f15dc2ba863e88130654003800909f2131c26c86b50a3e086c1d64195800e002427c857904c205b40a784788013002435a80070012146c204802703d2065427d88368813002420481470292009c6594409898e051c0a484cf08e6081601381048013001c0048519021e08143a443178436000a102c0090afe001c10284fb0636146c26384d90006086c269421d8722073419f4205800e002408785190e92002428c84d5099e001c08784c7086a136c3b1840f063e08d4204878e803b026445a4009801200740cac0070282051c0a48301020604140ca85d8803b00240a080070a360c3c189830104e2007427d85bf03e6141c1f98836803b0c04004814103420c4c00e81c703e61e5c28383f3040a087445b890911fe24341c7818b0eba12da10ec09f01422592102c95f013e241200ec4c709b20ea4003851b00e2234c00e838f1351007626384d90752135421a8301061e09c44b48911062e274a004c30f06120c4c180821d0d86052c0a380d3000e25a426a84c706120c4c00480210c7e10b40e28869003900260038009098e136407d83a90a3603ec06bc4d509b20d3c1f8890280e3135426c834f119208043d0897a803b028c3a640098f2e0c4c18081f312d20874003830f028e052c004827102c6034c00e8155061e0c24122821b0ade15c431f401d8292052c43e80b701461d341ee821a8013051c0a580d102da053c330809b11c9001e0388009000e1612004c071003a0004187814706120c4c180814b01a2034c1378427040a16ac010849f0c7d001e00381a1098e1364180865f121223fc48280d70f520ea445b81c9071e002232fc071043b027c4b440d7804e0072038c0710a32001c0a5814d01ae00540a7874909aa131c0a3814b01a61eb421640d7800e01c428c84d5098e051c0a580d70cbe0874278842d01a61d2210ec01d00e200040aa84c7099e172c23987690f3a08740a2465f861e0c4c0c043f18f422602042c30f029a0c4c0a5817103021cd4042407180e21ad44694071800e06840a3814b00e203440698247082225341f8859f125207f411484550d0e197c3ce43f18b3e24b215cc2a908de1e72038c007098e0c04038851901ae13c42bf801d09aa10d41f8810107cd035e00381a101ae051c0a586ab01a60ae4208892d123a24e449482290dce1c9a355c14d028e131c26c83a706260c040f7807301ae196c2e786ab001207240e68938801305340a3814b03161dec3ad87a30cca3094194832d067a0024061801710e91aae47880991209196e32d89871232265a32dc38f072626ba2e7c8ff013223a215cc1470296034406982470822167c4a882b9128d167e324859b9832193206bc14d028e131c26c83a706260c040f780731192236c45f88cd117624640e580d70b3501c62bf8519003a135426780710446089c11a8101081e0f92038c01d0afe086c28c84d500e20f9c0808225046a12ea2cdc59f1169086e00083090626051401081c480e31044123800703421354263814d09b20c4c180814b074e07bc03886bf0b9e196c2cd817102aa005410d879d08aa0d3c48387a112fa07f4462459b800e06840a6814b010a0cf400b87a112fa166c462465b898e13641d3892d123a1aac49c45cf898e13641d38947130e1aac4cb459b82be197432c86890cce08a432489468b0b23ec04f89208283147c31f401d803a173c0a0814d028e0524036806f038e153c1c5854b020a11540a3814902060a44629859b063e161428f459b8b36252c05189428b9f00740a681470b9e071c03645cf803a001c4c3892d0b9e24244a4865b0cca195c0b0824912c6146404c88f28cb706840c545cf929206840a6814700da1d3c0e3838b01af31740a3814b184a195c19681610822035a00ec9a9129a001c26384d907520c043d4801d0b9e0d9c395888506d623122e7c94d0342173c22a827b0c830a440a38149020500760d0801d071e24a432486690d2a196c32083588cb70d9c395889d06d625ea320c4550b9f051c0a48104803b06840a381490cb619043c4814b028e173c0d083670e5600dc447889d0c9207243328c250cae00723c4c14702921e3402c87888cb706840a6875b0392196c1b3872b111e0dac492465b828e0524320cc350522040a0a0c007098e0c3c0a681490612136418983010296))))) (q (q (q (ReplayFast.packedGroup 6 0xa40424007801205340a484d9099e0e0464883b7000d00260048055006a01a415c801c80ab02dc01ac0091002002402e8035001205340a4800700aa13b4452886101ad01760a38149005a0c0c48a4035806a002402e86d507fe220202ec761006b002401a8069028e052401383030ead00d60048071006a01744798007012223a202ec14702920172038c0351169017601682ab020500d604c8068804b06c44244009801202ac290894c803b02844bf400980d202ac080800901560094038820d01f6007465688cc803b060c003836b003a0d5c01a8697017e189424c401d829a051c1c5801d00ba01cc22a81c718a2224200ec0690a32007201ac14d02921dac3e280350f2902fe0c1820d000e05340a3838b186a068c0c384c70612136426783a9075a235c27984ff017e051207dc071015600940348183000e0264048851911e502460a3814906d6024205fc5330ae6125a038c0ab006f01a40508099006e058a012c071004a01a40508037114101c60c180ab029a0524003805500d2146404c8888801302ac14880fb0f761904010810f001208d406b400981560a4407d87bb0c8200b401b80710012043c003813f06d602fc11a875e817f051c0a48091832a02440ca80690292052c05f82b7006a1dd20cac069029a051c0a5874b017e1cea09fc29101f61eec11a84ef1365043e03481018a3202644774009801214642e740fb8f3a131c0a38149099e065423940ab815600a601680290005035e27788ac816f01a404f895a815701a404f875903d201a40a4814b0156026447683ff016d02ae04f806881231e1c01a879e810b051c0a4802f01ae041201bc147029200da038c1470292009c081403788da00da034c0090ed900a618e831f122900260148521001100a6004859d001201c40a6814700d2230c0ee822b005101a6034845500e2258c0048147029600b448a810101a501a61da800880530024263814d028e1364014874f00da078c1d3405d828e0524102400980e2002408789688013017400380090f3a05340a3814b010a034400a86cf00d1021600481470292041402e800700121e740a3814b0002021436780d0810b01740048071098e053426c83130602250c4b18091124208ac43c8cad112a0ea44af88c303da0e3c0e480790eb501a6038830f062624841158181010a257a02ec009028e052401bc02f020900262cc80ab021e115426a84c7028e052426783130602052c003800908e632cc65d85f7004e0084123826301a607b4216841100d201741f480fb07d213541878309099e0c4c180813f117e00dc4758237080904fe22a81df0d1a04fc1ec41df91a200dc0b1c51911e904fe26c83130d321a6c32b86930c9a0d6446b8367043e14042b4853081f70c4c18081ed126222ec44783d90d361a4c07d405d80ba24c404e887280bb143c189830103da04fc02e8037806e02744a5403788aa193432e869506b20d6c1c58037013a228209fc455061e0c241898301116a23ac444864d0cba1a5407dc35906b60e2c01b4069934a252449688cd0c9a197434e83d9013a0fa428788f2801326a4055810f01f600242bf831f06260c040b181ef081201a409f854f09d1058e0a3814d030d050612382910f790026055800706260c0408781ed11a60c7c00480028073166c3354009828e136407d839d08aa133c0a5802101a610441c0834704ea0804004803903fa21ea055c07101ae02ac4ad40d788da11c40f440ab80e211540a3814b12c602ac01380d31186035c080c41100e203ec48740d792ca1d8404e88ec8157133c26c80ab0702258c0038895128611540a381490206050414885d5069e0bcc299896c815700843aa872c804b0094395407180e2146c0b1407181ae080c07d8219028e052c0b180d104d6034c03883df07ba0ed41a44071828e052418b807105221e74081846f005a2684149894680e3015c43d8219098e0c2426c830103be147c0178021130e0ea444e807901561e741568947133a0c7c189830100e2059c0f98c7f0a6e17d44c940ab829a05240a583db020202dc3b387410e7202ac47841df80ae26741eb84c7029a051c26c8301076a115439b846f0752268425c81df132e196c2fe855904a90c5e10c814d028e23240ee80270a3d058e1018219061e051c180814b062e034a06bc20302c6035c22a831f028e05240a580d308220f6c05b80030136009c1f888d282c7080c23680d7840603ec263814d028e052426c814b020a00bc016802707520d1c00b81630f2e035a0b1c1470292080c082814b04320c3c068830101a6109c137802d06920f743ce8309055a009c18f831302c605ac63281f282c7051c0a48203020a05340a580fb01a20d1c00b802d005e131c26c80270752058c06b43f183fa23ca1dac147029200b4082434f86120c042ed82ac86930c24180879d07ca15ec156431781a2109c1374085829a051c0a580d101a600541238411010909d60a6814b002d086e1c680928407028c04d88f510fa1d320f4c14702920c24180863f055a06560178102827f131c0a6814709b20ea42a5806c8077108c25d4039829a051c01b807904e900de0a68147027e00dc01c803b0e8e017c3a84039829a051c0a4873f00be1cf201bc147029200e402d80370f0904fe09f80370f1104fe0a681490ea600ec3a14009861e) (ReplayFast.packedGroup 6 0x116c16482968a9f19ac325864c8a9717443de87bb021222f430744b7872612dc0c7403984960a4c01c4147805e051a0fec41103f912e601784710215088e25c82228a8f0c6c651453f801a03420e1c1b30046070a29ec02110dd14a62f8852e86c71ddc1b1837500e10e861d080708a4f19540304525851a1ca21aec52506ba28fa292c87f0392073459e444d8b1e164c22686dc897312e411343f184d60362115c4830d8e08aa1edc225016e23da178c2ff07e10a0614083da856f0e44178428f851e0ada01bc4c3006d12b628084ac87b30bf41ec431780020c5a033c4b100cd133e282864e869312141a441e789ea079a259c4b3107d075628581d4895b15bc40541839156060a1dec1c9071e05746368356841716cc2d787e3099e12b4223807083eb07c410583bd03e9148e2798338883f0ba417180d0883312a4255855a882f0f142ad43df895201c420f83a687a70f4c1ef435d86ba295219bc447089216bc068833686bb072c522430994aa13bc537425584aa0c245a4841516ad0c2620b841916850b160e481cd16b5084e22a8c32826f20ec18481370ade17b42c6828b058a084a0ddc4ab101102161e08349010a118a09bc5ed0a0214b441d856f0b1a0a2c29185a5026e1fe40dd41378bda148c41d856f0b1a0a2c2d285010a5a04dc2f2835d03770c240e0834e826f06ec2b785ed0b1a20ec14585230b4a130409b82e10b6a15340a241bb8ade17b42c6883b0516148c2d285010a5a118c2f685010ade177c41d83090b1a0a2c238809103760d3a291c5ed0a0220ec18482c50ade1634145852300d2180c15185de8a4706e4184413790760c240a7856f0bda163441d828b06120b1428082130a5a148c09b80010e2a02fc3d3863705c20bb40814137863a14042f6856f0bbe118c1518485026e0e02291c5ed0a0215bc2c6883b05160c2429185df054602fa291c4d1051602fc145845d8c061692109c5010bda15bc109809100d2177c30286030ad213442d243fd848201a21a3c485094201c2184c5ed0ade163441d828b02a6218428085ed0a5e0f2c2b78217048215a403482f98c0a02442ef4193832615a20cec02d054a0b2c184819c852b11741fe83e08233097c013812f04a6046417c829d00d20d1c0eb821500d9046608c829502050966133825900d10fb60c781cd07da19921b7c57707cd01961b780650021148612180ba86db14fc1b680790d1e18c4291451f839230ec324427d84be238413e80688a3b045c648439588da00bc066835f09c60e6c1ca83e507ce04f4221848f00e1146e125815e8a330c7c2bb879a8a2b0a6c2ef406786360c7403383a88a1f0dac55d44d989c20b6c3e444d58946042a269c24914ed133e26184d1085d118e2b7850110cd032e0178463098612fc15a80cb06bd0e2623184c3097e0c3c3b1850309520e22263c24318b21c544738590897b19dc36e85b8897323840b7828702c90dee0e0837b10c112d62718590893f038c068449988da0f821d1cc7d04be08cc0554237874608da23dc48b00e111e6247840488bf08cc2bc840b0466325221cc223044a0a441238038881f08cc206c225081702dc11141fd88aa07f2090c1e50241102616d82e502050fc60b282e902050fbe08b80b487bf0f3429843dd803e198a1edc27302ee01a21ecc2ff04b606021e8c36d0c850ede2778c0c85e30bc42c343b589a232221cec4f708460f9c1bec3e306761de425184830d8e01c201dc57700750d3e26884c907010d2625183c100e10d1e0eb8168860f0bec18381ec860713c41814129863a04a2160c10b020a0b0431b43418ca20e4c25a832884030e441b5835682cf059c100431789ca0c5a190c02d0a0a06c44168317833a066c0ab86270412059216cc56100c1044e16c8112862b06842cf40e78672081406980e706a1025e23b868080eb01b404b8074827b041409e81088627117433a431187fe1b52187c76303be1742184c2250ede002a181c6010a0e154a180c4a307590bce18f840d0175001e0038676857f0a3c03442b98ae20ffc1f1413d85be04f202ac3cd00a90ade2db8181041e3162155ca410c2a2caa13ec16f05d20a1c0b680d101b21124119817b01e5059615e82dd00d102ae0ab8155044205943e480aa84030b8c1004097878e025a0e1c30705f606740cc850b03e904960ed8777084a04941cf839b07c2102c0e14275825e0342124c24904962a0a131c4a10209095656f8ae508262b8211bc39900e101461e08050824f0c7c2bb826b084e036409383e6845713ec3e08779094601c201ac0d301b2113c01a40ff8a3a109c02e80ff0ec5087e1528226841b0e441f7835a840b038c06942038aea141c3fd4007800e229a100c007101907a600387e683c7001c46e41df800e170a0eec0070979076e003889e8387001c3c54195800e1eaa0c3c00710ad060e003883882c7001c1be414d800e117a0a5c00706810526003861c828f001c1e8413f800e09f2092c007024904de00381c2821f001c2924101800e155a07dc007057d035e00381da817f001c2d440b7800e151a055c0070a4d019600380648017001c0054091800e0c82042c007195101c6003831480d3001c188405d84c61a9a02ac0490ef900de01381370da500d614180f280531404358401d89ee16b2004c4230d95001e0038037000e)) (q (ReplayFast.packedGroup 6 0x31e1ce809f017a0104063821d049e175210ec3010c26058432c83f509de2eac5d48ba5043a2daa062c24f018a0a145d343b789da0eda1dcc1550db2055a1cec39d013e2e221d6cb9909d62e721cec31b008213cc04f839d01320eb40a2884f09da2d9c2d08a9e875b15c4286439d813e13cc28583690a190c06190884e852f08e40aa42858722201a117c4f30d8900ee211879909ee1194117857f00750a0e5e48bcb155a2f14320809908aa064457e426f956e0504549421f8636087a0cec50503390946312866a818f2e345758b8b0b9e093c1c881cf0b1a031c2b1422b8722073c1dc883483ff0c6c21283d90ef21f7465784e306020eb433d85db0962311c069828304de0bec17f8497079e14b4297847d0791052e2c385390d22031441e40fb8b522baa020c0410afe03ec27d85b90456088c20d825b04a21b740ff8369046a12f40a587bb0b1e08942e98151072d07fe07d804109f6183c140864f09de208c04c8b12822b0a94016810f03fe22cc08a420d8a020a5a07dc28501f6010410684dd052f15fc23786cb055232ec2aa85e6841b010407d831b0afe1b2c63f820c850b010427980fb0636172a07dc39d01f508be26d857f045e0ae41fc85b708d60a1207dc041096a0eec07d8296866715fc26d833309750eee020856d0c1e13cc2768b59077613bc228456d80822b8c04c8281151912d6307857f09ba067427983ba88a300945ae43bb94862d845af8b2d02822d6a139c43704e503ee14080418ada010427d861d01f62bb404c8a9d06220e062868b8881f713ec30e857b013e1b141dd87af0a0228f45888ae90a2e2c3a020c56d09f603ec02041a38ae20da41ff862d03450d563538af485a32a6c04c8aea85771aac5794041808215b45768099153a2e242dc84fb09de31f45ce857106d20ffc0d1c24311c612d2020c56d09f6010407dc7dd084a081c34084510d8e034c2ed80fd1931010604d809f0ada16e427d831b162e28f458a8a7d15fa000c10386bf18fa00b41aa8ae90082199416884ed09de08745878b13095a2c42020c29315fa285c1b58a3d09f6081c4fa807906a6063c3fe818d1622071c0d181d9008205bc58782bb01f60e043b2456d966a026c2b68a8d084a0ae422d46e18c56300c2778bc28da72e642768b888a9312bc2a483ac8d9f29a4357c4ef14a515e626083ac8a1b13bc5ce445b8b562cea1bbc20d0d950a5e56e8099151108362fc846f05520a5c22d41418282073420883770419131621284c481cf1de407340ab845a02aa1aac4c906a90f6e010850c867715e41ed42f185fa0bc2092c12506750d8e2818362873b15dc1ce44ad863e12b22acc50110bd0f1e163855880cf0f1c03346a589f2225a117c579045d0cde26083368adb2cd404f8ae288ef1abc35242cb96ee13ac5b9421f89e611da0cec21f033a0b8c1654141872215b40a083ec8d8713bc590456d8f2615b410e464f95fa0264556439586020eb42608133072a193c34046bd85261ac61c883ec8d5f027c04d8a7286ab046c1aa46ab81322a8a353c09915491a9656d8099150d1a7626187ce8d37027c04d8a7c8d331474076468f804e045c3ff468d8916101a33ac1a10a3917762ee81bb0bc919ce242837e8cc7104c20a8b04832f06840cb46538aea194a330c4250d95197e08a810a8cb7027454e465581b61abc1f741978a02218442f83670aba065a329c4f709d113c63b981bb08c50d5e1c8835683fb04440fe82b8882f2e2c2768ba0806b00d41f1403b88461e6401d83e309a20c0419943038a0e180427884170605193e21282048a8f12a42a3464d84d20efa325c3c50751153e61b854e8c93091c621454f8cba19a42a741f583ea066a322c4f7102919060e7820c8c7f11540c8463787fe04da109c11105721044109461d8af60f62252c38d182e19cc1ad44778a1613a21ccc4a505090d4630e8228867332bc212839906721af423b83508c630e3c3f8437d884a0df21dcc3b90cb1187622a84110ec5054611680bf02a118561828c76850308cc140437d8ae20df4058460f8afe0f66212837d03210a0645880b70f75089611a85730cee11341ec825f05020b0c11245b98aee16e2305c2390c3d17d63d9801688f70f0423d45db884a0f822ecc6450bb22fa41c78bdc8bb30e4c1c88bd68baf0e3c62945d589de2ea22e1c2bd0559134e58284ef16450926124880509a516b61e285528a4715dc1f281df06dd12b627a85c28743118c25784ac850b16b414285b2872f0b0c3d84347872e0e82066c02f08da03341af8c1f068d08ae2bf822a898b0ce429184df060206421cfc3cd09890e561f383e10ae21f1a107c20f0c150d1e1cf8394829b00bc1a38503005e05341b043478a060dd41b8834703b9173e5c785fd1715170e2b881448677064421284df0675082e36b820a845713ec1f1822b07cd16e627c8799084608ac1f145b5989e18942a741db805e11b40ed45ab89de2d722d4c4ed15dd16962768b1e8b430724408459f89da303a2cec4ed103d166e2768b508b2b1a7c5de459386ea0dc4038458d849e194c35285a08b0b13b45be42bf96c6291c0e48b2e83c305dc0bc806883a705dc0bc83fd030d059610782be8017074c0f0800b02ca218a2acc0b30c5d11e605c80b50d8e11e22abc2e70b59116e2be82270bca17842838554852f) (q (ReplayFast.packedGroup 6 0x15c423d813d07f2012c3138157058e091209fc009005e0334236841b0842053409f813d0926077427183e5078e0ee2004c009029503ee365846f09e1011e012803b89de13b45f84025976613ac5db4009801200ec01284f70aee0f645844025804a00245f6403b807613cc004831b034607fa01dc02500122fb4004831b007615dc27b8047033900ee00480fb039e00940ff857f007608745dc41cf804a00240e784f717d9073e004857b0636073a012c009041a085410f882b004a067210fc00901f608342bf8215043b20ac11a843916f108560048bb0841b00245c9820d00122ec4415819d10ca026c55d420d801203ec1068b9316f200e45f7420d801208345d88007105508360ff80090d96109458441ff8012027c5c940fb81f600245a580090b722fb20d1c57f028a067207dc0fb00122d2c0ff8009095a067207dc009034610945a584fb040e03ea0d1c1a303fd03ee27d80fb0f8107fe00481e390562ec20d1c0091696002427d8b090b2e068c04c8aba839f31fc0cec83117610576236802f061d052e0048a5a8247089c29d81068227085431440fb8ef215e434040b191822cea020c57107fe131a004c00906a60a04020800703fd00260588041084a0ae400480e79492031604d8a32808300240208a3c81630024529800910d50106004804105020264519407d8cba19a440740418012027c524401d8c562992004c01d0012010403e801d041a01041bb801c8083044c020807d003a02c4280831b0af631fc0738ba7171a03ec09180c50d7e312451186910401039e089804100fa0074058857b013e039c31b866101362a0a073cc0701ce134a089c04100fa007405885010af6052c089819d02ba17b423785dd0d95067657580e7171505760ae80e715d9044e0a5804100fa007405885c707ae026c08981e3033a18dc3308a808227092c1c881cf106a158c32e86590d2a0fd41ab85870a8611d408941e38cc22c020cec6610d85052e020807d003a02c4280831b0af631fc127814b013e0264091821c82970104127807d003a02c4280831b0af631fc04f8249024715ec1c881cf0296310c22a865d0cb219b41f285dd0ac21a541fa842106620cbc0f1806106ae150403b83670aba0f5207dcba715e6039e31f81228163007405880e70cc203ec04d819d09da0c4453c419d862229fa073c0bd003a027c04c80e7062213b416840e786222a7a058c0b1003a198407e40c782aa22e40ab40b1813e0eb203ec22f003b0d4c03e801d016200ee003803a816301f4003807d050200741a981ff0162039c2bf80c7160a2c1c5808141033a2b9a063c0c70afe0264558819d04dd07fe2bf842509b612ec3e1844b098a0cd2058c819050202c20c8c4ef181102c627780991589007603e80b109e60d4c003842309b615fc18d8c6305020cec3e183330b16152400e40b180fa13cc18d857f028a02c433b8235089a237c3dd40b180fa02c4279860f05020c6c2bf814501cd03f658984eb161d039e142809906a9031e5828099156902c603e84f30c1e0c6c2bf8145050213bc276881d01322b3203ec0c700fa13dc211857707b202c415c8aed09ee15dc1ec869a8163039c063807d09ee15dc2118041016203f40e7879908aa161c15b86910bf6195c32485b281fb13dc2bb83d9160102c6063807d09ee15dc1ec881880fb039c020807d01fa06440ff80b108aa048c5cd419186a606445c541ff8a1a03f607e835301ce01f4020831b03fe06460918455043e137c0c84123839e161c29c86910246195c16b8c4683ff2f4c5ea8039000600b45ba40fd80fa1094073804101fa02c415c845501362b0c5638641159103f602080e700fa109427780fd09be0f9c6028c0b1812115432040fd81fa01f4073804102b20d4c0ff40fd81ce01f4212804101fa08ac2b882b9050508ae07e862b1785087e2128779072a32ba07ec07d084a039c020882501620ae422a809b09da2b3c565864115a101f607380c7008203f45798af515e20e440e7833f0d6e1ae434a8c4f00fa05c407d87a7142a080457540fd81fa039c063804116022c141158b0681fb039c063804101fa087c04d8b17162a29f401c886515d1087e2778b21164a08ac59140fd8b4a13b458c822b1639039e063831b09e6039c2bb814507b203ec27980e70aee0f6421180c701fa0ae410f809b14f1087e18d84f30aee05141ec882081fb0c6c27980e70aee051406383d9050a13cc2bb83d90636051440e40e789e6031c18d80e701fa15c40a2837d01f503f61c080e789e6031c020831b01ce15c40a2821f06fa026c14a824307fe1afc1dc80ba81cf031c020835301360aec07e823709e632bc27f81590602039c55a8ab700722a4a073c42509e60ce4073843711150c0601684d706010a5653a8a8500722a0a11bcb07160a00e41908ae681fb026c14284f3084a32bc18d8355052a000c11b841d01fa039a1aacaaf09d62aca15dc04105762092180c1b100ca0e0c26742bb89de302c604803906422e02142cb0309d62bfa063c041073a031c211809f050a0ae404c8799154211540a542858f3211540a58249971605762778ba4818f0e7405e8041013e031c04c815d043a105a0aec1cf050a057462181710e2a0922142c3910cba196434a83f50b0e150c22a8111057617f41aa421d95422194309881116d1) (ReplayFast.packedGroup 6 0x20ac2088bb1027e092c36081f5839212020cec02b001e05642bd831f087600c4075c3ff0572090c2c884c701d61272007c02b0012003c0ce81f50c6e216a0fac19d00560024429419d805603f60048bac809720ac14280cc801f012c015857b00120c7c0ac86cb08de0c44208800f0a0231fc27e80cd0b4e179c14884b700f71ad4367400f80560c44007404780fa1a2434a84a4801f0c7c656804b00561b2c03d802b03ea05641ae8411003a011c07e8355071e109c275800f179d01ee1db82850075012e015804b0c6e00c2015c02b00f60a9c36d407b833a00ac03d86d310ca14320cec07b171100ae179802b043201ec18a819d02b2056c2864315863632b418a402b85e600aa16cc06901220afe09a853c805701ec5c88219057e00ac03d815916ca0a145cd82d90a190c56276831516cd00ae10c807b057e00ac1ab42d985b2056a015c50d00562e4a1abc21900f62d941a8c50d0b422922198c39304390c5627683ad0b42292a16cc6010aea140462c82430bda06e42c785df0b7a024215fc07b0da5086603d82f3171107d6179815916c60afc40883ac80f701ec19080a300f6209c05bc69f06422ef203dc0b70146056403d819703ea0864436858509da16746008a6118b2092c18a41f5816e0c6c6568159016e01ec0518357032e07d410cc15b108507d62c2821903ea13b42ce8a2d14c227fc30682d917f901ee05b807b016e0cc40ce80a3063610ec025835110221672198c0a306ae02dc0ce8b6f177a0cc4513886d014602dc0ce8bbd02b219c44088678866308640fa89fb0636027c57d8cad087e0cc4528435782b20d5c1ca815b01460e0c277859917c90e560518827070716645d74357814602dc0ce835709da19145f143578c8a2eba147c10102a502de14780b710ca0d5a1bec8270b290db64218bba86cb0c843704359902e232c305806881a7214c5d640b98c16038c0ab80b5017202fc2478405088604c406940b786ae056405b815b051f0d840cb415b8ade1c5412185ed026e163c2008833051d02de1ab8359032e02dc1218360816f15d4280815902aa055c0df83610bda04dc2c78401051e059430184630bbe0a4405b82df02b6127c0e5877f077e028c5fa43618146210a1acc0a316f50d5e1ab80a3104d0d5e0518594865307ac09d806c850b0e3403e86890d2a0a1419440fd813e03f21aacbd10a2e2f3216cc079039201f41c882d886a3072c4204349836e04040488347826214f200dc01b02a5085e10b818085e715f4207427381460bca107c45706b107160be823302ae0ee410781c5016a088417d80e304e50d160d482a100d108ae0ab8155034205c428f422582f6089204bc4d10455004e0098096867f1404428433b804e1a82137c02f04dd068e05181a283eb0d4c0584023804607d219cc4bf0d390cbe197835a866b07243fe421d8fe201e410e43338aee1a12127c38f0afe093a198c38b06d90cbe3488c4900c1018e31c806286472e1c04e8a9a831f18040c740fb863e12b407d430f8ade0c7423887f9061e00a41d04319872607342938650861f0c7427a850909d10c0633780b083bf15c40ef88a285e7028457640fb805203ea0c7c501031d0b5e06d844f07dd0b460978102859713d4362418f8be21452015c1370802100c0c78467005502ee05d848305e50af615682bd0c2900de25180368583121423940ed810e03b206ec31d01b90aee085831902090ade55f80a315390586423816084d700a409240d584d6035214ac48908e5083610682f6850b0c8c364428386d6086a137c46d0a45094e18f86a281ab13e41f880d50a4a0652092c0fb0249093e2da854f0d160d42065c46d07ca0f9c22184350952032a0efc1df07cd09261c983ec846f104425b40dd8a060372117c02f100211c4160407580ea05aa115c3cd069209da10fc42706dd018e333869300c5046608c825f025e0e141298618843b31bc030402b80560d1c1b242158cd6306447e420d8da209da0c7c50300560d1c2c98360812f13dc1a2842b04d6025a0a6c38b00ee09da031c58707220734031818e81630834058831b0006053410a8b89004e143452481c91022196a10ac0b10636000c0168b64841b02c44608b3483ff0dac3c840b1814602c40048be08163028c058419d863613dc3d240b183fe00240e780b10636000c2f5819d14560dac5fd80270526297c04f81c900722c34040881317f1067618d8009000608341b5802714be0024421819d0c1a2fd2106c009145507fe05180090636000c0168b7a83bb027c57e41cf8012065e0518bba8163230405881cf0636226c0ee819714360dac5b0845b08ae0a4c13d81a118b2027454641978636226c50d836b09da07fc2798b5b08b62d643c08a4307220b140cb879083ff0c6c22d834b16b107760048b4e839f230418d8cbd1659068e04f8b0c80270d14352826b002617a20cec3570d2a01f20a6c0091729052e60d87fc827f06445e441258af61b2c23786d50a021f642f785dc819b2f142778c0480131ad4004404b90962dc2018c82f16e1002600481250062012c004846d027e1d8a064c2cb09de2152025c009063603240254031801200c4288846d019a076c15a8777073604f4249807108361b1c24c404b8012012c092c46d005e307c092404b801211b4066802f027e1dc41f383e10736)))) (q (q (ReplayFast.packedGroup 6 0x2ad2015c0c900562e2201ec0bb013e026c0518aa714f22aac23786b5028e1b2c10f8a311552104401e8ab4819300ac007809b155902ee04d8a9280ef0d3c346402b8056003c03b800f0126028c00480a981362afa049c00f00fb026c55c40779722002401fca9d013a2e5201ac0a3157d00ae01a89e7006a00ac01f814713f2003c04d89ed06d61b2c35a84110c8627a201ac02b007e003c01a8a1d028e288404d809f14162814365846f043e1ad42088a13140200f612581f4806b00ac01f8035028e0d0c36586d508220fa419586830cfe0c941b58b92806b003c0a3809b06861b2c36a841107d20cac341867f0a1e0c92015c00f005627e404d89ee8057003c0158a2101362832015c02b068600f401f800f006a2a7404c8b9306d602a410d8093071601dc36984ff15da292417b8277041a07ac1e981bf055a069203bc31f195a293201ac4ed0686003c04d809f15760dac054821b01260e2c411857100ee2b2401a8519158e28cc53e824b05ee071c0a5403594fe28d409782f7006a071c213814b04962b3a03bcad5150228dc09782f7006a071c213814b04962b4a01ec077007a00fc4fc800f08da026c04f89f313d6094c10f89e9007227c201ec077007e00f403e8a20807b01dc01f807d09da00bc236803d03be140c05d81cb04a60cc4525403d89de213c2818253056a293c1c5803c8177140c2848ba080fb13b4277809b013e003c23681db00fa092c05d836915b200e41298a388177138c281850907ce2b4456584110396058203ec1db08da01f41b4826f15ad01f6271850307ce2b3c2138a7e80ef00fc00784ed00ee2164277804116d501de04d84ef152e2a64025c5030083076c1b4403f807e028c007865a807f2e5404d800f157d00ae5b28025801e026c54a400f80560a04025800f01fa00aa007c04b1712012c020802b063e003c01f8c27022202ec05c807d01d61e9c01280c9003a0e3c0e4807681d71b3c087803080fb00fc05c800f0056010405d807c807f010402580eb007e0772075c5990096010401580eb0d6a00ac01b86ce81d7015c075810f00360772087c00f02e208541498bca81d700ac5b681fd006101de08d8455065e1d1403b8674809700ac02580370a1902ee1ac80bb0c35012e020810f007e003c015804b102e21941fd80ea807f205c01f410f80561afc0158009021e00dc429410f8056043c01b804a821f00ac01b8041021e166401586b5003605c4277886b105628bc1b583bc822302e4121811101d61ba4243410f8056043601b803081d70ffc12188d4816f0c7c199407d88da046a025c09f1031010601586b502b200ac020836500962e24015815900821b3c007802b009605640208031045602dc03e813e816f00e45e5407d8dc20724007802b001205642bb8519062607c4066849100fa1a2434a8bad019a15dc0048393121610441b783e308aa11b42c5858703ee1fac5db85830fd9012e0ac802b008214340158599001220bc429802b001e13bc37086cf0096302c28c8039032100f60e4821c806f0c7c0888ca501d500ae015810f007a00dc05b802a806f00dc015810d10ca210a01fc60b06b200b40718003083e139401f410d806e209a07bc51d11b20f6a063c1a902a608240cc4037807a001c119803681770a84016811705e2233a01ec02b064200f205ac2ef0216040c3048294814b13042508398807f067c1a2819a806f00ac0ab81b10dc100ae2cc802b000e00fc0158c59006e07041be403f8056316401b81c1007b028c3694037807e2e54015871502e200fc62c81a1016a147c01b80a50526063433485c5177628ac52f836b013e30d401e814d161902d601f8b7a814b003c5fd803f806e00ec0158159014a115c33e80a3016a182c5108c5903420dac01f827b0da60d440868291017e009c09a8102816b1c5462c81a10486031c14680b5021a288401fc36b007e2242052c00f01462e7a01dc0a316c900de5f080a3172500ae015803702be065c11986e90b3a00ec27780b9001e08cc374845902ae06dc0aa8033014a08ac2cf845709da29b400f8003115e02ec39980f70df500ee11986e90075065e0cb8843006d065e01b80a30a19057e41780368237045c01088870be502e611f81bd02ad00de01586e10dd208cc01b402b8172210c05c815f005613bc0508a188057057c0cb80b9023608cc00784ef045600ac501415f832e071405c811b0466055c0d0815502e20dac107815f001e13bc0508b24841f071405c836b032e046c1198157034205540b882a702bf115c107827b0d220a4432b8221048e057a153c233001e13bc115802b14e1071605c81c509de028458541c5832e02e408d8233001e08ac277802b14b9065e41780b981722eea015c233195a00ac273840a817302e40508afc8173046c01882330456056405c86cf018e10dc0728274817308cc0aa845f0172071208dc11b0a1a00da08dc361006f065c5c4402b8756009c09782d1023611cc2508205006d003e015814700560a04007419d88aa087a007c02b049a003a075c3ff0a41003e0ce8159005615ec007831f087603ac10cc00901a50676007819d043200ac0ac857b063e10ec075850d001e06745c4821982b200ac2bd831f087603ac365841104320a9c12581f500f50a9e0ac80eb027d0866015831f087605642bd80eb0d96) (ReplayFast.packedGroup 6 0x139418e84e10c020c0c2ad84a3075104ae02e831f01c213940a4800f060e00f4134849f0bc62d3a087c2e7021e03640748188821f0bb417380d081070c7c07084e70636000427082bb01b216cc57180ef04aa043a035c31f063610cc12a86ef0e2607ec04182d503a218f2033c11706360c740b884a300ce023c2c4406786360004027806d0255014618d8001063a0ba4033806b09621ea402883a882e70c6c18e81f7010e000403684b1074e13441e186350be900b60708001010e30f403782e903de09dc01641718002220a0b0c0870636000418e8c3d00da12c41d383c10d1d057e0af8b4107222d1a0afc393071e2d320aec09b151503fe18f831b01fd050618f831b000201bc06c84a90859041e0838322811b03840f8814103da1ea404682090d31050618f84e70636000427082e30c0e0ba40a085b30216111c3bf401f858e007a092c00105c60b9403640f5863e0c6c18e81f705561c32070c4e1040d031613c80f501c20bd40b94029818a1abc014812482a305e428081e1017e14a2071cc7d017e038c0a940c594a6297c2778125014228f40ae80a3149100a601b80c50052003c5218a49018f15c433b82350f06098412d80c7044a05420aec25f0ced04964358a5681cf02e408d4029803a002452c401d828e296c0ae8125063e057c014801d0426001c073415f82be0c240af815d063e04940148a6b000e293409384ed02c104960b8815f14a613b40928a6482e3294c2768a650c6e1b3a0b0c09f1475057e165815d801e290a0acc15502ae06fc0f0412189c204820a6c1e70296038c2ff414b83b2079c034825709ea079c0f0816c81e7024403482650262034408180d9089203cc0568156828b0b4431441158c5a074c14740ff861603fa087c7130dea030438140ff88660fac12a872e81c7078405f8494803705ec00d80e304ca04ec06840f989be13742a240ed859a055a058c00f0161033e3c08a42817713b41908b58816302ec05184f5166a02ec04e84f501622a3205dc4f5169d02c611984df081900e6007845a806b139c27082fd05c60ba4175814100de17242d985bb0a8d00b6186820901d900ae20287b6804b118c1708772801f1664012802b001e2aea015c02b0bd602c2015c00f004a00b401a802d001e00940ac80bb016200ac07c87a702e2019406780390a3203fc28d86590cce2b2454a8335146500e60078025005a056405d80b1005603e40328ab9001e00e454a8285158500e60078039152503fe0078025158d033e07f80b181620c8401540b1819e00b60078025005a2a7201cc0bb0ae20c7c0078ab70526309c5188251007100ae012800f1582003c01284ed1559009601285eb021e00b401280b1064200aa07cc0f90229050617187cc824721740808617007903e6283856f0bda1ba43d380f9048208ec0be82f90079045628085ed0dd21e9c0e081150a5e08ec10b40258136009208ac5010bda1e9c0e0837b0a5e05f42b441118202231c0f740f98a0e17b437487a7038214bc11d856703010096012809d005a1afc5ca4039871e1a2c34b82290f720d6a012c09b004a00b45c84025813600b45c9810f007200b419080248073043c1908111005a28841b58039005a2d9435a8a49071e07241de864701f104460168b88821f026c01686d2819f00b401240bb8176033c087809b005a02745cb410f819e003c277802d01360c8a067c24d019d03fe18f8c26819f033c00780a9005a0e0200fc01f0fe5033e35f80ce81d714041f940cf805a00941c040cb8c061722063c2350f1e19dc2b9844d072e126c26484bc8177003c05bc823155900b6003802d001e02dc04e8822816f003c03dc09d1559012e09a806c805b0db4007857f0d7e024c03d804b054a00b408a876f091a031c034407b8afe0aa436a846f0d96152c317807a8097012c003821880f7009c091404b8afe024c35f8009001e01ec236802f0ba20e243178105009602dc065404b88da17443b1815d0a1200bc2bf800904a6033c33b804b0f860ecc1d7835e816f15fc049815d0a060fec2368763016e19dc11a85a30b1d01ee03d80bb000e2e0205dc00700f602ec07f80eb105503fe5db824f0d6a295a075c24f050a0c7c6568a6e817701ec2bf831f0dc2051407580bb105503ae5db824f0f02295a03dc58100f602de0ae85030dc101ee2c08031016e03ac2778581019a04fc5e58bb1028201ea075c00f01fe13bc32740b78b0200c4277831f0afe02dc0a28581176202ee12787810d9d02de2c086e0812708c43c1407d85ba00f2025c6b30ec5011e2ec832c807b01a408088c680730094007803e804b00940158301008e003c01e8038808f00e400780a30136027c0498abf016e012c0078047028e01f205bc507016e026c0a38abb01362b1c36586b5049610440fa8a328097026c007804a80fb29ec276846f157a087c0924047863e003c1b580470d9632b42088643146d012e5088147050a282a01cc0eb063e003c025809b013e02ec5538ab714f232b455482931462072401c85d7033a2ad2025c00f013601f4564809b001e13b408788231582012c55d410f863e003c1428ac3158232b428c8a3300722b1a083c0a30d5103f62778c0a81d7003c05440bb813e026c0518a9315562adc05d8a788153028c05440c98bce12cc08340bb88da094c10f8a310072)) (q (ReplayFast.packedGroup 6 0x8c00b800b01ce12141e6837f0f4e0034422402d8046002c35f801701be00b40de811b001a025426584c3025211ca011c00d022e00840118035099213441d2803d027a11c41bf81c10f4e044c28e4035804600d401ec03d069203da01ec0e504720fba01ac6bf022e00841a6813d09061014121871507de0a3463b40238d7e045c01084bf098211a4082813309620d343fc8405109a0ce2005c00b0252045c0d7806501be00d4006837f00231324245834c801700f400581830045002e01e800d02521afc08b80210f6e0fbc00581ab036606d4034827f047a09d43ed87d30809002e1f787b7001a04a428e80df006a122c1bf80110a0a0e7c005827f04e9008e01e811701ca010c14c80690356075428e83dd0046139444d404381ca00f408b802105a2070c03487e1008500f61508346805700b400686bf022e008429e82d102620e9403484cb09a2039411e802a806b14741e680de805b045c010804f0422037a00fc391039a0cba006c00d1135005e0108117046605541f78157051a040414e840904410056613800d8066001418f80e1001e00340bf8ca7052e188442e861f002a0114024830b07d60a2c37c86f30e461c14398847f0882029c062400d801e0c7c070831b09ca0c742708017003e00d42198255005a290c00686d705d200f40fb84b100d900f618d84e5063a1384392855b02bd0036007831f01c200b4521831b002e00d412a8433003e2b8c0008703007a1c9402f805b0e221bbc03e82e30e26030437a800d02a60114081403d802e00b418d8001063a0ed401e83a90dbe023c1e0888d0be900f618d831d005a07dc18f8017006a10cc070800f04aa1c0c521801f05fe2b8c00084e509c2130c25184af021601f416d87110aa61c4c02c80c10dde1bd40068170805b007c000803d03d60ba416e802d09aa0c6c00b831f01c2003c01a825508662b8c043801f024a1c4c01e82e90e06030437a81eb005a0c741d384d107821a3c077403d810e007c09280570636005c18f80e1001e00d412a84330066001461e871100d614dc0b08172806b007c000803d010e012c01e8087003e005c0008034807b005c2728149007a01f4046403d863e007c000831d007a180c17682e105ce02d201ec0e1001e0c7427281491486005c571831b009a00f4272831b063a13842ad8553078a0ea429a8066807b003c0708a43003e005c571831b063a00f4028805d0c0e07dc029405d94860c6c272831d09c201740fb806d8b5a0ea202ec31b09ca0c74270855b00a7057c3864051863e0c6c00084c10c1203bc378805100a60b9437e80c30e221dfc0854053863e139c18d84e104160bba028c2df05b61bf40608708807b0c7418d831f01c2003c2728149002e2b8c521801f09ce138401e82db05c216bc2d98447085e1064026c15f014203d201ec00f063e038400b801f009a00f41f58007001e11da026c31f00020c2c02680510b76206c20384bf090604f2028c4e709c2155c2d8404d863e0c6c3f2403d863e038400784e50292005c5718717007a0704050859b167100f600780e10e0e0614596401f802e003c18f80e109ce0c6c00084e10246040401e8189003e055c11f82c7046203fc136820b0205005e2728149001e0c7c0708001000a02f4028801702460a3c080803d0312007c0ab82af047e0c1c163855f06160fac026870f0e2e1c1c398800d05a607e40a186f2802f04c4028831f0636043c02e8017001e0c7c070805100a613940a484e706360004270806d01b214fc19b8153085a0114131406d863a290c17d831b09ca138412e81e90ab605f202ec017011e014402982ff001e0c6c18e83b50dc60ea410284a3095e020a00bc00f01c201440298a4306360004272831d09c2005c06c82e305ce0b6c02e81f70aa60f1426a83a880bb0c6c272831d09c2156c02e401780a201b40748445002d01b6371800f063e0384521831b0002139418e84e1085a1284085807d083201760af870d0dda01643804053810e04ec09280d90282112406840518002014c04380510652007e080803d003e055a028c053010e0004016805100da05cc09d805c80a30c7418d8053005a1fa41c5808709ca052400780e1038e0144037812505ba03641ef83c107620eac0d0845516961d14596406f89ca05240708110805b021c2728149000230f4037802d05d2017605c803c80a70c6c18e805303ee0384272814903e2003c0958a4280a7017418f84e700020c74270811f031a048c080803d0312055c1638181014a0b04029418d89ce0c6c272831d09c209a430385b30ab6154c20c864a831304041c3803c8303047c0008181020200f40ab82c702110606134860702620bba08fc05d01c213940a484e700021384183807d007a0bac17482690b6610a408f810a82e31e9c2b5411f863e000418e8473023e040a02ec4e709ca0604300817100fa01742f341718302180418d84e5063a13840b883030ab6080c2b283a905861064326803c8303003c0708a4309ca052418d831d03ee07c4095c15f0e1a0b14596407d89ca0524070830700f90176272814901c20174095818102e20c1c174803c83030c740078a43063607dc0f8817c8257017418e80e109ca05240078a43063604ac0b881f702fb05f40af80a301e905f618d831d164e2ccc598838f166e073438641718636) (q (ReplayFast.packedGroup 6 0x665c98b89008a0c7c00c81c1184e02bc01489f90c620074343401994420e34141836b067a0d0c31d85cd13f205ec00c80ae808b09345b2401980320684366403783c20a3a019c1d703ca01a200ec02100c50026004869b013e002401b80488013002401b800f08b60c7c0048cad006e16640938c7d003a04fc37081e30d9e00540a680450d7a033200ec009049a0432004c09b00122ae404d801d006602da00ec09b049a2a542cc809b157601340ba80270042026c02786cb002a007420884ed0096190a027c175004e003c02780291485013e02681750042003c04d838f009e049c5618ac70d7a2b22027ca8f140e2d840e6836b05260202026c00f01362a242cc809b155205d401381270042026c02686cb002a00742088aaf07a22822026c09b156201341498ab5049228c2026c09b156d012e557836b141d011607e8bca806701142b8804b0066052c16583050482049c47180ec8067012c01b800f000e20a40198b2e8097003c2568007006e2cd404d8a8c808b001c01b8045013e026454e40458d362bb201fc09b007d00f612d82268003011401e83650c5a22ac0d68069000232f2022c153062e32f2000c4e50002136406b404384b602aa011c02308f100f605d8b3a8047008c639403585fa00d2017c01506ed00960048b90804703c422487be802f053c0b6816702d500560078015064e005c0174015802a008c01e8147001e009459a403d801e005401780250ff220041b8837506f211c418e8501008604dc2318c9f010a2d3c200854d095e028411783af025e2b8a017c01500462cd200ac015061e010a00ac02f008603ec0278015037200f402a4043801e116c02680230702005c02282b30062140402580530d9e010c63e80e3029a16641328131019a078c06c81cd071a104421e8623065a15741b386870a62199c0d086508087003c01183810086116a029c02f0a020eac013812f08e20b44028865f059e06fc016405181c60484656404b85660244151829b04ae05e40a58169009605b2026c0490046027c1c0404583720112025c78103e5012640c8afc808b05dc0a9404380a202a2017c023001600840e087a70dd202bc024862702ee0244017824505f604743e5815105a2133430882710aea063a017c7a702ee0704280804c804b009459d85ab008a00bc005802300850116005846f01460572017c1370d960fdc0224025805e0094019c09b151100960198a1b1696005c025845b0ade17b40278025037e02fc11d858f02ca0552025c36b0d9603ac2088643019d00ce23780a3169d00be051802f16720c4422d402f969e0c442d540178a0200bc18d8653005e00cc18d804b005e00cc00b815b08b5005e01784f300a6002402b813700b2013c03b81b9067e005c2b440598ff211c41d04057805e00cc22d40538bd600ba025c34b08b500ce43481cf00120d82017cb45005e00cc069830f002900ce019830f01a500be005804b0a02038c17d82ff0546015402b815700a6016c017857b0daa0b2c1e380c8805f038c151805518fa0bfc17d80530abe055c057812d17ae00bc25c80f3021204e421980ad0166114c1b1405781c60a8c02a804b00b2016c151850100ae179202dc47117ad016607182a300aa137c02b805908e2078a02cc2a30bc20b9c175816e80af14ac40081e280ab31f407185010ade04dc2f6824308020152025c50106a6012c069856f026e17b400a80e318fa090c20082a300ab163c22e85de802b14042b785ed026e03ec0dc81c100ee0cfc31680bf012200942ef84610c06181400a819280a713e412c816d02f201540f0404b86a600ce0258033175a014c62c80d280ab15d427c82670195014e028804f10a5014618f82cb04d5013e09b886118b201da025c0230a02012c51280490f4e1ba4057862702ee0244026800b154e0084122811d0132051457b404b809628a428087a70c4e05dc0488853009b15bc2f681150ab2177c30284cc809728a4024c0230016218428086e90a66189c2f88244808b14042f683690ee6118c25585a70376058c07c40438bc6057201ecc7d012100e61398b94806b0bec1728194805b14cc29783cb0aa1008e31985f7197609fc011829f005702fc0f08152804717e401c401789960056268840680232bac0508b86801b027c0518afa8017045c010800d0046041409a800b020208e465383ee8017008c2f98117001a008408281350016005400b812f057a0a6c35f80df07ba3164008806904721952011c00d001e002c00b802308d2129c251853d0056316405c82ad0676116a015c023094e14f425184a108d2003400a800f0016005c08b8021037a0ab417e840906760e140168c768047003400a800f022e00f406f81bd0046132424187b701b60d341448243195a00ac08084d908b5008e01e80df001a00d4044802302521afc239807105ae08e404882bf020100f60068035011204a400a86bf090a015423980b90c4e0b6201ac0230252045c0108c91009e07043394023801a005435f81170042132c268808b009e025c1e0834d004610141f78c790e2900b6121845a8047045c648800d004208e4080813505e201ca006c00b0d7e005c08b802100460034648804f037a046c016848509860dcc239402d8042045c006804f0016005c0118c91037a046c24281c102520dfa006c129005a) (ReplayFast.packedGroup 5 0x780010006002400380048013002401f82b6800b000c0048823013a210a001c019000600140058051005231640d0884d01c6099463e814d002604c42cc80d9082200442df81c7031619a434a800d01462e4c51081ff1735004600c8033008e1a1c33386930ca21ab4006400b8006004c005400d801228ac5fa820117c1002e00483610a1900160018013000a002401c40058012068a001c00301460012001c009104d00060008003000b00bc3694003814600241be4001801e00040088033001a005c001841108261054002866315f213e406e8048800b038c17d800d074603540518b8c8007003c000800b002a006400780010006001401480110066144c0e68393096e242c3fa86870c72199c030865100fe01e415881a7191a1aec2e0401780f60032005c00b001a005c01b867c802f00240588016801700340ab800b046619f2005c009016200c4005825b0fa90016002800d01421b9400680a30036004c5c2401b80120274083811914f1000e004800f0002004401989fd040e05ec0708003015e02c40d080150036009c014401b807a006200ac5991769004e11980368023230427d800d014602743378b85003a2aa2006c00907050006000800e801708b40ac82310055000600080370466000411682310056009426f827d0c9d00060108009020e002400580010036068c00840018012006417d835300160004014801500462f2c0068b8713ee287c22b8079003e02845c581e715d5003600480190526028c006801302962f043588bbe80470d4c0058001005200545e58b890012006401982fb0526003405182650262052c06c8237177d008600480e3020d00060008015004e32b427084e50862008407181590b86008c1438017048a0b1c164802d0211008e31683fc80430384270802705f604d426c80230cbd002e010800b006300240834021804200d4001400f8012003c22d8007169e028c59a4019800200c40038018806f010c0ac4033806600dc5c84033814600ca01ac4e109ce00d412d8222806f001c0694035845a061c1188036806700245ec4001801e0002011c431004e31f40348033006a01d200ec009045a001c1d1823300450066004803b16f5002600e8019000e00245c4403d86321fdc1a0401980321b82017c0070dc1007600480190da6006400e802f018e1b8200ec4ed001e2d6400cc019001e007422d4019800e006200ec0190afe0074012c29d0079007600c857f012608b40154019801200940048019003a01045c584ad070101062868019003a12b45cd401d801e2cd200cc00f166a006428180410701))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21139 : (runProg 6 (evenMask 217) (s21139,get4 s21139 0) p21139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h66 h67 h77 h82 h98 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s21139 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z5586,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1218 32),Z6884,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2178,Z7825,Z2178,Z2178⟩,Z3248⟩,⟨⟨Z360,Z6014,Z360,Z360⟩,⟨(R u96 Z1444 96),Z7184,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2364 48),Z3635⟩,⟨⟨(R u77 Z664 77),Z6250,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1646 96),(R Z7358 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2712 113),Z4224⟩,⟨⟨(R Z1040 u116 116),(R (R (R Z6546 u52 52) u98 98) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1972 u98 98),(R (R Z7675 u52 52) u116 116),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2946,Z5053⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z5727,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨(R (R Z1301 u73 73) u81 81),(R (R Z6986 u52 52) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2226,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z6074,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u77 Z1506 77),Z7244,(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u112 Z2428 112),Z3710⟩,⟨⟨Z723,Z6406,Z723,Z723⟩,⟨Z1723,Z7392,Z1723,Z1723⟩,(R u50 Z2751 50),Z4588⟩,⟨⟨Z1095,Z6598,Z1095,Z1095⟩,⟨Z2018,Z7723,Z2018,Z2018⟩,(R (R Z3025 u51 51) u57 57),Z5225⟩⟩,⟨⟨⟨Z281,Z5813,Z281,Z281⟩,⟨(R u82 Z1351 82),Z7100,(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u48 Z2261 48),Z3397⟩,⟨⟨Z518,Z6124,Z518,Z518⟩,⟨(R u96 Z1548 96),(R (R Z7278 u52 52) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2473 112),Z3830⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6446,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z7597,Z1820,Z1820⟩,(R (R Z2810 u51 51) u53 53),Z4757⟩,⟨⟨(R u82 Z1140 82),Z6640,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u112 Z2058 112),(R Z7752 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3101,Z5427⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5855,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1401,Z7153,Z1401,Z1401⟩,(R u77 Z2331 77),Z3512⟩,⟨⟨Z591,Z6160,Z591,Z591⟩,⟨(R u96 Z1602 96),Z7325,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2513 113),Z3876⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6500,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1920,(R (R Z7622 u52 52) u116 116),Z1920,Z1920⟩,(R Z2865 u52 52),Z4825⟩,⟨⟨Z1188,Z6696,Z1188,Z1188⟩,⟨(R Z2131 u73 73),(R (R Z7797 u52 52) u116 116),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3154,Z5547⟩⟩⟩,⟨⟨⟨⟨Z159,Z5662,Z159,Z159⟩,⟨(R u96 Z1232 96),(R Z6907 u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2185,(R (R Z7840 u52 52) u116 116),Z2185,Z2185⟩,Z3256⟩,⟨⟨Z382,Z6034,Z382,Z382⟩,⟨(R u96 Z1451 96),(R Z7217 u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2378 112),Z3649⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z6262,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1650 96),(R (R Z7371 u52 52) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2719 113),Z4376⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6572,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1976 u98 98),(R (R (R Z7691 u52 52) u98 98) u116 116),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2982,Z5065⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R (R Z7003 u52 52) u116 116),Z1307,Z1307⟩,Z2234,Z3333⟩,⟨⟨Z471,Z6086,Z471,Z471⟩,⟨(R u77 Z1511 77),(R Z7249 u98 98),(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u112 Z2432 112),Z3759⟩,⟨⟨(R Z746 u13 13),Z6414,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7568 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2776,Z4636⟩,⟨⟨(R u82 Z1122 82),(R (R Z6606 u52 52) u116 116),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z2025,Z7730,Z2025,Z2025⟩,Z3044,Z5234⟩⟩,⟨⟨⟨Z289,Z5824,Z289,Z289⟩,⟨Z1374,(R (R Z7122 u52 52) u116 116),Z1374,Z1374⟩,(R u112 Z2275 112),Z3437⟩,⟨⟨Z544,Z6134,Z544,Z544⟩,⟨(R u96 Z1558 96),(R (R Z7282 u52 52) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2477 112),Z3854⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6462,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1866 u98 98),Z7603,(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2827,Z4774⟩,⟨⟨Z1160,(R (R Z6654 u52 52) u116 116),Z1160,Z1160⟩,⟨(R u112 Z2067 112),(R (R (R Z7757 u52 52) u98 98) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3108,Z5487⟩⟩,⟨⟨⟨Z342,Z5865,Z342,Z342⟩,⟨Z1405,(R (R Z7160 u52 52) u116 116),Z1405,Z1405⟩,(R u77 Z2337 77),Z3524⟩,⟨⟨Z600,Z6186,Z600,Z600⟩,⟨(R u96 Z1606 96),(R (R Z7337 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u114 114),Z3881⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6510 u52 52) u116 116),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1930,Z7639,Z1930,Z1930⟩,(R Z2891 u116 116),Z4860⟩,⟨⟨Z1193,Z6731,Z1193,Z1193⟩,⟨Z2136,(R (R Z7804 u52 52) u116 116),Z2136,Z2136⟩,Z3163,Z5561⟩⟩⟩,⟨⟨⟨⟨Z186,Z5686,Z186,Z186⟩,⟨(R u96 Z1241 96),Z6913,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2189,Z3264⟩,⟨⟨Z400,Z6052,Z400,Z400⟩,⟨Z1466,Z7224,Z1466,Z1466⟩,(R u112 Z2388 112),Z3663⟩,⟨⟨(R Z694 u13 13),(R (R Z6270 u52 52) u116 116),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1654 96),(R (R Z7384 u52 52) u116 116),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2726 113),Z4400⟩,⟨⟨Z1071,(R (R Z6580 u52 52) u116 116),Z1071,Z1071⟩,⟨Z1993,(R (R Z7699 u52 52) u116 116),Z1993,Z1993⟩,(R Z2996 u114 114),Z5137⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1338 82),(R Z7043 u98 98),(R u82 Z1338 82),(R u82 Z1338 82)⟩,Z2238,Z3372⟩,⟨⟨Z501,Z6096,Z501,Z501⟩,⟨(R u32 Z1521 32),(R Z7253 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2436 112),Z3821⟩,⟨⟨(R u77 Z762 77),Z6422,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1808,Z7579,Z1808,Z1808⟩,(R Z2783 u114 114),Z4664⟩,⟨⟨(R u82 Z1128 82),Z6616,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2029,(R (R (R Z7742 u52 52) u98 98) u116 116),Z2029,Z2029⟩,Z3049,Z5309⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5830,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1388,(R Z7130 u98 98),Z1388,Z1388⟩,(R u112 Z2286 112),Z3456⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6142,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),Z7286,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2481 112),Z3861⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z6478,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R (R Z1870 u98 98) u116 116),Z7613,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z2834,Z4799⟩,⟨⟨Z1173,(R (R Z6664 u52 52) u116 116),Z1173,Z1173⟩,⟨(R u112 Z2074 112),(R Z7763 u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3131 u53 53) u57 57),Z5524⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5954,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1409,Z7171,Z1409,Z1409⟩,(R u77 Z2341 77),Z3536⟩,⟨⟨Z616,Z6198,Z616,Z616⟩,⟨(R u32 Z1628 32),Z7349,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2612 113),Z4068⟩,⟨⟨Z989,Z6520,Z989,Z989⟩,⟨Z1953,(R (R (R Z7646 u52 52) u98 98) u116 116),Z1953,Z1953⟩,(R u113 Z2927 113),Z4900⟩,⟨⟨Z1197,Z6762,Z1197,Z1197⟩,⟨Z2156,Z7809,Z2156,Z2156⟩,Z3193,Z5574⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5704,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1254,Z6929,Z1254,Z1254⟩,Z2209,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z6062 u98 98),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u77 Z1500 77),Z7235,(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u48 Z2405 48),Z3699⟩,⟨⟨(R u77 Z703 77),Z6288,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u96 Z1658 96),Z7388,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u50 Z2747 50),Z4560⟩,⟨⟨(R Z1089 u81 81),Z6588,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z2009,(R (R Z7718 u52 52) u116 116),Z2009,Z2009⟩,Z3005,Z5189⟩⟩,⟨⟨⟨Z263,Z5785,Z263,Z263⟩,⟨(R u82 Z1347 82),Z7050,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u48 Z2243 48),Z3385⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6108,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z7259 u52 52) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u48 Z2462 48),Z3825⟩,⟨⟨(R u77 Z766 77),Z6434,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R Z1815 u67 67),(R Z7590 u98 98),(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2795,Z4740⟩,⟨⟨(R u82 Z1134 82),Z6624,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u48 Z2045 48),(R Z7746 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3078 u52 52),Z5414⟩⟩,⟨⟨⟨Z308,Z5836,Z308,Z308⟩,⟨Z1395,(R (R Z7139 u52 52) u116 116),Z1395,Z1395⟩,(R Z2318 u13 13),Z3501⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6152,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1582 32),Z7291,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2485 112),Z3868⟩,⟨⟨Z936,Z6490,Z936,Z936⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7618 u52 52) u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2838,Z4817⟩,⟨⟨Z1181,Z6676,Z1181,Z1181⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7776 u52 52) u116 116),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3150,Z5534⟩⟩,⟨⟨⟨Z354,Z5986,Z354,Z354⟩,⟨(R u32 Z1430 32),(R Z7178 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2360 48),Z3616⟩,⟨⟨(R u77 Z653 77),Z6218,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1642 32),(R Z7354 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2616 113),Z4164⟩,⟨⟨(R u82 Z1017 82),Z6532,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1960,(R (R Z7661 u52 52) u116 116),Z1960,Z1960⟩,(R u113 Z2934 113),Z4929⟩,⟨⟨(R u32 Z1203 32),(R (R Z6833 u52 52) u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2166,(R (R Z7821 u52 52) u116 116),Z2166,Z2166⟩,Z3210,Z5581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z5597,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1219 32),Z6898,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2181,(R (R Z7834 u52 52) u116 116),Z2181,Z2181⟩,Z3250⟩,⟨⟨Z374,Z6020,Z374,Z374⟩,⟨(R u96 Z1445 96),Z7186,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2375 112),Z3642⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z6252,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1647 96),(R Z7359 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2713 113),Z4232⟩,⟨⟨Z1042,(R (R (R Z6548 u52 52) u98 98) u116 116),Z1042,Z1042⟩,⟨(R Z1973 u98 98),Z7679,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u50 Z2957 50),Z5056⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5728,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6990,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2229,Z3320⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R (R Z6080 u52 52) u116 116),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u77 Z1508 77),Z7246,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u112 Z2429 112),Z3741⟩,⟨⟨Z724,Z6408,Z724,Z724⟩,⟨(R u50 Z1724 50),Z7395,(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u50 Z2753 50),Z4596⟩,⟨⟨Z1105,Z6600,Z1105,Z1105⟩,⟨Z2020,Z7724,Z2020,Z2020⟩,Z3035,Z5227⟩⟩,⟨⟨⟨Z283,Z5815,Z283,Z283⟩,⟨(R u82 Z1353 82),(R (R Z7101 u52 52) u116 116),(R u82 Z1353 82),(R u82 Z1353 82)⟩,(R u112 Z2269 112),Z3433⟩,⟨⟨Z519,Z6126,Z519,Z519⟩,⟨(R u96 Z1549 96),(R (R Z7279 u52 52) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2474 112),Z3831⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6450,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z7598,Z1822,Z1822⟩,(R (R Z2813 u51 51) u53 53),Z4760⟩,⟨⟨Z1141,Z6642,Z1141,Z1141⟩,⟨(R u112 Z2061 112),(R (R (R Z7754 u52 52) u98 98) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3103 u116 116),Z5453⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5856,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1402,Z7154,Z1402,Z1402⟩,Z2332,Z3515⟩,⟨⟨Z593,Z6164,Z593,Z593⟩,⟨(R u96 Z1603 96),(R (R Z7326 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2515 113),Z3877⟩,⟨⟨Z967,Z6502,Z967,Z967⟩,⟨Z1922,(R Z7633 u98 98),Z1922,Z1922⟩,(R Z2866 u52 52),Z4848⟩,⟨⟨Z1190,Z6708,Z1190,Z1190⟩,⟨(R Z2133 u73 73),Z7798,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3155,Z5550⟩⟩⟩,⟨⟨⟨⟨Z161,Z5671,Z161,Z161⟩,⟨(R u96 Z1235 96),Z6909,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2186 u98 98),(R (R Z7841 u52 52) u116 116),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3260⟩,⟨⟨Z383,Z6036,Z383,Z383⟩,⟨(R u96 Z1452 96),Z7220,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2385 112),Z3651⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z6264,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1651 96),Z7374,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2720 113),Z4384⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6574,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1977,(R Z7693 u98 98),Z1977,Z1977⟩,Z2988,Z5101⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5741,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1333 u18 18),(R (R Z7016 u52 52) u116 116),(R Z1333 u18 18),(R Z1333 u18 18)⟩,Z2235,Z3335⟩,⟨⟨Z472,Z6088,Z472,Z472⟩,⟨(R u77 Z1512 77),(R Z7250 u98 98),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u112 Z2433 112),Z3760⟩,⟨⟨(R Z747 u13 13),Z6416,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7571,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2780,Z4644⟩,⟨⟨Z1124,(R (R Z6608 u52 52) u116 116),Z1124,Z1124⟩,⟨Z2026,Z7731,Z2026,Z2026⟩,Z3045,Z5269⟩⟩,⟨⟨⟨Z293,Z5826,Z293,Z293⟩,⟨Z1375,Z7123,Z1375,Z1375⟩,(R u112 Z2279 112),Z3452⟩,⟨⟨Z545,Z6136,Z545,Z545⟩,⟨(R u96 Z1559 96),Z7283,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2478 112),Z3855⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6466,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7606 u52 52) u116 116),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,Z2829,Z4775⟩,⟨⟨Z1161,(R (R Z6656 u52 52) u116 116),Z1161,Z1161⟩,⟨(R u112 Z2070 112),(R (R (R Z7758 u52 52) u98 98) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3109,Z5505⟩⟩,⟨⟨⟨Z346,Z5870,Z346,Z346⟩,⟨Z1406,Z7163,Z1406,Z1406⟩,Z2338,Z3525⟩,⟨⟨Z605,Z6188,Z605,Z605⟩,⟨(R u96 Z1607 96),(R Z7343 u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u50 (R u49 Z2527 49) 50),Z4012⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6512 u52 52) u116 116),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1931,Z7640,Z1931,Z1931⟩,(R Z2892 u116 116),Z4868⟩,⟨⟨Z1194,Z6748,Z1194,Z1194⟩,⟨Z2144,(R (R Z7805 u52 52) u116 116),Z2144,Z2144⟩,Z3184,Z5563⟩⟩⟩,⟨⟨⟨⟨Z187,Z5692,Z187,Z187⟩,⟨(R u96 Z1242 96),Z6915,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2203,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z403,Z6054,Z403,Z403⟩,⟨Z1484,(R Z7228 u98 98),Z1484,Z1484⟩,(R u112 Z2389 112),Z3665⟩,⟨⟨(R Z695 u13 13),(R (R Z6272 u52 52) u116 116),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1655 96),(R (R Z7385 u52 52) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2734,Z4492⟩,⟨⟨Z1076,Z6582,Z1076,Z1076⟩,⟨Z1996,(R (R Z7706 u52 52) u116 116),Z1996,Z1996⟩,(R Z2997 u114 114),Z5147⟩⟩,⟨⟨⟨Z247,Z5766,Z247,Z247⟩,⟨(R u82 Z1341 82),(R (R Z7047 u52 52) u116 116),(R u82 Z1341 82),(R u82 Z1341 82)⟩,Z2239,Z3378⟩,⟨⟨Z504,Z6100,Z504,Z504⟩,⟨(R u32 Z1523 32),(R Z7254 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2437 112),Z3822⟩,⟨⟨(R u77 Z763 77),Z6424,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1812,Z7580,Z1812,Z1812⟩,(R Z2785 u114 114),Z4704⟩,⟨⟨Z1129,Z6618,Z1129,Z1129⟩,⟨(R u48 Z2038 48),(R Z7743 u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3051,Z5312⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5831,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1389,(R (R (R Z7131 u52 52) u98 98) u116 116),Z1389,Z1389⟩,Z2292,Z3462⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6146 u52 52) u116 116),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z7288,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2482 112),Z3862⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z6484,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1871,Z7614,Z1871,Z1871⟩,Z2835,Z4805⟩,⟨⟨Z1177,(R (R Z6666 u52 52) u116 116),Z1177,Z1177⟩,⟨(R u112 Z2076 112),(R Z7764 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3140,Z5526⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5956,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1411,Z7175,Z1411,Z1411⟩,Z2342,Z3566⟩,⟨⟨Z617,Z6202,Z617,Z617⟩,⟨(R u32 Z1629 32),Z7351,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2613 113),Z4096⟩,⟨⟨(R Z1010 u18 18),Z6522,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1954,(R Z7647 u98 98),Z1954,Z1954⟩,(R u113 Z2928 113),Z4903⟩,⟨⟨Z1198,Z6763,Z1198,Z1198⟩,⟨Z2159,(R (R Z7818 u52 52) u116 116),Z2159,Z2159⟩,Z3206,Z5576⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5706,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1281,(R (R Z6965 u52 52) u116 116),Z1281,Z1281⟩,Z2217,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z6064 u98 98),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u77 Z1502 77),(R Z7238 u98 98),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u48 Z2408 48),Z3701⟩,⟨⟨(R u77 Z704 77),Z6290,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7389,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2748,Z4564⟩,⟨⟨(R Z1091 u81 81),Z6592,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2014,(R (R Z7719 u52 52) u116 116),Z2014,Z2014⟩,Z3006,Z5191⟩⟩,⟨⟨⟨Z267,Z5788,Z267,Z267⟩,⟨(R u82 Z1348 82),(R Z7058 u98 98),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2248 48),Z3388⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z6118,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),(R (R Z7266 u52 52) u116 116),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2465 48),Z3827⟩,⟨⟨Z767,Z6436,Z767,Z767⟩,⟨(R Z1817 u67 67),(R (R (R Z7591 u52 52) u98 98) u116 116),(R Z1817 u67 67),(R Z1817 u67 67)⟩,Z2796,Z4742⟩,⟨⟨Z1137,(R (R Z6632 u52 52) u116 116),Z1137,Z1137⟩,⟨(R u48 Z2047 48),(R (R (R Z7748 u52 52) u98 98) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3081,Z5417⟩⟩,⟨⟨⟨Z309,Z5837,Z309,Z309⟩,⟨Z1397,(R (R Z7146 u52 52) u116 116),Z1397,Z1397⟩,Z2327,Z3503⟩,⟨⟨Z567,Z6154,Z567,Z567⟩,⟨(R u96 Z1599 96),Z7321,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2487 112),Z3870⟩,⟨⟨Z941,(R Z6494 u98 98),Z941,Z941⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7619 u52 52) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2839,Z4818⟩,⟨⟨Z1185,Z6680,Z1185,Z1185⟩,⟨Z2110,(R (R Z7782 u52 52) u116 116),Z2110,Z2110⟩,Z3151,Z5538⟩⟩,⟨⟨⟨Z356,Z5994,Z356,Z356⟩,⟨(R u32 Z1431 32),Z7180,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2361 48),Z3617⟩,⟨⟨(R u77 Z658 77),Z6242,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1643 96),(R Z7355 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2617 113),Z4172⟩,⟨⟨(R u82 Z1018 82),(R Z6534 u98 98),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1966,(R (R Z7667 u52 52) u116 116),Z1966,Z1966⟩,(R u113 Z2936 113),Z4971⟩,⟨⟨(R u32 Z1209 32),(R Z6841 u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2168,(R (R Z7822 u52 52) u116 116),Z2168,Z2168⟩,Z3211,Z5582⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z5649,Z141,Z141⟩,⟨(R u32 Z1221 32),Z6901,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2183 u98 98),(R (R Z7837 u52 52) u116 116),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3252⟩,⟨⟨Z379,Z6030,Z379,Z379⟩,⟨(R u96 Z1446 96),Z7187,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2376 112),Z3644⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z6258,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1648 96),(R Z7360 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2714 113),Z4288⟩,⟨⟨Z1044,(R Z6552 u98 98),Z1044,Z1044⟩,⟨Z1974,(R Z7689 u98 98),Z1974,Z1974⟩,Z2958,Z5058⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5730,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6992 u98 98),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2230,Z3328⟩,⟨⟨Z459,Z6082,Z459,Z459⟩,⟨(R u77 Z1509 77),Z7247,(R u77 Z1509 77),(R u77 Z1509 77)⟩,(R u112 Z2430 112),Z3756⟩,⟨⟨Z742,(R Z6410 u98 98),Z742,Z742⟩,⟨(R (R Z1734 u2 2) u33 33),Z7396,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2754,Z4628⟩,⟨⟨(R Z1116 u18 18),Z6602,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z2022,Z7727,Z2022,Z2022⟩,Z3041,Z5230⟩⟩,⟨⟨⟨Z287,Z5816,Z287,Z287⟩,⟨Z1356,(R Z7108 u98 98),Z1356,Z1356⟩,(R u112 Z2273 112),Z3434⟩,⟨⟨(R u9 Z524 9),(R Z6130 u98 98),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1556 96),(R (R Z7280 u52 52) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2475 112),Z3832⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6456 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1843 u52 52),(R (R Z7599 u52 52) u116 116),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2818,Z4767⟩,⟨⟨Z1145,Z6648,Z1145,Z1145⟩,⟨(R u112 Z2064 112),(R (R (R Z7755 u52 52) u98 98) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3104 u116 116),Z5473⟩⟩,⟨⟨⟨Z329,Z5859,Z329,Z329⟩,⟨Z1403,(R (R Z7158 u52 52) u116 116),Z1403,Z1403⟩,(R u77 Z2334 77),Z3519⟩,⟨⟨Z594,Z6170,Z594,Z594⟩,⟨(R u96 Z1604 96),Z7330,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2516 113),Z3878⟩,⟨⟨Z971,Z6506,Z971,Z971⟩,⟨Z1923,(R (R Z7637 u52 52) u116 116),Z1923,Z1923⟩,Z2869,Z4850⟩,⟨⟨Z1191,Z6712,Z1191,Z1191⟩,⟨(R Z2134 u73 73),Z7800,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3156,Z5558⟩⟩⟩,⟨⟨⟨⟨Z184,Z5679,Z184,Z184⟩,⟨(R u96 Z1236 96),(R (R Z6911 u52 52) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2187 u98 98),Z7843,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3261⟩,⟨⟨Z391,Z6040,Z391,Z391⟩,⟨(R u96 Z1456 96),(R (R Z7221 u52 52) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2386 112),Z3658⟩,⟨⟨Z671,Z6266,Z671,Z671⟩,⟨(R u96 Z1652 96),(R (R Z7377 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2724 113),Z4392⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6576,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1989,(R Z7695 u98 98),Z1989,Z1989⟩,(R Z2993 u114 114),Z5107⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5742,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u82 Z1335 82),Z7017,(R u82 Z1335 82),(R u82 Z1335 82)⟩,Z2236,Z3337⟩,⟨⟨Z497,Z6090,Z497,Z497⟩,⟨Z1514,(R (R (R Z7251 u52 52) u98 98) u116 116),Z1514,Z1514⟩,(R u112 Z2434 112),Z3763⟩,⟨⟨Z749,Z6418,Z749,Z749⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7572 u52 52) u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2781 u114 114),Z4648⟩,⟨⟨(R u82 Z1126 82),Z6612,(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2027,(R (R (R Z7735 u52 52) u98 98) u116 116),Z2027,Z2027⟩,Z3046,Z5287⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5827,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1376,Z7124,Z1376,Z1376⟩,(R u112 Z2280 112),Z3454⟩,⟨⟨Z548,Z6138,Z548,Z548⟩,⟨(R u96 Z1560 96),Z7284,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2479 112),Z3859⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6470 u52 52) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1868 u98 98) u116 116),Z7608,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,Z2830,Z4779⟩,⟨⟨Z1164,(R (R Z6660 u52 52) u116 116),Z1164,Z1164⟩,⟨(R u112 Z2071 112),(R Z7760 u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3115,Z5508⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5871,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1407,Z7164,Z1407,Z1407⟩,(R u77 Z2339 77),Z3528⟩,⟨⟨Z612,Z6190,Z612,Z612⟩,⟨(R u96 Z1608 96),(R (R Z7347 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u50 (R u49 Z2528 49) 50),Z4020⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6514,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1934,(R Z7644 u98 98),Z1934,Z1934⟩,(R u113 Z2921 113),Z4878⟩,⟨⟨Z1195,Z6756,Z1195,Z1195⟩,⟨Z2145,(R (R Z7806 u52 52) u116 116),Z2145,Z2145⟩,Z3189,Z5564⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5694,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z6921,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2204,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z404,Z6058,Z404,Z404⟩,⟨(R u77 Z1498 77),(R (R Z7232 u52 52) u116 116),(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u112 Z2390 112),Z3668⟩,⟨⟨Z697,Z6284,Z697,Z697⟩,⟨(R u96 Z1656 96),(R (R Z7386 u52 52) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u50 Z2745 50),Z4512⟩,⟨⟨Z1077,Z6584,Z1077,Z1077⟩,⟨Z2004,(R (R Z7712 u52 52) u116 116),Z2004,Z2004⟩,(R Z2998 u114 114),Z5157⟩⟩,⟨⟨⟨Z261,Z5767,Z261,Z261⟩,⟨(R u82 Z1342 82),Z7048,(R u82 Z1342 82),(R u82 Z1342 82)⟩,Z2240,Z3380⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z6102,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1532 32),(R Z7255 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2457 48),Z3823⟩,⟨⟨(R u77 Z764 77),(R (R Z6428 u52 52) u116 116),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z1813 u67 67),(R (R Z7582 u52 52) u116 116),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z2786 u114 114),Z4720⟩,⟨⟨Z1131,Z6620,Z1131,Z1131⟩,⟨(R u48 Z2039 48),(R Z7744 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3075,Z5332⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5832,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1390,(R Z7133 u98 98),Z1390,Z1390⟩,Z2295,Z3467⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6148 u52 52) u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1577 32),Z7289,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2483 112),Z3863⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z6486,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1873,Z7615,Z1873,Z1873⟩,Z2836,Z4812⟩,⟨⟨Z1178,(R (R Z6668 u52 52) u116 116),Z1178,Z1178⟩,⟨Z2079,(R Z7765 u98 98),Z2079,Z2079⟩,Z3141,Z5529⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5966,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z7176,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2350 48),Z3613⟩,⟨⟨(R u77 Z646 77),Z6206,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1633 32),Z7352,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2614 113),Z4100⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z6524,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1958,(R Z7648 u98 98),Z1958,Z1958⟩,(R u113 Z2930 113),Z4912⟩,⟨⟨Z1199,(R (R Z6773 u52 52) u116 116),Z1199,Z1199⟩,⟨Z2162,(R (R Z7819 u52 52) u116 116),Z2162,Z2162⟩,Z3207,Z5577⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5707,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1287,(R (R Z6976 u52 52) u116 116),Z1287,Z1287⟩,Z2219,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6066,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u77 Z1504 77),(R (R Z7242 u52 52) u116 116),(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u48 Z2410 48),Z3704⟩,⟨⟨(R u77 Z705 77),Z6402,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7390,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2749,Z4568⟩,⟨⟨(R Z1093 u81 81),Z6594,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2015,(R (R Z7720 u52 52) u116 116),Z2015,Z2015⟩,Z3009,Z5192⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5792,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1349,(R (R Z7062 u52 52) u116 116),Z1349,Z1349⟩,(R u48 Z2254 48),Z3392⟩,⟨⟨Z512,Z6120,Z512,Z512⟩,⟨(R u96 Z1546 96),Z7267,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2471 48),Z3828⟩,⟨⟨Z775,Z6440,Z775,Z775⟩,⟨Z1818,(R Z7593 u98 98),Z1818,Z1818⟩,Z2797,Z4751⟩,⟨⟨(R u82 Z1138 82),Z6636,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u48 Z2048 48),(R Z7749 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3082,Z5422⟩⟩,⟨⟨⟨Z310,Z5849,Z310,Z310⟩,⟨Z1398,Z7149,Z1398,Z1398⟩,(R u77 Z2328 77),Z3505⟩,⟨⟨Z588,Z6156,Z588,Z588⟩,⟨(R u96 Z1600 96),(R Z7322 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2511 113),Z3874⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6496 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1899,(R (R Z7620 u52 52) u116 116),Z1899,Z1899⟩,Z2840,Z4821⟩,⟨⟨Z1186,Z6684,Z1186,Z1186⟩,⟨Z2112,(R (R Z7783 u52 52) u116 116),Z2112,Z2112⟩,Z3152,Z5541⟩⟩,⟨⟨⟨Z357,(R (R Z6006 u52 52) u116 116),Z357,Z357⟩,⟨(R u32 Z1432 32),(R (R Z7182 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2362 48),Z3620⟩,⟨⟨(R u77 Z659 77),Z6244,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1644 96),(R (R (R Z7356 u52 52) u98 98) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2626 u116 116),Z4200⟩,⟨⟨(R u82 Z1027 82),(R Z6538 u98 98),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1970,Z7668,Z1970,Z1970⟩,(R u113 Z2937 113),Z4978⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z6842 u52 52) u98 98) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2169,Z7823,Z2169,Z2169⟩,Z3222,Z5583⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5652,Z158,Z158⟩,⟨(R u96 Z1229 96),Z6904,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2184 u98 98),(R (R Z7838 u52 52) u116 116),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3255⟩,⟨⟨Z380,Z6032,Z380,Z380⟩,⟨(R u96 Z1450 96),Z7216,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2377 112),Z3645⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6260,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1649 96),(R Z7361 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2718 113),Z4344⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z6570,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1975 u98 98),(R Z7690 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2959,Z5064⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5731,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6994 u98 98),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2231,Z3331⟩,⟨⟨(R u9 Z460 9),Z6084,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1510,(R Z7248 u98 98),Z1510,Z1510⟩,(R u112 Z2431 112),Z3758⟩,⟨⟨(R Z745 u13 13),(R Z6412 u98 98),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1765,Z7567,Z1765,Z1765⟩,Z2770,Z4632⟩,⟨⟨(R Z1121 u18 18),Z6604,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2024,Z7728,Z2024,Z2024⟩,Z3042,Z5231⟩⟩,⟨⟨⟨Z288,Z5823,Z288,Z288⟩,⟨Z1360,(R Z7118 u98 98),Z1360,Z1360⟩,(R u112 Z2274 112),Z3436⟩,⟨⟨(R u9 Z525 9),(R Z6132 u98 98),(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1557 96),(R (R Z7281 u52 52) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2476 112),Z3853⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6458,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),Z7601,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z2823,Z4769⟩,⟨⟨Z1148,Z6652,Z1148,Z1148⟩,⟨(R u112 Z2065 112),(R (R (R Z7756 u52 52) u98 98) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3105,Z5484⟩⟩,⟨⟨⟨Z335,Z5862,Z335,Z335⟩,⟨Z1404,(R (R Z7159 u52 52) u116 116),Z1404,Z1404⟩,Z2335,Z3521⟩,⟨⟨Z595,Z6182,Z595,Z595⟩,⟨(R u96 Z1605 96),(R Z7333 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2518 113),Z3880⟩,⟨⟨Z980,Z6508,Z980,Z980⟩,⟨Z1924,Z7638,Z1924,Z1924⟩,Z2870,Z4852⟩,⟨⟨Z1192,(R (R Z6725 u52 52) u116 116),Z1192,Z1192⟩,⟨(R Z2135 u73 73),(R (R Z7803 u52 52) u116 116),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3157,Z5560⟩⟩⟩,⟨⟨⟨⟨Z185,Z5681,Z185,Z185⟩,⟨(R u96 Z1238 96),Z6912,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2188 u98 98),Z7847,(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3262⟩,⟨⟨Z392,Z6050,Z392,Z392⟩,⟨(R u96 Z1457 96),Z7223,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2387 112),Z3661⟩,⟨⟨Z689,Z6268,Z689,Z689⟩,⟨(R u96 Z1653 96),(R (R Z7383 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2725 113),Z4396⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6578 u52 52) u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1990,(R Z7696 u98 98),Z1990,Z1990⟩,(R Z2994 u114 114),Z5114⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5749,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1336,(R (R Z7024 u52 52) u116 116),Z1336,Z1336⟩,Z2237,Z3339⟩,⟨⟨Z498,Z6092,Z498,Z498⟩,⟨Z1519,(R Z7252 u98 98),Z1519,Z1519⟩,(R u112 Z2435 112),Z3820⟩,⟨⟨(R u77 Z761 77),Z6420,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1799,(R Z7578 u98 98),Z1799,Z1799⟩,(R Z2782 u114 114),Z4652⟩,⟨⟨(R u82 Z1127 82),Z6614,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z2028,(R Z7741 u98 98),Z2028,Z2028⟩,Z3047,Z5291⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5828,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1380,Z7125,Z1380,Z1380⟩,(R u112 Z2281 112),Z3455⟩,⟨⟨Z557,Z6140,Z557,Z557⟩,⟨(R u96 Z1561 96),Z7285,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2480 112),Z3860⟩,⟨⟨(R u82 Z920 82),(R (R Z6472 u52 52) u116 116),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1869 u116 116),(R (R Z7612 u52 52) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2832,Z4798⟩,⟨⟨Z1167,(R (R Z6662 u52 52) u116 116),Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R Z7761 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3121,Z5520⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5872,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1408,Z7167,Z1408,Z1408⟩,(R u77 Z2340 77),Z3531⟩,⟨⟨Z614,(R Z6194 u98 98),Z614,Z614⟩,⟨Z1624,Z7348,Z1624,Z1624⟩,(R u50 (R u49 Z2530 49) 50),Z4028⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6516,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1943,(R Z7645 u98 98),Z1943,Z1943⟩,(R u113 Z2924 113),Z4882⟩,⟨⟨Z1196,(R (R Z6758 u52 52) u116 116),Z1196,Z1196⟩,⟨Z2146,(R (R Z7807 u52 52) u116 116),Z2146,Z2146⟩,Z3192,Z5565⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5697,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),(R (R Z6926 u52 52) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2205,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z405,Z6060,Z405,Z405⟩,⟨Z1499,Z7233,Z1499,Z1499⟩,(R u48 Z2402 48),Z3670⟩,⟨⟨(R u77 Z702 77),Z6286,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u96 Z1657 96),(R (R Z7387 u52 52) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u50 Z2746 50),Z4528⟩,⟨⟨Z1078,Z6586,Z1078,Z1078⟩,⟨Z2007,Z7715,Z2007,Z2007⟩,Z2999,Z5171⟩⟩,⟨⟨⟨Z262,Z5778,Z262,Z262⟩,⟨Z1343,Z7049,Z1343,Z1343⟩,Z2241,Z3384⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6106,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1533 32),(R Z7256 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2461 48),Z3824⟩,⟨⟨(R u77 Z765 77),Z6432,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z1814 u67 67),Z7584,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2787,Z4732⟩,⟨⟨(R u82 Z1133 82),Z6622,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u48 Z2044 48),(R Z7745 u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3077 u52 52),Z5362⟩⟩,⟨⟨⟨Z300,Z5833,Z300,Z300⟩,⟨Z1394,(R Z7134 u98 98),Z1394,Z1394⟩,Z2312,Z3500⟩,⟨⟨(R Z563 u67 67),Z6150,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1578 32),Z7290,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2484 112),Z3866⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z6488,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7616,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2837,Z4816⟩,⟨⟨Z1180,(R (R Z6672 u52 52) u116 116),Z1180,Z1180⟩,⟨Z2083,(R (R Z7770 u52 52) u116 116),Z2083,Z2083⟩,Z3145,Z5531⟩⟩,⟨⟨⟨Z353,Z5982,Z353,Z353⟩,⟨(R u32 Z1426 32),Z7177,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2351 48),Z3615⟩,⟨⟨(R u77 Z652 77),(R (R Z6212 u52 52) u116 116),(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1636 32),(R Z7353 u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2615 113),Z4152⟩,⟨⟨(R u82 Z1016 82),Z6528,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1959,(R Z7649 u98 98),Z1959,Z1959⟩,(R u113 Z2933 113),Z4923⟩,⟨⟨Z1200,(R Z6829 u98 98),Z1200,Z1200⟩,⟨Z2165,(R (R Z7820 u52 52) u116 116),Z2165,Z2165⟩,Z3208,Z5580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5724,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1293,(R Z6982 u98 98),Z1293,Z1293⟩,Z2223,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z6072,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1505,Z7243,Z1505,Z1505⟩,(R u48 Z2411 48),Z3708⟩,⟨⟨(R u77 Z706 77),Z6404,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7391,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2750,Z4576⟩,⟨⟨(R Z1094 u81 81),Z6596,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z2016,(R (R Z7722 u52 52) u116 116),Z2016,Z2016⟩,Z3018,Z5213⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5794,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u82 Z1350 82),(R Z7097 u98 98),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u48 Z2259 48),Z3393⟩,⟨⟨(R u9 Z513 9),Z6122,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1547 96),(R (R Z7272 u52 52) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2472 112),Z3829⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6444,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,(R Z7594 u98 98),Z1819,Z1819⟩,Z2807,Z4754⟩,⟨⟨(R u82 Z1139 82),Z6638,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2050 48),(R Z7750 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3100 u116 116),Z5423⟩⟩,⟨⟨⟨Z320,Z5852,Z320,Z320⟩,⟨Z1400,(R (R Z7152 u52 52) u116 116),Z1400,Z1400⟩,(R u77 Z2330 77),Z3506⟩,⟨⟨Z590,Z6158,Z590,Z590⟩,⟨(R u96 Z1601 96),Z7323,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2512 113),Z3875⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6498,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1919,(R (R Z7621 u52 52) u116 116),Z1919,Z1919⟩,Z2864,Z4822⟩,⟨⟨Z1187,Z6688,Z1187,Z1187⟩,⟨Z2121,(R (R Z7784 u52 52) u116 116),Z2121,Z2121⟩,Z3153,Z5543⟩⟩,⟨⟨⟨Z359,(R (R Z6008 u52 52) u116 116),Z359,Z359⟩,⟨(R u96 Z1440 96),Z7183,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2363 48),Z3632⟩,⟨⟨(R u77 Z660 77),Z6246,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1645 96),(R Z7357 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2708 113),Z4216⟩,⟨⟨(R u82 Z1029 82),(R Z6542 u98 98),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1971 u98 98),(R (R Z7673 u52 52) u116 116),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u113 Z2939 113),Z5001⟩,⟨⟨(R u32 Z1216 32),Z6864,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2172,Z7824,Z2172,Z2172⟩,Z3234,Z5585⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21139 ok21139)
