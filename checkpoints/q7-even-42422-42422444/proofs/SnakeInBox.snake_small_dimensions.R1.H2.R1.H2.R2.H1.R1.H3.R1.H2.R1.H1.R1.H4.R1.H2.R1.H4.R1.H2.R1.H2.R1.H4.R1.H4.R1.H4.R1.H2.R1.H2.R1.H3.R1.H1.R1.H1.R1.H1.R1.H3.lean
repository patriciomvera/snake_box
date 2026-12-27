import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s11968 : Store4 := (node (node (node (node (node (lf 1188989886728896521) (lf 6241869909) (lf 107756703334408) (lf 1071972167417741362)) (node (lf 128104984289445) (lf 16846282987) (lf 409614) (lf 128104984289445)) (node (lf 12684992669) (lf 2105593) (lf 134148203626516) (lf 12684992669)) (node (lf 131405666967755) (lf 3309923) (lf 11006263332) (lf 131405666967755))) (node (node (lf 417813) (lf 6375989279) (lf 738667307118788620) (lf 1126034055449444402)) (node (lf 61026049810471) (lf 7852679251) (lf 13556596750) (lf 61026049810471)) (node (lf 9445588753034933305504) (lf 3522841) (lf 130849266253844) (lf 9445588753034933305504)) (node (lf 119861130461395) (lf 3219847) (lf 127550328553514) (lf 119861130461395))) (node (node (lf 119859250970779) (lf 942187) (lf 1125976880844259340) (lf 9224480053213180903534)) (node (lf 7717969971) (lf 66528440148023) (lf 90162772344852) (lf 7717969971)) (node (lf 57729796874311) (lf 3244331) (lf 15570108436) (lf 57729796874311)) (node (lf 990910679573217476) (lf 1318962) (lf 1098989367538040874) (lf 990910679573217476))) (node (node (lf 160531650773029) (lf 1908841) (lf 84667093172238) (lf 160531650773029)) (node (lf 12416622745) (lf 2056315) (lf 4697964564) (lf 12416622745)) (node (lf 128657491869899) (lf 3162443) (lf 1044919782925025306) (lf 128657491869899)) (node (lf 14564368585) (lf 111055640625160) (lf 111055641034802) (lf 14564368585)))) (node (node (node (lf 112160656195725) (lf 14832853205) (lf 127550328553480) (lf 15570108466)) (node (lf 1342130966160048171) (lf 62129856929871) (lf 137447141163022) (lf 1342130966160048171)) (node (lf 4228309023) (lf 3350935) (lf 909834881834975252) (lf 4228309023)) (node (lf 130856783577295) (lf 3342697) (lf 111055640870950) (lf 130856783577295))) (node (node (lf 679987) (lf 14967038159) (lf 1098955282677137420) (lf 137452107808836)) (node (lf 15973466287) (lf 7986896947) (lf 1108000964973576206) (lf 15973466287)) (node (lf 178126521466949) (lf 3178789) (lf 945866977925742612) (lf 178126521466949)) (node (lf 1744981) (lf 7600842268271616311320) (lf 135247849472042) (lf 1744981))) (node (node (lf 10551960982613844549658) (lf 1925351) (lf 3355607054) (lf 10551960982613844549658)) (node (lf 64324987412517) (lf 1144050661371723990) (lf 2818883604) (lf 64324987412517)) (node (lf 128107668906181) (lf 3391803) (lf 16509747220) (lf 128107668906181)) (node (lf 12618104422856315822162) (lf 1342291976) (lf 16778215466) (lf 12618104422856315822162))) (node (node (lf 125355869667493) (lf 1621361843598065704) (lf 107756703268878) (lf 125355869667493)) (node (lf 67623924949019) (lf 1153060609606779068) (lf 344084) (lf 67623924949019)) (node (lf 114912724082829) (lf 3342667) (lf 1125984577425653786) (lf 114912724082829)) (node (lf 104576584825608357357961242) (lf 134148203380744) (lf 130849266253874) (lf 104576584825608357357961242)))) (node (node (node (lf 1215997190170869775) (lf 14832803997) (lf 135247849472008) (lf 1126027458379579442)) (node (lf 24741897609229) (lf 9372026984762366017742) (lf 1071964470836232206) (lf 24741897609229)) (node (lf 17114325151) (lf 3178761) (lf 1071964470836232212) (lf 17114325151)) (node (lf 14027448525) (lf 3457393) (lf 137447141163046) (lf 14027448525))) (node (node (lf 10330573028833030774804) (lf 17114587295) (lf 9002749775282748817420) (lf 9224471026222716846154)) (node (lf 11879686313) (lf 2007157) (lf 84665214124052) (lf 11879686313)) (node (lf 125358554284229) (lf 3326245) (lf 1098989367538040852) (lf 125358554284229)) (node (lf 64327135043605) (lf 111059332055054) (lf 1071964470836232234) (lf 64327135043605))) (node (node (lf 270361) (lf 15638241445) (lf 115454224007182) (lf 270361)) (node (lf 134702859460773) (lf 1144050110474928310) (lf 111055640772628) (lf 134702859460773)) (node (lf 1486246157188956235) (lf 3195205) (lf 1126034055449444372) (lf 1486246157188956235)) (node (lf 14967038163) (lf 111055640576008) (lf 909834881834975282) (lf 14967038163))) (node (node (lf 161631833489447) (lf 9150634525732254580904) (lf 344078) (lf 161631833489447)) (node (lf 4094124077) (lf 140204578889967) (lf 137447141097492) (lf 4094124077)) (node (lf 114912724033677) (lf 3318163) (lf 130852219371546) (lf 114912724033677)) (node (lf 138003676356819) (lf 1125984577425457160) (lf 945866977925742642) (lf 138003676356819)))) (node (node (node (lf 82209907429036952849072140) (lf 6376087639) (lf 1099009158747635720) (lf 1099009158747635762)) (node (lf 96768634421388) (lf 1153054011731607728) (lf 135247849635854) (lf 96768634421388)) (node (lf 1564833) (lf 3244303) (lf 111055641034772) (lf 1564833)) (node (lf 16174948553) (lf 3211639) (lf 107756703334442) (lf 16174948553))) (node (node (lf 6107389979) (lf 1827033) (lf 945832893065084940) (lf 137453047332946)) (node (lf 16174686377) (lf 1135043461982748884) (lf 909811792090447892) (lf 16174686377)) (node (lf 179226167328839) (lf 3260711) (lf 1071972167417741332) (lf 179226167328839)) (node (lf 121510330785989) (lf 1056788) (lf 130849266253866) (lf 121510330785989))) (node (node (lf 1319065) (lf 16040927463) (lf 134148203380750) (lf 1319065)) (node (lf 65424633258023) (lf 136905775554793) (lf 135247849373716) (lf 65424633258023)) (node (lf 1053962173398221003) (lf 3211591) (lf 1125984577425588250) (lf 1053962173398221003)) (node (lf 8120901657) (lf 2818736136) (lf 1071964470836232242) (lf 8120901657))) (node (node (lf 57727112241189) (lf 7449960491) (lf 4698030094) (lf 57727112241189)) (node (lf 16980091067) (lf 1056895) (lf 115454224252948) (lf 16980091067)) (node (lf 61028197556295) (lf 3514795) (lf 9224480007033692536858) (lf 61028197556295)) (node (lf 138003407855819) (lf 4697964552) (lf 1107996566926999602) (lf 138003407855819))))) (node (node (node (node (lf 1188989886728962057) (lf 6241869901) (lf 4698030088) (lf 1098993765584617522)) (node (lf 128105521160357) (lf 16040943819) (lf 130849266089998) (lf 128105521160357)) (node (lf 16980091053) (lf 2105585) (lf 135247849472020) (lf 16980091053)) (node (lf 131406606491851) (lf 3342691) (lf 111061680865316) (lf 131406606491851))) (node (node (lf 679957) (lf 14967070935) (lf 76969169551372) (lf 1126035154961088562)) (node (lf 61026049810447) (lf 7852679219) (lf 1098989367538040846) (lf 61026049810447)) (node (lf 1613893) (lf 3408159) (lf 134148203790356) (lf 1613893)) (node (lf 14363033811) (lf 3416479) (lf 409642) (lf 14363033811))) (node (node (lf 990895282853224602) (lf 23757471850) (lf 84664140333070) (lf 9224480056511715786868)) (node (lf 7718002739) (lf 69826975031351) (lf 90163309215764) (lf 7718002739)) (node (lf 57729259986953) (lf 3309867) (lf 1071984262045827092) (lf 57729259986953)) (node (lf 1098999269854716114) (lf 2105394) (lf 14093533226) (lf 1098999269854716114))) (node (node (lf 160532187643941) (lf 66527500509225) (lf 1107970178647539726) (lf 160532187643941)) (node (lf 16711622837) (lf 69827377979499) (lf 111055640805396) (lf 16711622837)) (node (lf 1679437) (lf 3195211) (lf 10335174682) (lf 1679437)) (node (lf 16711885013) (lf 115454224007176) (lf 115454224416818) (lf 16711885013)))) (node (node (node (lf 112161729937549) (lf 14832853197) (lf 409608) (lf 1071984262045827122)) (node (lf 1342130966965354539) (lf 13503521126143666798638) (lf 909834881834975246) (lf 1342130966965354539)) (node (lf 8523341879) (lf 3482023) (lf 945863679390810132) (lf 8523341879)) (node (lf 130856783569098) (lf 3211631) (lf 409638) (lf 130856783569098))) (node (node (lf 1946361877) (lf 17114587351) (lf 1125976880844013580) (lf 1126035154961088582)) (node (lf 3288703017) (lf 8255332435) (lf 1126015363751493646) (lf 3288703017)) (node (lf 117111747322053) (lf 3195173) (lf 1044946171204288532) (lf 117111747322053)) (node (lf 64327135158341) (lf 7600842270470639566876) (lf 137447141163050) (lf 64327135158341))) (node (node (lf 14966579355) (lf 15705358564) (lf 107756703088654) (lf 14966579355)) (node (lf 64324987412501) (lf 1144050661371723958) (lf 3355754516) (lf 64324987412501)) (node (lf 127557846040777) (lf 3350935) (lf 16778215444) (lf 127557846040777)) (node (lf 135804250415315) (lf 84664140283912) (lf 1126034055449444394) (lf 135804250415315))) (node (node (lf 125356406538405) (lf 9150666052579048063176) (lf 4697964558) (lf 125356406538405)) (node (lf 67623924883483) (lf 1153060609204125884) (lf 130849266024468) (lf 67623924883483)) (node (lf 121509793849541) (lf 3391829) (lf 115459056353306) (lf 121509793849541)) (node (lf 121510733439179) (lf 135247849226248) (lf 134148203790386) (lf 121510733439179)))) (node (node (node (lf 1216014783430656015) (lf 16980353229) (lf 137447141163016) (lf 15972810802)) (node (lf 33538124898317) (lf 9372022478413690945710) (lf 1107993268392067086) (lf 33538124898317)) (node (lf 96718788214909369626001440) (lf 3293449) (lf 1098986069003108372) (lf 96718788214909369626001440)) (node (lf 14027448521) (lf 3506545) (lf 14093533222) (lf 14027448521))) (node (node (lf 118759605141657) (lf 9371950412022486253726) (lf 76969169731596) (lf 9224480033421971603530)) (node (lf 11879686289) (lf 13724936103172250681396) (lf 84665750994964) (lf 11879686289)) (node (lf 125358554316997) (lf 3162407) (lf 1107996566926999572) (lf 125358554316997)) (node (lf 102762089264516544363790356) (lf 88521021014036) (lf 1107993268392067114) (lf 102762089264516544363790356))) (node (node (lf 270353) (lf 16443547845) (lf 127550328307726) (lf 270353)) (node (lf 134153036562613) (lf 2039929) (lf 311316) (lf 134153036562613)) (node (lf 1486246157188972619) (lf 3293509) (lf 1126035154961088532) (lf 1486246157188972619)) (node (lf 16577650899) (lf 130849265795080) (lf 945863679390810162) (lf 16577650899))) (node (node (lf 161631833538599) (lf 1925227) (lf 130849266024462) (lf 161631833538599)) (node (lf 12685107381) (lf 140204578889919) (lf 107756703334420) (lf 12685107381)) (node (lf 121509793800333) (lf 3408225) (lf 137449289236506) (lf 121509793800333)) (node (lf 122610245066907) (lf 3355754504) (lf 13556596786) (lf 122610245066907)))) (node (node (node (lf 96767761850508) (lf 6376087583) (lf 1108019656671526920) (lf 1108016358136594482)) (node (lf 103365905588364) (lf 1153054011328954544) (lf 137447141326862) (lf 103365905588364)) (node (lf 1548465) (lf 3293455) (lf 115454224416788) (lf 1548465)) (node (lf 14027399313) (lf 3252619) (lf 4698030122) (lf 14027399313))) (node (node (lf 102265185861787) (lf 1827025) (lf 9395650572) (lf 9224471030620763357266)) (node (lf 3691421747) (lf 1135043461982748852) (lf 10334978068) (lf 3691421747)) (node (lf 1646665) (lf 3309863) (lf 1098993765584617492) (lf 1646665)) (node (lf 134704470319301) (lf 2105364) (lf 135247849635882) (lf 134704470319301))) (node (node (lf 1319057) (lf 16577798375) (lf 135247849226254) (lf 1319057)) (node (lf 16577454263) (lf 136905775554745) (lf 137447141064724) (lf 16577454263)) (node (lf 119860593524939) (lf 3227975) (lf 882790193923768346) (lf 119860593524939)) (node (lf 14564384981) (lf 3355607048) (lf 1098986069003108402) (lf 14564384981))) (node (node (lf 31338833174537) (lf 8255266891) (lf 111055640870926) (lf 31338833174537)) (node (lf 12685058221) (lf 1056881) (lf 127550328553492) (lf 12685058221)) (node (lf 43435743043599) (lf 3162467) (lf 90162772361252) (lf 43435743043599)) (node (lf 120410684874907) (lf 115454224187400) (lf 1126010965704917042) (lf 120410684874907))))) (node (node (node (node (lf 1155085) (lf 6241820749) (lf 111055640870920) (lf 1108000964973576242)) (node (lf 127555698294953) (lf 16846250187) (lf 134148203626510) (lf 127555698294953)) (node (lf 16980091037) (lf 3219847) (lf 137447141163028) (lf 16980091037)) (node (lf 122059751022794) (lf 3178857) (lf 344102) (lf 122059751022794))) (node (node (lf 417819) (lf 14967070927) (lf 882782497342128140) (lf 9076743947946906239044)) (node (lf 61026049777679) (lf 8255365235) (lf 1107996566926999566) (lf 61026049777679)) (node (lf 178125984563269) (lf 3490079) (lf 135247849635860) (lf 178125984563269)) (node (lf 14631469267) (lf 3506559) (lf 130849266090026) (lf 14631469267))) (node (node (lf 990895282853224588) (lf 1892581) (lf 2550300686) (lf 990895282853224588)) (node (lf 11289920815357227335731) (lf 13798732086666477846614) (lf 90164651393044) (lf 11289920815357227335731)) (node (lf 57729259970569) (lf 3326251) (lf 15972810772) (lf 57729259970569)) (node (lf 1761367) (lf 76967156219912) (lf 15972810794) (lf 1761367))) (node (node (lf 160532187676709) (lf 1621361844068098088) (lf 3355754510) (lf 160532187676709)) (node (lf 32439015923739) (lf 1144052860663447770) (lf 115454224187412) (lf 32439015923739)) (node (lf 42336231399437) (lf 3244363) (lf 1098962979258777626) (lf 42336231399437)) (node (lf 14564368537) (lf 127550328307720) (lf 127550328717362) (lf 14564368537)))) (node (node (node (lf 112161730035853) (lf 14832804045) (lf 130849266089992) (lf 1099005860212703282)) (node (lf 1342130966965370923) (lf 13503584176538449985582) (lf 945863679390810126) (lf 1342130966965370923)) (node (lf 12819325111) (lf 3514795) (lf 1044942872669356052) (lf 12819325111)) (node (lf 7583965257) (lf 3244399) (lf 134148203626534) (lf 7583965257))) (node (node (lf 46732801155093) (lf 14967038111) (lf 693631311784656908) (lf 137452510462026)) (node (lf 7583703057) (lf 8255332403) (lf 1126034055449444366) (lf 7583703057)) (node (lf 116561924391109) (lf 3260709) (lf 13556596756) (lf 116561924391109)) (node (lf 46734814781461) (lf 7600842279266732589100) (lf 107756837699626) (lf 46734814781461))) (node (node (lf 122608365592731) (lf 16443580645) (lf 4697784334) (lf 122608365592731)) (node (lf 64324987297813) (lf 1144050661371592886) (lf 107756703236116) (lf 64324987297813)) (node (lf 1663051) (lf 3506497) (lf 1099009158747635732) (lf 1663051)) (node (lf 14564384979) (lf 3355557896) (lf 1126035154961088554) (lf 14564384979))) (node (node (lf 125356406571173) (lf 9150666052579048063144) (lf 111055640805390) (lf 125356406571173)) (node (lf 94905178124558541550665754) (lf 69827243729007) (lf 134148203560980) (lf 94905178124558541550665754)) (node (lf 112713566560397) (lf 3539287) (lf 127553684439066) (lf 112713566560397)) (node (lf 138003542139091) (lf 137447140917256) (lf 135247849635890) (lf 138003542139091)))) (node (node (node (lf 1216014783430770703) (lf 14832738461) (lf 134148203790344) (lf 16375513138)) (node (lf 97318390243469) (lf 1974385) (lf 111055641034766) (lf 97318390243469)) (node (lf 1564857) (lf 3326217) (lf 1107993268392067092) (lf 1564857)) (node (lf 14027432137) (lf 3178869) (lf 16778215462) (lf 14027432137))) (node (node (lf 3959676955) (lf 106390194915959185433296928) (lf 76970511974412) (lf 9224416987425234813010)) (node (lf 16174686381) (lf 13724918087124272185396) (lf 882790193923571732) (lf 16174686381)) (node (lf 179225630408775) (lf 3211559) (lf 1126010965704917012) (lf 179225630408775)) (node (lf 119311307530437) (lf 115459526115348) (lf 1126007667169984554) (lf 119311307530437))) (node (node (lf 1319071) (lf 16443547813) (lf 163854) (lf 1319071)) (node (lf 1499191) (lf 66528440393833) (lf 130849265991700) (lf 1499191)) (node (lf 129207314784459) (lf 3342661) (lf 84665751126042) (lf 129207314784459)) (node (lf 5973401685) (lf 84664140333064) (lf 1044942872669356082) (lf 5973401685))) (node (node (lf 1384489) (lf 8255299691) (lf 134148203560974) (lf 1384489)) (node (lf 12685107373) (lf 9445881521099733975230) (lf 4698030100) (lf 12685107373)) (node (lf 990906280989720716) (lf 3473761) (lf 9076897047244492931098) (lf 990906280989720716)) (node (lf 138003676356811) (lf 3355787272) (lf 1071967769371164722) (lf 138003676356811)))) (node (node (node (lf 114361021759633) (lf 6376054863) (lf 76969169502220) (lf 1126030756914511922)) (node (lf 103365704188044) (lf 7986913395) (lf 945866977925742606) (lf 103365704188044)) (node (lf 1548449) (lf 3326223) (lf 127550328717332) (lf 1548449)) (node (lf 1728595) (lf 3277175) (lf 111055640870954) (lf 1728595))) (node (node (lf 119857371906203) (lf 1777873) (lf 1098955282677383180) (lf 9224480037820018114642)) (node (lf 7717953587) (lf 1117027413064843444) (lf 1107970178647539732) (lf 7717953587)) (node (lf 57729259987013) (lf 3326247) (lf 1108000964973576212) (lf 57729259987013)) (node (lf 134704738771141) (lf 111055640870945) (lf 137447141326890) (lf 134704738771141))) (node (node (lf 1351717) (lf 16577847527) (lf 137447140917262) (lf 1351717)) (node (lf 16711622839) (lf 136905641238745) (lf 3355787284) (lf 16711622839)) (node (lf 128656686547147) (lf 3293511) (lf 84667093368858) (lf 128656686547147)) (node (lf 14564384969) (lf 107756703088648) (lf 1107993268392067122) (lf 14564384969))) (node (node (lf 57727112241161) (lf 8255266859) (lf 115454224252942) (lf 57727112241161)) (node (lf 12685058205) (lf 2105599) (lf 409620) (lf 12685058205)) (node (lf 61028197556239) (lf 3195235) (lf 90163309264932) (lf 61028197556239)) (node (lf 138003407855771) (lf 130849266024456) (lf 1044950569250865202) (lf 138003407855771))))) (node (node (node (node (lf 94568470151309) (lf 8389369941) (lf 115454224252936) (lf 1126015363751493682)) (node (lf 10994736881380318609451) (lf 1957999) (lf 135247849472014) (lf 10994736881380318609451)) (node (lf 4228341791) (lf 3318163) (lf 107756837699604) (lf 4228341791)) (node (lf 130855844045002) (lf 3211625) (lf 107756703334438) (lf 130855844045002))) (node (node (lf 679963) (lf 17114587355) (lf 909804095509004300) (lf 130855037943876)) (node (lf 15973351599) (lf 7986896979) (lf 14093533198) (lf 15973351599)) (node (lf 178126521434181) (lf 3522847) (lf 137447141326868) (lf 178126521434181)) (node (lf 14631485651) (lf 7600842263873569800208) (lf 134148203626538) (lf 14631485651))) (node (node (lf 1302559) (lf 1925349) (lf 2818736142) (lf 1302559)) (node (lf 29140480991253) (lf 13798705064518622036022) (lf 11006148628) (lf 29140480991253)) (node (lf 128107132035269) (lf 3326259) (lf 16375513108) (lf 128107132035269)) (node (lf 65426781003847) (lf 76969169485832) (lf 16509747242) (lf 65426781003847))) (node (node (lf 99517413531813) (lf 1621357445551554600) (lf 3355787278) (lf 99517413531813)) (node (lf 67623924949035) (lf 1144052309766652090) (lf 127550328487956) (lf 67623924949035)) (node (lf 114912724082885) (lf 3293515) (lf 1107970178647736346) (lf 114912724082885)) (node (lf 1794139) (lf 163848) (lf 573490) (lf 1794139)))) (node (node (node (lf 43433863553039) (lf 16980353237) (lf 134148203626504) (lf 1108013059601662002)) (node (lf 1417261) (lf 140203773452495) (lf 1044942872669356046) (lf 1417261)) (node (lf 17114325175) (lf 3547567) (lf 13153894420) (lf 17114325175)) (node (lf 7583965201) (lf 3285391) (lf 135247849472038) (lf 7583965201))) (node (node (lf 117659959279768) (lf 17114587343) (lf 738667308058443788) (lf 9076897073632771997770)) (node (lf 16174686383) (lf 7718199347) (lf 1126035154961088526) (lf 16174686383)) (node (lf 125358017413317) (lf 3309861) (lf 1071967769371164692) (lf 125358017413317)) (node (lf 64327135158293) (lf 111055640731662) (lf 13153894442) (lf 64327135158293))) (node (node (lf 270367) (lf 15638241477) (lf 111055640625166) (lf 270367)) (node (lf 134702591025317) (lf 1117028512710705334) (lf 4697931796) (lf 134702591025317)) (node (lf 1486246156383649867) (lf 3178821) (lf 1108019656671526932) (lf 1486246156383649867)) (node (lf 135804653068499) (lf 4697735176) (lf 107756837699634) (lf 135804653068499))) (node (node (lf 161631296618535) (lf 8855486620552901755048) (lf 115454224187406) (lf 161631296618535)) (node (lf 137451705696443) (lf 115457138711704186097745982) (lf 135247849406484) (lf 137451705696443)) (node (lf 121509793849485) (lf 3539291) (lf 9224416956638909235226) (lf 121509793849485)) (node (lf 122610245066955) (lf 84665750994952) (lf 137447141326898) (lf 122610245066955)))) (node (node (node (lf 9346855575561) (lf 16980353181) (lf 1098989367538040840) (lf 16778215474)) (node (lf 103915460010125) (lf 13577380161132323012656) (lf 130849266253838) (lf 103915460010125)) (node (lf 1564849) (lf 3211535) (lf 1126007667169984532) (lf 1564849)) (node (lf 14027432081) (lf 3277173) (lf 1126035154961088550) (lf 14027432081))) (node (node (lf 6107160603) (lf 1827037) (lf 909804095509250060) (lf 130855977467986)) (node (lf 11879653521) (lf 136905641074869) (lf 84667093172244) (lf 11879653521)) (node (lf 179226167279687) (lf 3227943) (lf 14093533204) (lf 179226167279687)) (node (lf 134704738771155) (lf 270356) (lf 573482) (lf 134704738771155))) (node (node (lf 1319069) (lf 15369543845) (lf 130849265844238) (lf 1319069)) (node (lf 31339772796967) (lf 66528306077785) (lf 134148203528212) (lf 31339772796967)) (node (lf 129207314800843) (lf 3162439) (lf 10335109146) (lf 129207314800843)) (node (lf 5973385289) (lf 2550300680) (lf 13153894450) (lf 5973385289))) (node (node (lf 22542605918217) (lf 7449960523) (lf 107756703334414) (lf 22542605918217)) (node (lf 12685107357) (lf 9445881521099197104318) (lf 111055640870932) (lf 12685107357)) (node (lf 1695823) (lf 3490145) (lf 9224470999834437779482) (lf 1695823)) (node (lf 122610245001371) (lf 107756703268872) (lf 1098989367538040882) (lf 122610245001371)))) (node (node (node (lf 221205) (lf 8523604047) (lf 693631310173995020) (lf 1108019656671526962)) (node (lf 25841409253391) (lf 8255348851) (lf 1044946171204288526) (lf 25841409253391)) (node (lf 1515697) (lf 3490065) (lf 573460) (lf 1515697)) (node (lf 50033618231379) (lf 3187075) (lf 115454224252970) (lf 50033618231379))) (node (node (lf 119859250954395) (lf 9445732885817342951584) (lf 1107962482066341900) (lf 137454926381166)) (node (lf 3959873587) (lf 2023543) (lf 1125984577425457172) (lf 3959873587)) (node (lf 40136939708425) (lf 3195179) (lf 1126015363751493652) (lf 40136939708425)) (node (lf 134705007206597) (lf 111059332055090) (lf 13556596778) (lf 134705007206597))) (node (node (lf 29140078370853) (lf 135255904026855) (lf 84665750994958) (lf 29140078370853)) (node (lf 12416622761) (lf 9445854496202495295672) (lf 107756703268884) (lf 12416622761)) (node (lf 128657491853515) (lf 3342663) (lf 909811792090644506) (lf 128657491853515)) (node (lf 16711885015) (lf 4697784328) (lf 1126007667169984562) (lf 16711885015))) (node (node (lf 57727112224777) (lf 7181262891) (lf 127550328553486) (lf 57727112224777)) (node (lf 16980091061) (lf 2105597) (lf 130849266090004) (lf 16980091061)) (node (lf 61028197523471) (lf 3228003) (lf 11006197796) (lf 61028197523471)) (node (lf 138003407790235) (lf 134148203560968) (lf 14093533234) (lf 138003407790235))))))
set_option maxRecDepth 524288 in
private def p11968 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6f40df823e8d83057c0c881608d4b07ec0d3415b82da056a07cc28501f102ce0c880b3034e1b040d24687836a1a1a334c28302c117d612d838485230bc4148432f827e01dc197409d849a0b64138402d8cb60ca4093802d00c5026604c811b013917a60bf866885f309dc3524097812a025c090429384ae01aa100c20102fb0a4c0be817f0bc10a4e2fa817b0bd10806241847902f211ea057c293015e0802112c25705f2057c09781e1044a08240c9823e832b088c0ca46cb842a0112364c2110089037e03680df00d11b1e2f2813f0ba91b1609f812483bb07e40d3419583ba0652361c1b1024d00ee077803a8d331a6419946c183b608a6114823e8d7f097417882c88d7b07e40af42c18c8e0d6409b82c100e1040608080428c0b0a0412c86048777074c0d1438980fa09a41c48070841707e40d240b3841608340d24009801a0024059801c870f0eec1c341ed877607b20cac3bb03290c3e1dd830e847f0eec11f41218776048235dc163051b05dc0ae4187830e0a3235cc1fd00791ade03e806e8d6b039c32946b384760a940c346b18cda19aa357c1fb02bd0f0e0b6815c87770eec01083c2868b039c04642eb84fe0baa030c07900c20d140374389867a0e22175c2eb029d0b1616a82c48d5b09e404446ab86ba04d2163c29d058d1aa618681268d2304f4348435386a604d2348c69102691a9e080809a84cb0b54132426f827609ba0e3c1c702711a960bc814e8367027c0d946a3838a1a860d481a28d3f07140d481a08d1707f40d3411f8236047c06942b385aa0aca32cc0890c9f023c32c806883671a2c034808f03650e76014837f804613d205ac0b500b10bbe1bf824306ca0d741774339873a0ce2261c0df0109020e04180cf0c9d0bae261836885cf06a40d240f985ce0b9407c82ea85df05ec17781348d3b07440d3404f8436013a349c1fd034907c60e2869283db07b40f8823e8d3706e40d2469986520e9234bc1bb03450dde0bc83768cc30d7409b464d805218f601184f28c0b093412545bf86360d0a261c30901110e9603b806087230e441d1c17902710c9601480230995044e19281128743079c0a9439f813e01ca1cbc029072b008c211438f872204da1c3c24f0d0e04bc0ed820d047d0e16127824a870301f419a4379827a04da11cc09f0111014611c805086eb050c09b4371804613fa1a6c2d505690d2e0bd8661029d0d2612b806c832f065c00e434782e604ca185c0290046130a03fc07f00c103d607a809a847308e41d242f984ae04ca177c14f0276058c097423582f604e20f4c297061608d2027c04f03d1014617c82ee8033014c00c403180a200c214bc2fb052d0c961bc8324862b0d2c1a3431386960c52181c37106250c061d1834885ff0e3c1cb42fd87420e1a176c39f07290a661cf838484870e04121423586ea08d2089c34d022508ee1768275051901260278048820b09d411d405b85fe041200dc05b0035007602d801c8087015c021405986060a62019c05900650bae17f82ea85bf0c0416f42f785fa0bda17ac2fd05e90ba617f82e8871b09ec13e85be847709e42e4418b831608ec31182af0c7908ee15582ad0c09062e15382a9054a181a0c3c2430c9a0e32054c18b0476061a053c0a7022e02a232bc13506b20caa1bdc37b04850c1e183815303ce195c0d3469584ee199232bc1c50cad1a4e0f381a68cbf197c0a9436b86d604d2348c35302490c761a5831c8cff19fc039431b86e20c6a163c2d5058d1a3e03e80708d1b07ec0b0439d871e0e72345c0750669194632886768d1304e41ac833e8ce705ec1c9439b87360e32333c64706a104a618681288cab19b4038438b87420e2a1c9c67300e50e0e1c1824286fb0df41214327827a0492043c0d901ce01cc3248086820b04141744195832a082c11f404580ae0112187c1dd0452064c11f41e9809207a41878326863f0e4c1bc831e86df093412d824a861f0c3c1b7439987420e62327c25500d50e4632a824286ef090c333814e865f0494197806086170c2c1c84373826e0dae09383538cb60d5a1a7c34500e10cbe197832186e20d4a188c30f06410c36121834f073e0dea148c25d052105460b28150853701bc000833304330e7c18841c383c2070a100c30305350756104820b026506ce121864f0111067e100821903aa067c11a81b306e60e8c1b54239861a0ddc11a418584720612343c24f02611a1613f84e8866b090c19a806e8d07005418c835a8d030974125467f802a0cdc18cc39b063119f6178825d05a119ee140824a8cf3095412546718ce204d21aec37106b919de04f808c868b0ca4199430986120d12331c27f02a6198c046467580e60cf6184833c8ce70cf409c830906bd0c5e1d083168ce30d741b8833a8ccb1994121436587360d92198c309066119be0b681328cdb090c19ac33507420df2335c0a500e519a609e813486530e7c19446678c9a0d92332c38106ce054a0a8c15106c20492331c34306cf0dc41b3430786ce090c18383808c8b028418286448cc304e432fc35906c519760a8812906c30d8432dc39f069d196603a806e860b0cfc182833500dd195e12181390cab0df41acc3a106b1194e121864f01190d061cd834086ff0dfc12146518486193e1a0864d87360dfa325c0730c930cfc323c3a10669191605082790119) (ReplayFast.packedGroup 6 0x4ae14283b5025607d40af422d834a068c0f581cb047d03de0fd816d02ce05ac0da823f007a08b4352403d808200f407b86ca8a77028435643b981b21a3a03fc1430cae01fa1dbc0c1017a0a321a7c07901770df41bd8647065202ec038431b8636004a029c13d06760d742f4805286670ab435a40c7818e008401284ba860f0aa41518574817702ec03140c780421ba403780c70a590816102824285db0ab41518630822b05ec18340c78dd20edc17681d30d1612d4063811500420ccc2a882a3069d0cce25a86e9018e0084156827b06650ede25a86e9018e0084154834f8d0a0cce1218205027e0f9a176c0210a910ad615682a30c85046606c8118851b0d3c03142638352069c0f3865c840b0d74190813703b307143508126833f00a4151853a824b0d7419081350d760492029c33b06660d741818321053204d409b800100060494093826904ce08740ec820500a505061be832706b20a32063c6e900de031c353406f83f601bc0d340c780421b6412b86ed098e008408a84b50d0a151c1db83b9018e0a8c22a817b06f6090c332832905da0d740318135046a0504131819f05691b66010850e8cc30084014850a896b008428f43118042009425a42df83a6149208ac24d0042150401080250976008412981150a1d091e12181430cc10456374802104a60c440e281150d2601bc010851f0a5a152c15686d8822b06a428782df0a3d01be12381fb0229003e037800f00010c4618886e980421a1e0148536862300840128311034606a40d382530562008401282ad09761ba428781fb0a5a1a1c28f431189761a2c2a54209834e045610481a48067045401942f784820d2a17ac2f70e020bd2018c31100611b8e0e781a68d9b0a0c044c16d044901ce039864901111b260c9823e8d8f100409e84028d7b1b1c35cc143028a173a00cc09f0142006225fc021097d033606684228d63008c2cf40c78d62031c37146b189fa03242a346a7804214b21b0c13f02f60d82269c4d30042162a077c03d01ee03ba13ac2750d6119f633e840f019a0f6a33ec0c9018e0fa231dc147025d0e1e0dd803a8263093c0978171070d00ee0d1803b0261082601d8208816700ec05943c1807618ea0b4c03b02d10ed601d86cc812f00ec04b4225807608921c3c03b070d07b601d81ec861f00ec187423f807608fa090c03b02410e2612b8068842f058c10b42e580ee018a08ec2590cf500ee01d83c080ab015433b403b85ca00ec01480210769022613f808882330b541c4405784720156324839e8077015402b811d02321ae401d4061813e018233ac17f02710ece04f806e85cb00941d940858162021216fc13d06e5092605886a681fb074c345404581fa0112114c0fd0d910826104822884330384017402d843201dc016800281bb1afc18f867d01ba093c16f40b3849202cc0af422983b608a20cac28105c904c60988133032a0692335c021099119060b6812e85f7027c05285a482df028433a816e80a70bec02940f38c8203ca31dc2850d790b1614e82c4851709343354199855e18ea0aec28302b902d60cc80b484df0a2c13746e181b20e7a137c3590c8e04d4137806e84e30a1437740b9850a1b8202cc27101720162380c2830d0119ae16c82b8852b02dc00e426f80ea09ba145c295051518fe06c866a8b9309f413c863e871b18b41c685c88c5b09f413f862c81d303a42e446ff850a058232cc0a10cb11bf616c82c885770b640368103857a040c15d464185520ab432046fb8b520a942d5448989120a7c2424213842605d237cc28504951bde28282a50a05154e15482ad0aa51bd624382a509111bce2b386f1854a15a2079c61b054a1872069c0f301a51bbe0ff815e8ddb093c2a046eb81ba0b7a32fc17b0cbe08d2374c547049a1502373c5810dcb095c2eb46e3819a1852193c32706f510a60638428864f196c193463b85460ab431d46e183fe05821a9c13f06a518d62fe82ad0c690a360b1828d0269189e2d782790c4d1b1630982790b450d4e1a986c48dbf0abc15385dc8dbb04fc09a44ab88fa0ab425546db85560abc2444291827e1b0a10ac2790b85065e09f836a815f091c12282f1015e0a42003c00700160854021400d800e065c00644a1861a083a238c47109411b6613d82b682df09e41c1416982d205ba080c101001508a60b086c104510b9617882e48daf008422746d38da611640638484841b04fc0934209841208340af415384fe054a1b0c12706c2054a238c27f08e10ce619c82c68303113c13f844682bb06040b4815c8dab04fc1b946d38192033422446bd83f20b04059c0b302c11a1e13d813d0d51022e073808a85a70b4c167439b804611220b7c16f047d0d360fc82c102de03e20f4c27f0365014e02981e8810f09f40434225844a0572159c29d056502b614e834c803302b400c431f85021a02136c25b04d90a4614082908293052434342c1850a1af20a7c27f029d038e0f180e2842f095c097405b842e016a14bc2c104d1083e0a281268207040c10782e8831f05fc05283928033063c00c831f052d0cde1cd8336844f089c17b438584b20e12359c2750d651b4632380bf00e51b3e0e981a6852f02b414b41e9815a063c0f443b380420eca1c7c1bb034909b612682d904d90ade09e838e81c303840f2803281c7038c15b82de8d9b)) (q (ReplayFast.packedGroup 6 0xd3a028c3af0762127424f81fd0d1601e41c781c50da6128c02881d3094905be0248015006a0bf4014802102de114434581d308b505be0138203009200540148021006a0bf4132829b0552009c227827f049e05bc0f5429b88da11c4127846f05361a2c08e82a3038a0e44239429b88de0a6c23a42d581b20ce4370429b83761a4a140c02109c1080e00a8027006a0bf402482030dae09941408029091a1a2c0e2829b0552074c249429b84fe0a6c1a7848e853709fc12180c706ba04741d184908503099401a82fd002a012401484a70d161a4c0e281a906e604fc137c0210791099600a81db0093080c01380150d4e005401a82e10092005413f8265004200d417e86e905be1a2a101c015017f0084274404982f6012413f809f018202fc32940158902009c01a82fd0be60b1400a85e680cb19f4032401582f60b842ff85a30d16027c13f81c5046a197c1a5839306b6080c18c8014809f0e6c23e4015809e005211bc37f0bc507fe2f8802309ed07ae08e845683b700842264035803e00d41a441bd8042111a0c2c5a704d20b542d440dd853a17b2057c29d0bb500e608e84ea806b0094013803903d605ec01a81da8073007c27a403785020c7c0de80dd030a02ba01ac09f00720c5c00a8035006e198a01cc27f067e0d8c01c867682a70a041c2409d84b60272052c17f014a09ba01cc03902a5071e150843c832b050c03e829a804f0f0401381918bfe008429b418980fe167a0bac2790ae204742b6407f8042139201ec3230ab9009e01e8027073a09c40b6864d017205dc138816300520d4c2054047813e03a201ec30b072e008c014839d050a011c01380b904e207fc0bb803d0bea168c048836b08fe01fc1e6403d8b4600f4240415f812201dc34c83b2808f008c014839d0716009c224804704e207fc05c8177007b027c01e404784e202e40c881ff050a05d40af8237032a062201ec03d0a06011c34181c68717008c01484dc86d7018427d4365827e0492021c0090086007200cc01900010d260128448868f007c27d433582fe1a2429d422b82fe02941d640f9845603e2199c01f07b50cb60ee820b038a06a436a400f80ee1b7409f800e8657009400f844886470094187c01f09f90c3601281da860f028413c833485a30a9c15785ec85870084228406181220182146c1790d2908ee09e82d084471bcc11182ad0af102f605e80c10519061e052823a805b04fc36e802d06ad05be050817902de090c0c3835d05860e8a132c2a901b20992027c109009d0bfe09f82d085fb158c17ac0210975018e03183070acd0bc61ac86dc85d305e41d181f183e2054a171c17b0db90b4609a836b06b606a41b283a1034906f61298680834706f40d142c98ade0ab42b042b985920ae42bb42c9853e0a8c2b442bd87e20ab41f742b9855a159214ac559055a1552137c38b04dd08c601083d4818b08c42aa405f80be0312111c2a90de1018e154829d0ac90146031832b065a0ca41ac82fd07320bfc028420f861a0a420dbc1b70abd078e10786670d6d06de01084b8829f06dc0a741bd84ba0bc435f81e30379084e0bc80a101d1057e0af86c10425077e11181de84c7008426040ef81de0102116c0e7045908c601084b0845b0ab414a421b812210ea02fc05f0ca907be2af81eb803e13da0edc01f09b903ae00f850481d3050c33886b681cb03ac07280e90aad039607380e50ae503ae2d1861701d6158a0dec2c90dd60b420b5c253037a19ba0a7c22d03de069207fc1eb0d3503ee15e82b901fe0ba204dc11f01f6026a06fc23105e9034e1a480df01a503d60ed8574816302c407a414b861e1902096c23f025604b4127814a825b06e4096412b83720d1a065c0f10372032c364812e820f094c09540f182d60f0a076c3bb03a6098a039c17f0d55012613f809f00e60e7c02a867f01e20cec083836702a6053c10d82030092013c191802901d902ce0fd80b282e70abc0b942cf8c7209f42e1421f83de087a163c0270ad6007c29b4027804600a401384b2858b008c27e42b58b3211dc04f858684cf01f413342b387ea0f3404f83f28563027c35b427781a204820c3c277030d0a5e0d4837283b30d7c0ec429584fa1942144c27d01b2039c02a426b8d2e0e3c0e281e70cbd0886110804884cb19b41cf40af84a6093c057823d01b9072e0db81cb0341089e2df801282e70a841558620825b05cc096405980b209aa10fc1eb047d043e16c81f5059e043c1134207828601f417e829682370ac408d41d784fa0cca0c6c6b90d8d042e15482b4815b09e432c4051853a0b1c05682d504ca0acc1628269031a081c08581d702720dec144821f05c601420cdc19b0529077e0ef823e8363009420f41af8a22028426f411b835606bc0d885d2819b007c28140c9819210a4066842e8087046c0214159898e00842c040cb850a07e40ac40c98852032c0648420828304f40a04305813e0c1411c443183ee056a10bc13b042d10b621182c1803e10b20b0c2c1050a07e40b1816102ee1a421c3c253070d06ae27c8501035613ca214c431085210f20f6c23f03da1a721e1c167047d064e09e86c282570a141e186410cde064c095428d80f20a322bac1b9047d0f661fa837980420f6215ec2450579076609e81d906f10c0606c818e830b08f40c240ed860203b20fac25b0df9) (ReplayFast.packedGroup 6 0xeb40fd8231003e141414f82a50a02140c38083bb03a606b408781a90142078c27d423183f60ae411187010776074c0d6810f035202840f182c88303090415680550042117205fc241012602fc26e8181073e16720c0c13f0302007c14a418183f60eb205fc2ad0709014e029834500a602fc03c8181078208c4202827f02ca0c9c204811d06ee1032118c021004a0f841ea827f02ca1a2c0e2834b0791060602983d8829303641b34053817e01e40a4805307820aec0c34053830e09e413f832d004214bc08e852b00a606020a4c0bf00f2168c09f8149018902fe05f840b00420f9a0d8c021036102fe11880bf0c5a061c03c4395821e069a1a2c3c500420f1a173c02107d908c605f82e700f2102c11881fb00420fb436783c905120faa173c0bf00f210a4173827d068a0e5400f8568868b09f417383448853010c03c4421803e155205fc0bf0b45010e021824282df00a40b7441f82f60bfa056c309067a02b4233440f804a19540d980d908c50b9e13982e6859b177c2ed829f06e9038e0e983bb01c60b32017c1d1009600ba021c04306c9100e20181e30bc90ff62f5829f0bdd0fce207829f082507660ec86b6853b0fcc14e8619023a18321f9c61b023a183a1cfc16501d90b4616885e2835706ac2fe4179810a05e435541c7838e10e2153c2a70c350c062cc85b108d20c042d942b182f603a20d1c1d30345014e03e805305610d9e04f867285d302141ae836705d10e460b2847a86eb0ad420083810ba90d3e04b8068863b00a410a430b84f20be605080bc85db128c0d985c085a70b4c23d42a18c2a0a842ff4089850a022210bc25702f202141ae8367026a085c17c42d3857606cc2ce423385761b343624137826e04d40e2817704650a4e01281b308c109b618582ad0546172a133c02505e109761be8359022a04dc23f8143079905ce176817284a7119c177859c849706cc23c4249859e06ca11ec1b3090102b60568482816301b41498249016200fa110c25d00fa050c1ba8269038a0b4a0f2c029059d042612b810883bf095c0f4410980da0a4c04780750609016611e805881571a142964035869e00d2049c3910df500ce1368488802307940194001802e027c189831d067a0c24000801300220e7c11c80ab00f6042404982208223027c13340fb84a606ec1c7824b022203fc07d81df0d2d04660a1811883b30cf40ec427b84f6045211dc17b04750fc614e811485fb0bf427141d986aa076216ec2dd0afd0f0e2d7827d0c510cae195845e872b141413e84dc868f0d1c2b0437384fe04520dcc373090d03e61ca8438819706e40fc81dd01f2032a15dc2bb0be50bc62ab827d0ae50b9e17382f10d19073e0e7860082e717dc14f85fa82e305cc0b842a7854e18020c4c1890b450ede20382a70821093e156855081eb093c07a435180421152178c17705e10b9e0fd82e704190bc6178835083d700a40f5418984fa185a0b4c5df03121752080c20b02d20772021c273030d0026021810100110ece0bf86dc8463009411843b1855e0aa4254415b84a606ec337414b83f601bc352869b0296056a1d7c63d0ba501fe014807e87470e8c09b83fd027e16c21d6c1a702d206921d0c18708150e4615482ad0b990d4e010854a833304fc0a4c68b02d21a4a096c149025903ae1b583530bf1033611180eb054a0332082c10503310d4e1b582ad0c65031601280c4819b03342b343378db2175a16ec27f0b05085610a8636853713a413c8544852f0a6c1c8859c839f0abc155861c833317242e24059849a01620b8c1990c0e0a7c30140f5807606d407a81a703e604b4098c1710c7503d60e780f50261049609f812484e3005c18d420583f61b3a0c3c13f0409044e31f8337030d024e049811282d3071414b41478dc605a205cc0b904e205dc0b1835281eb051c07a405985ba01621cec1fb071d087e09d8640830f05fc0c3415d82ee056a0a7c28302ba08240a7821e873304f41cc82b6873719dc32483b2824b049412143998d461aa21cbc0230a09015606180c100a90e4e36f86250552174a175c16505d50e4613f827d0bf50e1601084f086ff0aa414e85a686e70a742424371803e06da01ac0350bf10dae15282a90bf50d8e2c4802109a10d3e154829d0bed0d260fd8208868b009425f427581b209d21a1c3390de9021619d8343015901ae035808500d90926035824900d90ce615482ad095d0c8e30c829f0c390c5e308829f0c190c2e2d3829f0b5509b615682a30959042e085826c85fb09ec27842c588ca008422240af815e177215dc27f0b450a6e13f827b0b5509b6136829f053a188a136c61f054a1882122c617053e18520b3c2a9055a165a069c25701a5032e0da80ca821f096c087411b8246046a07dc24501f504460b3813281bf044406f426784fa0d1200ac05d0029099612882ba828b09942d0401980fa051435b801904cd099601084e6835b0bf400f84fe83570a9c30740b584b2092a04ec09d016a09b208dc1ab023606b4301420386e218020c8c6d507e902ee1db80ba80f301e40c841eb80420f8a0dec0790bfd062630285d882df008c1ed40bd86fa1b44329407980520b12028c38b031101260248529004217c2024c023005213da01ac2a30c5d005600a8027006a0bf4101804904ca05bc01481bd00a209fc0108453017a))) (q (q (ReplayFast.packedGroup 6 0x7c07e81b68007000c374801a806307a4015c0290585006e00181bc8023008c23e4005827a05e2001c003000a031c128825704fe102c35e801b03de13cc2e783730021006e2f3830f04ae006c0cc85628037156c07e80ae800b094412b827f018e091420586bd03de0b32001c0310006008400d802104fe00140f483c9030e112a002c2a30a8d000e0188005000200f401580030037148c15180fe8007006c0ef827f038e067401d81b50256000c0f6813108a5006e15182a9003500ae1f482a3005500f60108031800a00c427e840b0bce09fc174803d03d2004201ec03d0c260a1c18f829c807b084c01e831f0c2500f60578199003e018a018c0050002102c01881e9030211e2018c03d042e00c414e831f0c1603d40d64031842e03e42418201008d00160028021016a00be0f48454800b13f413f8005048a07a420585e70023090c190847705221852002c031000a00040ef847f026204b419581d1009607cc0d080ef00820434008802e80630014000810b062e03d400cc01f0571001613f8001000a02c401884fd016a07a41c1824306f60c4c19e835d05320f241c083b90d1e00640d780d50a0e088428a4031833a09fc27e80b5036207a41e482310007090c1ae8143048e000c10e813480070e0c19e807b06f60a640a1807d04d20c4c12382d7023207241b68031000502d6151824e81630084058827f0bd617bc14f824a816309fc11e83f3006602ae04f82b0807b00f406e85ea815309f42a5409b848605041b283e480bb05540ea812f038604ca022c29f04f500fe14180b4803714c42a78217063e153200bc31f0a71004e01080aa8003004c20580c70026000400d82af054602fc00b83f707f60e1c1ff401785520a8c00b81eb070e02c420b84150836085c18f84188037004c1bc803f0026000400d809b070e02c4015c021005500fe00983790002004c00b801b00420e1c022802b87c2077c1e4401b802607aa00bc02107b9004e000805d007e004c00080cb0bae005c02884dd070e007c136837f0aaa03f42d440178002004c06585d70482035c0698387007602c407c8101013e04240be80a70152047c11480e10752006c1d583a70056005c211410188f2040423d40f9870e09041438153063e0a7403e81b902120c1408f808f09860e22069c04f01f2005c11b804f013e06540698153063e06aa06bc0cb002600042eb8165070e0912069c203010a05fc18d40cb8196004c15182af0482000401080d300aa01fc27640d3804211441c384588197004c15680010042026c28b40138026000402e803f818e1b9a01cc1b3009d004e06b803f0072032c00980b10379004e01c803f01ae034c028859d09ba10cc2cd801f0aaa07f434584670d9e071400b817b046a0d5c1ad82990632004c17d811d0b4201f40a1818481a7032c01c803f01a6063c169818184fe077c0c0832b023a1a2c0e2825c831f178413f824a8303077c080c217090500f607e803c81a707fc0ef804e819700e400085d6807300fc06b8001013600e437480b18196082a01cc00101ae00fc04d8029004200940588051018a111c27084ed03fa1a2c36781c509de036408c818f0072139a058c1c7016214642278529036e089c345831f023a071429982d50a5502c605880d301fe077c1138119023a114a07fc1e90899034e0ef845a81630afc18f81e30a360b7c34584b68137008408084de807f035c0008181008a175c04d805109ba00fc210409b831206f401f832b0212026c1c4807501ca0e6a022c00102a20114028803f018901161a8804504ce06ca022c00102a20d440148249007f03fc0fd80b101360114069803e84631134116852682a30084014831109be142c0a88516830300040c08231052e1664129859a8463008426f84e109c60bf41778446830300040c085d705a6077c2404181800200840c0823104b208b4227425983be1152118c45d03be14d2113c1e30a5e109c22780a1010a05fc13841e3842e077c22b41c78a6206c60ef84588303008428484250a0e145c225809f0222005c0bd822681af06041c3807880f7035c03d80708303000419b415183f61b3c22582890a29052614182590cf1040601080290622141c28581fd07821a2c367844b0a1207140a4851480ff01fc010838709bd000600081e3036200041288255030204040a88423086a071c0cc82c082a3048c35e82410542179c1d6832d03ce05442f94101830206c4000812304a21af412a81bd03de0aec08085e683df090c0c383210bd61b0c27a41b1800206c40f1c0c7081506c6000825104aa06040c4824502461af4354811b030e179a0c0c0c70001059608785fe824f11041558438821f0aac1cb4001800212d42f340ed83a60e52029c0230bfd000600083450002014c03c810f01da0f6409383db080a059400f83ef0d16071417b83cc824f090402a826e81db090405f8413080a0a940b280ed0821043e1e080bf08260f6c1528411003e081415e40bf855a0b9a000c05300f2000405f8199085a06640d840bf88760ab4010842a800304fc029824100f200040cc832d017e0eb40f3815103dd02fe12082a90042009425e839f036d000609f8053048201e405f810f03020eb40f3815101d613dc1df83bd003e0eec0d4812706aa000423d418184820ab40108553073e14d2087c13f0302) (ReplayFast.packedGroup 6 0xa9c0428365076d00760018255031600e2009c00d046d004600182550071003600283c1001a002c001800904aa00d400881b303b5004601a82f9000e000c002814904aa06cc02183d2801b00141e0800b0006002412a800d0bda17bc23c82a503650036001800504aa00340d98043079900360038003000a05240068255068602141ae8675076607140d383db03f60042006c00304aa03cc0d984828017002409180030002001c0098117000a0954380836f04b60174142826500ce003402d828b042200bc0e081e100b100260038003000a0004004804b011218143134009801201240278661000600040038013022e001412a810702da1b34098801d0016023c015803301b2015c24b8053093500ce315822d093100ae000800304aa00140b680070cde06fc0198013022e04c400e800b011e0ed4218822f03ee0134320813b026e0d6c1a082390055014e0508086809f000c00282550e02001c000805d06de0a1413280670012014c0a8404980060014000815b00120f040a840098002002411985d68013012411b83af000600040038013022e001412a816d0cde19040b58131037e002409d823f003a10c40058177011e04d41ad83410472013a029c16d0c82066c0054049800a0004001815b0bad01060038003000a00c60a4802f878203b2003c02f028a00bc028802f0092001c01882730006001400b80c48063001426e81890b3605843584007805e0144020802f000e024c028804906fa191c018802f00a60ee41fc8005056e071435280c480a7001c01785c68097041436683c2809300bc001807f0063168c017c02f006200842a04031805e00c402086e8808f01541d8404187820012018c031005e07940038031031600bc01ec00304aa011a018c0050002000c0ad802f000e095401e8105006200d401281b30082103c03e83ca808307ec35281a5038a06a415b84a1079d00f600280010006056c017800704aa0a0c00b8267006200d40a08292806b015419c4031800a0544017c609005e001c0c6803509fa0104018803d0315010600180350d8a001c12a81b306fa121c1e6820708f100c6003825f0006095400286f9005e175c0798011014200c201ec02f000a001c1688393076e02e41634035837a001414183c10006001400b802f04aa062401a837503660e6423c4035800e0332018c1fb075a06940d48034805f0014000800302b606f2003c005000609543808001005e001c27383e508a6150c28e817f010a0d741d98135043e1432003c003000a000401782550e020a6c27e8007050a02241e0803109d2143c03e84fd000a0a6c29b82af024a00f2003c02f09fa001c343403d860e1482018c3df07c60f74157809a805f008402980050782001e002800304aa000402080d1019e001c09083bb03a6036c07180df0431001e06780d104aa045c04a834f016e001c00581fb0396051a00bc0b30cf1004600f8222800b0014008852c800b00440318001002e001400180130a3e00bc274830b0a8a1a1c0018255023a152c22a804b022100be28f800304aa0abc15482ad0a6e15242a5811d00920ba42a24005802e018c008800304aa143c2a0851f000a00bc27440058006095415482ad0a92152c18f84e9000a151200bc03d00c600a400880170006095401884e4802f000c12a82af05520ab428d84e50a7a14fc10b801680c713f4008c021002217ca020c25500da0104035401180420042024c00304b60b6417980490596071406a805d00ea01c419d835d074616da02ec255013a01a2024c2f303e9004e0418255012e0d3c036808104ed00462f3801100de004c011801f009201442cc85550d261a2c0d481c5032101262ff826105c2000c12a811d05d206b4206819902d1004e001815300460e1c02440118bce01bc031801f00220fd402885990aaa1a4c23381a900250046011807300ba101c00880ab0bf9017613f805d0c12076404f8199065501ce2ea82b508020ac423b40638006008c1c385fd00a2013c0bd809f00c501be010806f0bcd012e184804a80df014c2d1829700060954240809f00960cf4184864f0471018e074840680bb102411d83cc809705ec1af836903e208d2024c59f042e1802020c2db020500f61c38002806b100c2e7401983f603dc0d0401382f6065a001c00309d200842d180038026031c27e801304a2000c3728053078201bc0c4801906f6196c00f855d0aca064c2b040138026147c001803d0002004c01a8041053602a401485370cf60d340fc828f0dfd0106020819f008f06cc0154041808206cc02183c880830f0405a4035807a00040098003006a0a6c366850e806b0104023837d03660d6401a844a80830104023c2a3016a02242894041804a06cc225814b088500f627e80138042004a01ac16d0c82089409d805d02ba04d2009c05300060f042f381890006004c01a803b8086102a01ac10b0037007c10282b8802700042eb8003011208cc36686410276006c00983fc806704c4004401b836602b41c14013864600cc03980848007000c27480210b46000e00180490076004c0018035018e006c00182ed0366122c22783d1041e125201dc01b00060aec20284f70bee17442f0820f02e606641b8401b8036000c009803504ae06cc36b403584820a8c02a84a28037000c0ff800309ee095c1698173006a)) (q (ReplayFast.packedGroup 5 0xa011c00b07e1007e00582fe803b002c05e401b801602ea00cc00b0251005e005808c8027163401084d68023002c1be400f80320734078400d8b22008426d400b801600040068027002a0b72006c38d04e6003c006830d06920bc2007c00d07160b3a006c27d0a960e3413e8273003e008c17883490c71002e2c2800b04fe0d8a005c58504fa0c942ca83c10b2500260008262800f060c0fb8668800b09f4002838301b2039c184831500be022a002c27d0007179c0038003000a00241be864704860c0c1ae800b02de008c00784488017101c007847c8013001c1d08005800600540b280050012000c00a8007001a00440668011029e002a008c1fb075a04fc205400d800e000c00a840b027e0eb40f3800d01d6107c1a1400d877606a42f983610901002e00a81ad001601dc072864480170ccc15e40058012000c00a8007001a004409380910026018411c833f0016062c002824d04b602940e740138db612aa008c0090006001c009800d00220054195806102be0fbc1a3801f000a03b437b40138006001c0068011012200540fd8209034e0a0c0e286cf01e60cd41a14011802a110421182a5087e0814160400d89fa0034048801102be0e441974011879a0acc202817b05d5003621b83c7083a05ec016400b8c6a0aac3084009800e003412183210016001c006803b001100360048003002a05c4085801b0a0a0a7c2804009801217ca005c11b041a102a004c009000e000c1bd832904860d7420582e30da60b92004c00b0005001e2eb85e700020564004800d09fa008c00f85ff0ac60e740a58006801b120400485f309fa008c08a85fe801312040008159001a00240008159002a002c07d839d02b60e3c14181ad043602640ab80a7045500360008159002a0594240800102b2005400581bb04d60dac1dd85f88017005412240098bfe0054087400787060cc40038091074a0192003c001078e03241724005849a00fa001c1590003001c00180010016001401482150c0a0b3a002c007000a000c000814907820412000c00900a200141e08003000a001c018800d0292002404980010b7616e42de827508d5000600180050012001c0188093001a0004004818706f1000600180050002001c018800d0292056c00485ad0b660c0423485b1022607140ee85b4801b001c0018005029200242cd84670b4a0bec0bf80410b521acc1e085aa8013001c0018009001600440068021015100460018005000e002c139826104aa052400b85c9004a05d2006c6050639002e3628605031100260058009001a011c01e4009801a00440028003000e0024005800d00260074302828504aa) (q (ReplayFast.packedGroup 3 0x3c266400b8026005c16280a306c60b1401084d507ae002c00684cc802f004c04f802102b2006c03b83c88027006400b801306f1005e00e80c30182192c00b4019802600841eb40138026008426480130042004400c8199099900661e0802706c5004e00f81588023075c1a940018002134a004c0090af5003e00883590d1a1abc0fd817702c604e434f8018801b0e1c00982c5004601140064007800e003a002c2a50009007600e800280130004004857c8047054c1c38013058a009c01180210346163a013c387058a0534009802309b2074c36784cb006e079c151828d09a9007e03b801a801705ec00f40038016) (ReplayFast.packedGroup 2 0x3c8005000600042c540058002168a001c0030003000401282f50042001c00484c5001614942678015000a149a005c0070042002436781fd089a133c04f801080130a04003c0070012002c00d8077000e0de2005c66b000f00840638013002e0b14051800b016607ec37c86cf02ce135414186af000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11968 : (runProg 5 (evenMask 217) (s11968,get4 s11968 0) p11968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h67 h74 h75 h85 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s11968 := ⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u48 Z2349 48),(R (R Z6829 u68 68) u89 89),(R Z7714 u89 89)⟩,⟨Z1028,(R u113 Z2718 113),(R (R (R (R Z7123 u54 54) u71 71) u89 89) u118 118),Z1028⟩,⟨(R u96 Z1559 96),(R u112 (R u96 Z3309 96) 112),(R (R Z7245 u74 74) u89 89),(R u96 Z1559 96)⟩,⟨Z2006,Z3773,(R (R (R Z7517 u54 54) u89 89) u118 118),Z2006⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R u48 Z2410 48),(R Z6903 u74 74),(R Z7731 u89 89)⟩,⟨Z1161,(R u49 Z2901 49),(R (R (R Z7147 u54 54) u71 71) u118 118),Z1161⟩,⟨(R u96 Z1658 96),Z3439,(R (R Z7261 u74 74) u99 99),(R u96 Z1658 96)⟩,⟨(R (R Z2130 u97 97) u121 121),Z3868,(R (R Z7637 u85 85) u89 89),(R (R Z2130 u97 97) u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u49 Z2499 49),(R Z6991 u89 89),Z7851⟩,⟨(R u9 Z1270 9),Z3009,(R (R Z7203 u74 74) u85 85),(R u9 Z1270 9)⟩,⟨Z1824,Z3521,(R (R (R Z7278 u54 54) u74 74) u118 118),Z1824⟩,⟨(R Z2184 u74 74),(R (R (R Z6514 u54 54) u89 89) u118 118),(R Z7664 u85 85),(R Z2184 u74 74)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2628,(R (R Z7073 u71 71) u99 99),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1451 96),Z3105,(R (R (R Z7229 u74 74) u85 85) u99 99),(R u96 Z1451 96)⟩,⟨(R (R Z1923 u69 69) u97 97),Z3661,(R Z7438 u89 89),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2279 112),(R (R Z6756 u68 68) u74 74),(R (R Z7697 u89 89) u99 99),(R u112 Z2279 112)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u112 Z2375 112),(R (R Z6833 u68 68) u89 89),(R (R (R Z7718 u54 54) u89 89) u118 118)⟩,⟨(R (R Z1065 u5 5) u17 17),Z2790,(R (R Z7127 u71 71) u89 89),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u32 Z1578 32),Z3328,(R Z7249 u74 74),(R u32 Z1578 32)⟩,⟨(R (R Z2028 u71 71) u99 99),Z3800,(R (R Z7580 u83 83) u89 89),(R (R Z2028 u71 71) u99 99)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R u112 Z2432 112),(R Z6914 u74 74),(R (R Z7762 u54 54) u118 118)⟩,⟨(R (R (R Z1200 u71 71) u83 83) u85 85),(R u49 Z2908 49),(R Z7156 u71 71),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3488,(R Z7265 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2136,Z4971,(R (R Z7641 u85 85) u89 89),Z2136⟩⟩,⟨⟨(R Z747 u11 11),(R u113 Z2511 113),(R (R (R Z7042 u71 71) u74 74) u89 89),(R Z747 u11 11)⟩,⟨Z1316,(R Z3046 u121 121),(R (R (R Z7215 u74 74) u83 83) u85 85),Z1316⟩,⟨Z1858,Z3591,(R (R (R Z7285 u54 54) u74 74) u118 118),Z1858⟩,⟨(R Z2212 u11 11),(R (R (R Z6731 u68 68) u71 71) u74 74),(R (R (R Z7681 u54 54) u85 85) u118 118),(R Z2212 u11 11)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z2652 u50 50) u51 51),(R (R Z7108 u71 71) u85 85),(R (R Z932 u66 66) u81 81)⟩,⟨Z1485,(R Z3208 u118 118),(R (R (R (R Z7233 u54 54) u74 74) u85 85) u118 118),Z1485⟩,⟨Z1954,Z3670,(R Z7443 u89 89),Z1954⟩,⟨Z2318,(R (R Z6761 u68 68) u74 74),(R (R Z7701 u89 89) u99 99),Z2318⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R u112 Z2387 112),(R (R Z6837 u68 68) u89 89),(R Z7722 u89 89)⟩,⟨Z1101,Z2834,(R Z7133 u71 71),Z1101⟩,⟨(R u96 Z1608 96),Z3351,(R Z7253 u74 74),(R u96 Z1608 96)⟩,⟨(R u112 Z2058 112),Z3829,(R (R Z7587 u83 83) u89 89),(R u112 Z2058 112)⟩⟩,⟨⟨(R Z588 u11 11),(R u112 Z2437 112),Z6956,Z7816⟩,⟨(R u96 Z1238 96),Z2946,(R (R Z7190 u74 74) u85 85),(R u96 Z1238 96)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3496,(R Z7269 u74 74),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2156,(R Z6139 u71 71),(R Z7648 u85 85),Z2156⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R u113 Z2552 113),(R (R Z7046 u71 71) u74 74),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1351,(R Z3051 u121 121),(R (R Z7219 u74 74) u83 83),Z1351⟩,⟨(R (R Z1896 u5 5) u33 33),Z3633,(R Z7291 u74 74),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u75 Z2228 75),(R (R Z6740 u68 68) u71 71),(R Z7689 u89 89),(R u75 Z2228 75)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2678,(R (R (R (R Z7113 u54 54) u71 71) u85 85) u118 118),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1521 32),Z3248,(R (R Z7237 u74 74) u85 85),(R u32 Z1521 32)⟩,⟨Z1963,Z3756,(R (R Z7479 u54 54) u118 118),Z1963⟩,⟨Z2333,(R Z6792 u68 68),(R Z7705 u89 89),Z2333⟩⟩⟩,⟨⟨⟨Z377,(R u48 Z2402 48),(R Z6878 u68 68),(R Z7727 u89 89)⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z2890 u118 118),(R (R Z7143 u71 71) u99 99),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u96 Z1646 96),Z3385,(R (R Z7257 u74 74) u99 99),(R u96 Z1646 96)⟩,⟨(R u112 Z2073 112),Z3852,(R (R Z7633 u85 85) u89 89),(R u112 Z2073 112)⟩⟩,⟨⟨(R u9 Z637 9),(R u112 Z2473 112),(R Z6985 u89 89),(R (R Z7826 u54 54) u118 118)⟩,⟨(R u96 Z1245 96),(R Z2993 u121 121),(R Z7194 u74 74),(R u96 Z1245 96)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3503,(R Z7274 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2167,(R (R (R Z6215 u54 54) u74 74) u118 118),(R (R Z7656 u85 85) u99 99),Z2167⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u113 Z2602 113),(R (R Z7050 u71 71) u74 74),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1375,Z3080,(R (R Z7225 u74 74) u83 83),Z1375⟩,⟨(R Z1918 u97 97),Z3644,(R Z7433 u85 85),(R Z1918 u97 97)⟩,⟨(R u48 Z2261 48),(R (R (R Z6752 u68 68) u74 74) u85 85),(R Z7693 u89 89),(R u48 Z2261 48)⟩⟩,⟨⟨Z993,(R u49 Z2694 49),(R (R (R Z7119 u71 71) u89 89) u99 99),Z993⟩,⟨(R u96 Z1549 96),(R u48 (R u32 Z3274 32) 48),(R (R Z7241 u74 74) u89 89),(R u96 Z1549 96)⟩,⟨Z1989,Z3763,Z7488,Z1989⟩,⟨Z2338,(R (R (R Z6820 u68 68) u85 85) u99 99),(R Z7710 u89 89),Z2338⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u48 Z2350 48),(R (R (R Z6830 u68 68) u89 89) u99 99),(R Z7715 u89 89)⟩,⟨Z1030,(R u113 Z2719 113),(R (R Z7124 u71 71) u89 89),Z1030⟩,⟨(R u96 Z1560 96),(R u112 (R u96 Z3310 96) 112),(R (R Z7246 u74 74) u89 89),(R u96 Z1560 96)⟩,⟨Z2017,Z3774,(R (R Z7541 u54 54) u118 118),Z2017⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R u112 Z2428 112),(R (R Z6906 u74 74) u89 89),(R Z7732 u89 89)⟩,⟨Z1164,(R u49 Z2902 49),(R Z7149 u71 71),Z1164⟩,⟨Z1712,Z3462,(R (R Z7262 u74 74) u99 99),Z1712⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z3875,(R (R (R (R Z7638 u54 54) u85 85) u89 89) u118 118),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩⟩,⟨⟨(R Z720 u74 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7038 u71 71) u74 74),Z7852⟩,⟨(R u9 Z1273 9),Z3018,(R (R Z7204 u74 74) u89 89),(R u9 Z1273 9)⟩,⟨Z1828,Z3524,(R Z7279 u74 74),Z1828⟩,⟨(R Z2185 u74 74),(R (R (R Z6516 u54 54) u89 89) u118 118),(R (R (R Z7668 u54 54) u85 85) u118 118),(R Z2185 u74 74)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2648,(R Z7080 u71 71),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1452 96),Z3107,(R (R Z7230 u74 74) u85 85),(R u96 Z1452 96)⟩,⟨Z1924,Z3663,(R (R (R Z7439 u54 54) u89 89) u118 118),Z1924⟩,⟨(R u112 Z2280 112),(R (R Z6757 u68 68) u74 74),(R (R Z7698 u89 89) u99 99),(R u112 Z2280 112)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u112 Z2376 112),(R (R (R (R Z6834 u54 54) u68 68) u89 89) u118 118),(R Z7719 u89 89)⟩,⟨(R (R Z1067 u5 5) u17 17),(R Z2810 u51 51),(R Z7129 u71 71),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u32 Z1579 32),Z3335,(R Z7250 u74 74),(R u32 Z1579 32)⟩,⟨(R (R Z2029 u71 71) u99 99),Z3820,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R (R Z2029 u71 71) u99 99)⟩⟩,⟨⟨(R u9 Z460 9),(R u112 Z2433 112),(R Z6916 u74 74),(R Z7796 u99 99)⟩,⟨(R u32 Z1212 32),(R u49 Z2910 49),(R Z7157 u71 71),(R u32 Z1212 32)⟩,⟨Z1749,Z3489,(R Z7266 u74 74),Z1749⟩,⟨Z2144,Z5107,(R (R Z7642 u85 85) u89 89),Z2144⟩⟩,⟨⟨(R u75 Z763 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z7043 u71 71) u74 74),(R u75 Z763 75)⟩,⟨Z1317,(R Z3047 u121 121),(R (R (R Z7216 u74 74) u83 83) u89 89),Z1317⟩,⟨(R (R Z1869 u68 68) u99 99),Z3613,(R (R (R Z7286 u54 54) u74 74) u118 118),(R (R Z1869 u68 68) u99 99)⟩,⟨Z2218,(R (R Z6733 u68 68) u71 71),(R Z7686 u85 85),Z2218⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z2675,(R (R (R Z7109 u71 71) u85 85) u99 99),(R (R Z933 u66 66) u81 81)⟩,⟨Z1486,(R Z3210 u118 118),(R (R Z7234 u74 74) u85 85),Z1486⟩,⟨Z1955,Z3708,(R (R Z7469 u54 54) u118 118),Z1955⟩,⟨Z2326,(R (R Z6762 u68 68) u74 74),(R (R Z7702 u89 89) u99 99),Z2326⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R u112 Z2388 112),(R (R Z6838 u68 68) u89 89),(R (R (R Z7723 u54 54) u89 89) u118 118)⟩,⟨Z1103,Z2839,(R Z7135 u71 71),Z1103⟩,⟨(R u32 Z1642 32),Z3357,(R Z7254 u74 74),(R u32 Z1642 32)⟩,⟨(R u112 Z2061 112),Z3831,(R (R (R Z7613 u54 54) u83 83) u118 118),(R u112 Z2061 112)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z2453,(R (R Z6971 u85 85) u89 89),Z7817⟩,⟨(R u96 Z1241 96),(R Z2968 u50 50),(R (R Z7191 u74 74) u89 89),(R u96 Z1241 96)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3498,(R Z7270 u74 74),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2158,(R Z6174 u74 74),(R Z7650 u85 85),Z2158⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R u113 Z2556 113),(R (R Z7047 u71 71) u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1356 u74 74) u89 89),Z3052,(R (R (R (R Z7222 u54 54) u74 74) u83 83) u118 118),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R Z1897 u5 5) u33 33),Z3639,(R Z7292 u74 74),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u75 Z2231 75),(R (R Z6744 u68 68) u71 71),(R Z7690 u89 89),(R u75 Z2231 75)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2681,(R (R Z7114 u71 71) u85 85),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1546 96),Z3250,(R (R Z7238 u74 74) u89 89),(R u96 Z1546 96)⟩,⟨Z1968,Z3759,(R (R Z7482 u54 54) u118 118),Z1968⟩,⟨Z2334,(R (R (R Z6807 u68 68) u83 83) u89 89),(R (R (R Z7707 u54 54) u89 89) u118 118),Z2334⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),(R u48 Z2405 48),(R Z6881 u68 68),(R Z7728 u89 89)⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z2892 u118 118),(R (R Z7144 u71 71) u99 99),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u96 Z1649 96),Z3388,(R (R Z7258 u74 74) u99 99),(R u96 Z1649 96)⟩,⟨(R u112 Z2074 112),Z3854,(R (R (R Z7634 u85 85) u89 89) u99 99),(R u112 Z2074 112)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u112 Z2474 112),(R (R (R Z6987 u54 54) u89 89) u118 118),Z7831⟩,⟨(R u9 Z1257 9),(R Z2994 u121 121),(R (R (R Z7197 u54 54) u74 74) u118 118),(R u9 Z1257 9)⟩,⟨Z1818,Z3505,(R Z7275 u74 74),Z1818⟩,⟨Z2170,(R (R (R Z6216 u54 54) u74 74) u118 118),(R (R Z7658 u85 85) u99 99),Z2170⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R u113 Z2603 113),(R (R Z7051 u71 71) u74 74),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u75 Z1405 75),Z3082,(R (R Z7226 u74 74) u83 83),(R u75 Z1405 75)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3645,(R Z7434 u89 89),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2269 112),(R (R (R Z6753 u68 68) u74 74) u89 89),(R Z7694 u89 89),(R u112 Z2269 112)⟩⟩,⟨⟨Z997,(R u49 Z2698 49),(R (R Z7120 u71 71) u89 89),Z997⟩,⟨(R u96 Z1556 96),(R u48 (R u32 Z3284 32) 48),(R (R Z7242 u74 74) u89 89),(R u96 Z1556 96)⟩,⟨Z1990,Z3765,(R (R Z7489 u83 83) u85 85),Z1990⟩,⟨Z2339,(R (R Z6822 u68 68) u85 85),(R Z7711 u89 89),Z2339⟩⟩⟩⟩,⟨⟨⟨⟨Z247,(R u48 Z2359 48),(R (R Z6831 u68 68) u89 89),(R Z7716 u89 89)⟩,⟨(R (R Z1040 u68 68) u83 83),(R u113 Z2724 113),(R (R Z7125 u71 71) u89 89),(R (R Z1040 u68 68) u83 83)⟩,⟨(R u96 Z1561 96),Z3320,(R (R Z7247 u74 74) u89 89),(R u96 Z1561 96)⟩,⟨(R (R Z2025 u71 71) u99 99),Z3793,(R (R (R (R Z7573 u54 54) u83 83) u85 85) u118 118),(R (R Z2025 u71 71) u99 99)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R u112 Z2429 112),(R Z6907 u74 74),Z7752⟩,⟨Z1167,(R u49 Z2904 49),(R Z7150 u71 71),Z1167⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3465,(R (R Z7263 u74 74) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z3885,(R (R Z7639 u85 85) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩⟩,⟨⟨(R Z723 u74 74),(R u113 Z2506 113),(R (R (R Z7040 u71 71) u74 74) u83 83),(R Z723 u74 74)⟩,⟨(R Z1276 u17 17),(R Z3020 u51 51),(R (R Z7206 u74 74) u99 99),(R Z1276 u17 17)⟩,⟨Z1834,Z3525,(R (R (R Z7283 u54 54) u74 74) u118 118),Z1834⟩,⟨Z2189,(R (R Z6714 u68 68) u74 74),(R (R (R Z7678 u54 54) u85 85) u118 118),Z2189⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z2650 u50 50) u51 51),(R (R (R Z7096 u71 71) u83 83) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1483,(R Z3152 u121 121),(R (R Z7231 u74 74) u85 85),Z1483⟩,⟨Z1931,Z3665,(R Z7441 u89 89),Z1931⟩,⟨(R u112 Z2281 112),(R (R Z6758 u68 68) u74 74),(R (R Z7699 u89 89) u99 99),(R u112 Z2281 112)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u112 Z2385 112),(R (R Z6835 u68 68) u89 89),(R Z7720 u89 89)⟩,⟨(R (R Z1068 u5 5) u17 17),(R Z2813 u51 51),(R Z7130 u71 71),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1599 96),Z3337,(R Z7251 u74 74),(R u96 Z1599 96)⟩,⟨(R u48 Z2047 48),Z3821,(R (R Z7585 u83 83) u89 89),(R u48 Z2047 48)⟩⟩,⟨⟨Z475,(R u112 Z2434 112),(R Z6935 u89 89),(R (R Z7811 u54 54) u118 118)⟩,⟨(R u32 Z1221 32),(R u49 Z2911 49),(R Z7171 u71 71),(R u32 Z1221 32)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3493,(R (R (R Z7267 u54 54) u74 74) u118 118),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2145,Z5423,(R (R Z7643 u85 85) u99 99),Z2145⟩⟩,⟨⟨Z766,(R u113 Z2550 113),(R (R (R Z7044 u71 71) u74 74) u99 99),Z766⟩,⟨Z1327,(R Z3048 u121 121),(R (R Z7217 u74 74) u83 83),Z1327⟩,⟨Z1871,Z3618,(R Z7287 u74 74),Z1871⟩,⟨(R u75 Z2219 75),(R (R (R Z6737 u68 68) u71 71) u89 89),(R Z7687 u85 85),(R u75 Z2219 75)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z2676,(R (R Z7110 u71 71) u85 85),(R (R Z934 u66 66) u81 81)⟩,⟨Z1489,Z3222,(R (R Z7235 u74 74) u85 85),Z1489⟩,⟨Z1957,Z3724,(R (R Z7474 u54 54) u118 118),Z1957⟩,⟨Z2327,(R (R Z6763 u68 68) u74 74),(R (R Z7703 u89 89) u99 99),Z2327⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R u112 Z2389 112),(R (R Z6853 u68 68) u99 99),(R (R (R Z7724 u54 54) u89 89) u118 118)⟩,⟨Z1133,Z2840,(R (R Z7137 u71 71) u99 99),Z1133⟩,⟨(R u96 Z1644 96),Z3359,(R Z7255 u74 74),(R u96 Z1644 96)⟩,⟨(R u112 Z2067 112),Z3842,(R (R (R Z7626 u54 54) u83 83) u118 118),(R u112 Z2067 112)⟩⟩,⟨⟨(R u9 Z630 9),(R u48 Z2471 48),(R (R Z6983 u89 89) u99 99),Z7822⟩,⟨(R u96 Z1242 96),(R Z2970 u50 50),(R Z7192 u74 74),(R u96 Z1242 96)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3500,(R Z7271 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2164,(R Z6206 u74 74),(R Z7651 u85 85),Z2164⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R u113 Z2557 113),(R (R (R (R Z7048 u54 54) u71 71) u74 74) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1360,Z3054,(R (R Z7223 u74 74) u83 83),Z1360⟩,⟨Z1905,Z3641,(R (R Z7423 u85 85) u89 89),Z1905⟩,⟨(R u48 Z2243 48),(R (R Z6749 u68 68) u74 74),(R Z7691 u89 89),(R u48 Z2243 48)⟩⟩,⟨⟨Z989,(R u49 Z2692 49),(R (R Z7115 u71 71) u85 85),Z989⟩,⟨(R u96 Z1547 96),Z3260,(R (R (R Z7239 u74 74) u89 89) u99 99),(R u96 Z1547 96)⟩,⟨(R Z1976 u118 118),Z3761,Z7486,(R Z1976 u118 118)⟩,⟨Z2335,(R (R (R Z6818 u68 68) u85 85) u89 89),(R Z7708 u89 89),Z2335⟩⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R u48 Z2406 48),(R (R Z6890 u71 71) u89 89),(R Z7729 u89 89)⟩,⟨(R (R Z1146 u85 85) u118 118),(R u49 Z2895 49),(R Z7145 u71 71),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u96 Z1650 96),Z3390,(R (R Z7259 u74 74) u99 99),(R u96 Z1650 96)⟩,⟨Z2083,Z3855,(R (R Z7635 u85 85) u89 89),Z2083⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u112 Z2481 112),(R Z6989 u89 89),Z7832⟩,⟨(R u9 Z1264 9),(R Z2996 u121 121),(R Z7200 u74 74),(R u9 Z1264 9)⟩,⟨Z1821,Z3506,(R Z7276 u74 74),Z1821⟩,⟨Z2176,(R Z6501 u89 89),(R (R Z7659 u85 85) u99 99),Z2176⟩⟩,⟨⟨Z883,(R u113 Z2612 113),(R (R Z7052 u71 71) u74 74),Z883⟩,⟨(R u96 Z1446 96),Z3092,(R (R (R Z7227 u74 74) u85 85) u89 89),(R u96 Z1446 96)⟩,⟨(R (R Z1920 u69 69) u97 97),Z3649,(R (R Z7435 u89 89) u99 99),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2273 112),(R (R Z6754 u68 68) u74 74),(R Z7695 u89 89),(R u112 Z2273 112)⟩⟩,⟨⟨Z999,(R u49 Z2699 49),(R (R Z7121 u71 71) u89 89),Z999⟩,⟨(R u96 Z1557 96),(R u112 (R u96 Z3300 96) 112),(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),(R u96 Z1557 96)⟩,⟨Z1993,Z3767,(R (R Z7501 u85 85) u89 89),Z1993⟩,⟨Z2340,(R (R Z6825 u68 68) u85 85),(R Z7712 u89 89),Z2340⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u48 Z2360 48),(R (R Z6832 u68 68) u89 89),(R Z7717 u89 89)⟩,⟨(R Z1064 u17 17),Z2787,(R (R Z7126 u71 71) u89 89),(R Z1064 u17 17)⟩,⟨(R u32 Z1575 32),Z3326,(R (R Z7248 u74 74) u99 99),(R u32 Z1575 32)⟩,⟨(R (R Z2026 u71 71) u99 99),Z3794,(R (R Z7578 u83 83) u89 89),(R (R Z2026 u71 71) u99 99)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R u112 Z2430 112),(R Z6909 u74 74),(R (R Z7759 u54 54) u118 118)⟩,⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R u49 Z2907 49),(R (R (R Z7153 u54 54) u71 71) u118 118),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3467,(R (R Z7264 u74 74) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z4818,(R (R Z7640 u85 85) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩⟩,⟨⟨Z724,(R u113 Z2507 113),(R (R (R Z7041 u71 71) u74 74) u85 85),Z724⟩,⟨Z1315,(R Z3023 u51 51),(R (R (R Z7210 u54 54) u74 74) u118 118),Z1315⟩,⟨Z1856,Z3561,(R (R (R Z7284 u54 54) u74 74) u118 118),Z1856⟩,⟨Z2203,(R (R Z6720 u68 68) u89 89),(R (R (R Z7680 u54 54) u85 85) u118 118),Z2203⟩⟩,⟨⟨Z920,(R (R Z2651 u50 50) u51 51),(R (R (R Z7107 u71 71) u85 85) u89 89),Z920⟩,⟨Z1484,(R Z3157 u121 121),(R (R Z7232 u74 74) u85 85),Z1484⟩,⟨Z1951,Z3668,(R Z7442 u89 89),Z1951⟩,⟨Z2295,(R (R (R (R Z6759 u54 54) u68 68) u74 74) u118 118),(R (R (R (R Z7700 u54 54) u89 89) u99 99) u118 118),Z2295⟩⟩⟩,⟨⟨⟨Z310,(R u112 Z2386 112),(R (R Z6836 u68 68) u89 89),(R Z7721 u89 89)⟩,⟨Z1095,Z2830,(R Z7131 u71 71),Z1095⟩,⟨(R u96 Z1605 96),Z3339,(R (R (R Z7252 u54 54) u74 74) u118 118),(R u96 Z1605 96)⟩,⟨(R u48 Z2050 48),Z3823,(R (R Z7586 u83 83) u89 89),(R u48 Z2050 48)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R u112 Z2435 112),(R Z6948 u89 89),Z7815⟩,⟨(R u96 Z1236 96),(R u49 Z2913 49),(R Z7172 u71 71),(R u96 Z1236 96)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3495,(R Z7268 u74 74),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2146,(R Z6137 u71 71),(R (R (R Z7647 u54 54) u85 85) u118 118),Z2146⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R u113 Z2551 113),(R (R Z7045 u71 71) u74 74),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1348,(R Z3049 u121 121),(R (R (R Z7218 u74 74) u83 83) u99 99),Z1348⟩,⟨(R (R Z1894 u5 5) u33 33),Z3632,(R Z7290 u74 74),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2227,(R (R (R Z6739 u68 68) u71 71) u99 99),(R (R Z7688 u89 89) u99 99),Z2227⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2677,(R (R Z7111 u71 71) u85 85),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1514 u85 85) u89 89),Z3235,(R (R Z7236 u74 74) u85 85),(R (R Z1514 u85 85) u89 89)⟩,⟨Z1959,Z3741,Z7478,Z1959⟩,⟨Z2332,(R (R Z6782 u68 68) u89 89),(R (R Z7704 u89 89) u99 99),Z2332⟩⟩⟩,⟨⟨⟨Z354,(R u112 Z2390 112),(R Z6860 u68 68),(R (R (R Z7726 u54 54) u89 89) u118 118)⟩,⟨Z1138,(R Z2864 u54 54),(R (R Z7141 u71 71) u99 99),Z1138⟩,⟨(R u96 Z1645 96),Z3384,(R Z7256 u74 74),(R u96 Z1645 96)⟩,⟨(R u112 Z2071 112),Z3847,(R Z7632 u83 83),(R u112 Z2071 112)⟩⟩,⟨⟨(R u9 Z631 9),(R u112 Z2472 112),(R Z6984 u89 89),(R (R Z7823 u54 54) u118 118)⟩,⟨(R u96 Z1244 96),Z2988,(R (R Z7193 u74 74) u99 99),(R u96 Z1244 96)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3501,(R (R (R Z7273 u54 54) u74 74) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2165,(R (R (R Z6213 u54 54) u74 74) u118 118),(R (R (R (R Z7655 u54 54) u85 85) u99 99) u118 118),Z2165⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R u113 Z2558 113),(R (R Z7049 u71 71) u74 74),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1362,Z3066,(R (R Z7224 u74 74) u83 83),Z1362⟩,⟨Z1911,Z3642,(R (R (R Z7429 u54 54) u85 85) u118 118),Z1911⟩,⟨(R u48 Z2253 48),(R (R (R Z6751 u68 68) u74 74) u83 83),(R (R (R Z7692 u54 54) u89 89) u118 118),(R u48 Z2253 48)⟩⟩,⟨⟨Z992,(R u49 Z2693 49),(R (R Z7118 u71 71) u89 89),Z992⟩,⟨(R u96 Z1548 96),Z3261,(R (R Z7240 u74 74) u89 89),(R u96 Z1548 96)⟩,⟨Z1977,Z3762,Z7487,Z1977⟩,⟨Z2336,(R (R Z6819 u68 68) u85 85),(R Z7709 u89 89),Z2336⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R u48 Z2409 48),(R Z6902 u74 74),(R Z7730 u89 89)⟩,⟨Z1160,(R u49 Z2898 49),(R Z7146 u71 71),Z1160⟩,⟨(R u96 Z1652 96),Z3397,(R (R (R (R Z7260 u54 54) u74 74) u99 99) u118 118),(R u96 Z1652 96)⟩,⟨Z2084,Z3866,(R (R Z7636 u85 85) u89 89),Z2084⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u112 Z2487 112),(R Z6990 u89 89),(R (R Z7845 u54 54) u118 118)⟩,⟨(R u9 Z1266 9),Z2999,(R Z7201 u74 74),(R u9 Z1266 9)⟩,⟨Z1822,Z3519,(R Z7277 u74 74),Z1822⟩,⟨Z2179,(R Z6503 u89 89),(R (R (R Z7662 u54 54) u85 85) u118 118),Z2179⟩⟩,⟨⟨Z894,(R (R Z2626 u83 83) u99 99),(R (R Z7071 u71 71) u89 89),Z894⟩,⟨(R u96 Z1450 96),Z3104,(R (R Z7228 u74 74) u85 85),(R u96 Z1450 96)⟩,⟨(R (R Z1922 u69 69) u97 97),Z3651,(R Z7436 u89 89),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2274 112),(R (R (R Z6755 u68 68) u74 74) u99 99),(R Z7696 u89 89),(R u112 Z2274 112)⟩⟩,⟨⟨Z1005,(R u49 Z2700 49),(R (R Z7122 u71 71) u89 89),Z1005⟩,⟨(R u96 Z1558 96),(R u112 (R u96 Z3306 96) 112),(R (R Z7244 u74 74) u89 89),(R u96 Z1558 96)⟩,⟨Z1996,Z3769,(R (R (R Z7507 u54 54) u85 85) u118 118),Z1996⟩,⟨Z2341,(R (R Z6826 u68 68) u85 85),(R (R (R Z7713 u54 54) u89 89) u118 118),Z2341⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11968 ok11968)
