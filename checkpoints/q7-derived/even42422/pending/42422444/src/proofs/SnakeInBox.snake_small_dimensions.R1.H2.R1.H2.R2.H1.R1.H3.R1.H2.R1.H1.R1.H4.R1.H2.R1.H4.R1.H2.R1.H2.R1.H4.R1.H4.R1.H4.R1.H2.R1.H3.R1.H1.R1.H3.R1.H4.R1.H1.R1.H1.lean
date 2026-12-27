import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s10186 : Store4 := (node (node (node (node (node (lf 141837671120900) (lf 1089990970954113170) (lf 141837671120900) (lf 141837671120900)) (node (lf 936845489248256140) (lf 1827037) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11879702673) (lf 3178761) (lf 11879702673) (lf 11879702673)) (node (lf 963883583378350214) (lf 8781559983183671934988) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 11208302727) (lf 14564384979) (lf 11208302727) (lf 11208302727)) (node (lf 963870386419810438) (lf 16846282987) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12416639143) (lf 3211591) (lf 12416639143) (lf 12416639143)) (node (lf 129207314784459) (lf 130855977467986) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1138699) (lf 16711885001) (lf 1138699) (lf 1138699)) (node (lf 1474728) (lf 16846315731) (lf 1474728) (lf 1474728)) (node (lf 16980091061) (lf 3244399) (lf 16980091061) (lf 16980091061)) (lf 43435743043599)) (node (node (lf 918828892453707914) (lf 14832853149) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416524425) (lf 16980598973) (lf 12416524425) (lf 12416524425)) (node (lf 104466222612656) (lf 137448081276936) (lf 104466222612656) (lf 104466222612656)) (lf 5436465169))) (node (node (node (lf 9799024774) (lf 14564368595) (lf 9799024774) (lf 9799024774)) (node (lf 14161191059) (lf 1810641) (lf 14161191059) (lf 14161191059)) (node (lf 11879653521) (lf 3244303) (lf 11879653521) (lf 11879653521)) (node (lf 1646665) (lf 8781559984283183562766) (lf 1646665) (lf 1646665))) (node (node (lf 13355835527) (lf 14967038163) (lf 13355835527) (lf 13355835527)) (node (lf 1270064576834273290) (lf 925741) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 16577388711) (lf 3195211) (lf 16577388711) (lf 16577388711)) (node (lf 1053955576194228362) (lf 2015350) (lf 1053955576194228362) (lf 1053955576194228362))) (node (node (lf 5033287691) (lf 8255135827) (lf 5033287691) (lf 5033287691)) (node (lf 1324083581899038726) (lf 138554707181748) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819325111) (lf 3187075) (lf 12819325111) (lf 12819325111)) (lf 131405666967695)) (node (node (lf 81605370651179753903570950) (lf 14832738461) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103365905588364) (lf 140204578889951) (lf 103365905588364) (lf 103365905588364)) (node (lf 1736904) (lf 135249057988616) (lf 1736904) (lf 1736904)) (lf 14027432137))) (node (node (node (lf 1006706695) (lf 1777877) (lf 1006706695) (lf 1006706695)) (node (lf 954862087519273109) (lf 1990891) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 20535787574) (lf 3211559) (lf 20535787574) (lf 20535787574)) (node (lf 14027399305) (lf 135249863294996) (lf 14027399305) (lf 14027399305))) (node (node (lf 79790579942186610048679940) (lf 16577716439) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 120958896808084) (lf 9372026984762366017742) (lf 120958896808084) (lf 120958896808084)) (node (lf 12416622745) (lf 3342667) (lf 12416622745) (lf 12416622745)) (lf 14027432139)) (node (node (lf 13624270987) (lf 122610245066955) (lf 13624270987) (lf 13624270987)) (node (lf 1035923583082487942) (lf 136905708208312) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12819226783) (lf 8855392004271011168284) (lf 12819226783) (lf 12819226783)) (lf 131406606491851)) (node (node (lf 6420178585566483398790) (lf 14967070927) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 3195139) (lf 131403519221927) (lf 131403519221927)) (node (lf 1468220762757857351) (lf 8781316788803793485836) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 50033618231379))) (node (node (node (lf 4764852231) (lf 1745045) (lf 4764852231) (lf 4764852231)) (node (lf 963857191877623942) (lf 16040911015) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 1548469) (lf 3277107) (lf 1548469) (lf 1548469)) (node (lf 1486237360156401674) (lf 1654858) (lf 1486237360156401674) (lf 1486237360156401674))) (node (node (lf 756688309946753158) (lf 16711885015) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12819095695) (lf 2023667) (lf 12819095695) (lf 12819095695)) (node (lf 1007675) (lf 3293523) (lf 1007675) (lf 1007675)) (lf 14832738445)) (node (node (lf 112711552966797) (lf 1126021967399051474) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653543) (lf 9372081034554964132026) (lf 11879653543) (lf 11879653543)) (node (lf 1564849) (lf 81372987424776) (lf 1564849) (lf 1564849)) (lf 131406606491791)) (node (node (lf 1187857) (lf 17114587351) (lf 1187857) (lf 1187857)) (node (lf 1071961176731410598) (lf 3293443) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 127007486189767) (lf 1146892) (lf 127007486189767) (lf 127007486189767)) (lf 1089990970954121427)))) (node (node (node (node (lf 1138823) (lf 1744981) (lf 1138823) (lf 1138823)) (node (lf 936845489248256136) (lf 1827033) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16174686383) (lf 3211529) (lf 16174686383) (lf 16174686383)) (node (lf 1035941177416278150) (lf 130851279847436) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 13355786375) (lf 135804250415303) (lf 13355786375) (lf 13355786375)) (node (lf 1253401) (lf 16040943819) (lf 1253401) (lf 1253401)) (node (lf 16577405111) (lf 3227975) (lf 16577405111) (lf 16577405111)) (node (lf 129207314800843) (lf 135254024044626) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 1006739467) (lf 14564270233) (lf 1006739467) (lf 1006739467)) (node (lf 1474732) (lf 138555110080724) (lf 1474732) (lf 1474732)) (node (lf 12684992669) (lf 3285391) (lf 12684992669) (lf 12684992669)) (lf 61028197523471)) (node (node (lf 1171471) (lf 14832804045) (lf 1171471) (lf 1171471)) (node (lf 828759099802173576) (lf 139104999932092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14295867593) (lf 8781559980984648679432) (lf 14295867593) (lf 14295867593)) (lf 14027448525))) (node (node (node (lf 872488965) (lf 14832804051) (lf 872488965) (lf 872488965)) (node (lf 1728659) (lf 122060556402896) (lf 1728659) (lf 1728659)) (node (lf 3959873589) (lf 3244315) (lf 3959873589) (lf 3959873589)) (node (lf 14027399367) (lf 9224443971639603740686) (lf 14027399367) (lf 14027399367))) (node (node (lf 1368199) (lf 14430134471) (lf 1368199) (lf 1368199)) (node (lf 1946329101) (lf 1957999) (lf 1946329101) (lf 1946329101)) (node (lf 12416639157) (lf 3244363) (lf 12416639157) (lf 12416639157)) (node (lf 1053962173263995018) (lf 2048122) (lf 1053962173263995018) (lf 1053962173263995018))) (node (node (lf 614411) (lf 8255135819) (lf 614411) (lf 614411)) (node (lf 1324087979945549830) (lf 138555109834932) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12819325103) (lf 3219847) (lf 12819325103) (lf 12819325103)) (lf 122609439695047)) (node (node (lf 81605370723237347941498886) (lf 16980353181) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 140204578824415) (lf 1433647) (lf 1433647)) (node (lf 1736908) (lf 78074720927756) (lf 1736908) (lf 1736908)) (lf 14027432081))) (node (node (node (lf 2617319431) (lf 14564368533) (lf 2617319431) (lf 2617319431)) (node (lf 12282175635) (lf 16242262246) (lf 12282175635) (lf 12282175635)) (node (lf 1482805) (lf 3260711) (lf 1482805) (lf 1482805)) (node (lf 14564270217) (lf 115458653700116) (lf 14564270217) (lf 14564270217))) (node (node (lf 79791760533807327459983364) (lf 16577650887) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 120958896808076) (lf 9372022478413690945710) (lf 120958896808076) (lf 120958896808076)) (node (lf 12416524441) (lf 3195219) (lf 12416524441) (lf 12416524441)) (lf 14832738507)) (node (node (lf 111060205011083) (lf 138003676356811) (lf 111060205011083) (lf 111060205011083)) (node (lf 1035927981128999046) (lf 1702428837122097210) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 17114325167) (lf 76974940848136) (lf 17114325167) (lf 17114325167)) (lf 122609439694991)) (node (node (lf 7600770206283894702214) (lf 17114587355) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 3219847) (lf 105015105872015) (lf 105015105872015)) (node (lf 1468216364308684806) (lf 108861046964236) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 185823237144659))) (node (node (node (lf 4765048839) (lf 1761367) (lf 4765048839) (lf 4765048839)) (node (lf 963870386419859602) (lf 16577781959) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 1482901) (lf 3309875) (lf 1482901) (lf 1482901)) (node (lf 1486237360290619402) (lf 135253487173706) (lf 1486237360290619402) (lf 1486237360290619402))) (node (node (lf 900803498022609030) (lf 14564384921) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 14966579343) (lf 2056435) (lf 14966579343) (lf 14966579343)) (node (lf 12685107357) (lf 3342675) (lf 12685107357) (lf 12685107357)) (lf 990906280989769868)) (node (node (lf 774704907479523466) (lf 1126021967399051466) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416524455) (lf 9298289549712696230074) (lf 12416524455) (lf 12416524455)) (node (lf 1548473) (lf 8781316786604770230280) (lf 1548473) (lf 1548473)) (lf 8781650092566125297862)) (node (node (lf 9346855575561) (lf 17114587343) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176731410574) (lf 3318163) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113812943986823) (lf 130851279847436) (lf 113812943986823) (lf 113812943986823)) (lf 981902380739747986)))) (node (node (node (node (lf 1204359) (lf 48933972369429) (lf 1204359) (lf 1204359)) (node (lf 936845489248239752) (lf 1827025) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686313) (lf 3178765) (lf 11879686313) (lf 11879686313)) (node (lf 1035945575462789254) (lf 108861181181966) (lf 1035945575462789254) (lf 1035945575462789254))) (node (node (lf 1171591) (lf 14564384967) (lf 1171591) (lf 1171591)) (node (lf 972878684850651272) (lf 16846250187) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292327) (lf 3260743) (lf 12819292327) (lf 12819292327)) (node (lf 1053962173398221003) (lf 137453047332946) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 106507) (lf 67626072694859) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 138555110080692) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 3342703) (lf 16980091053) (lf 16980091053)) (lf 114912858300559)) (node (node (lf 43432789811215) (lf 14832803997) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686285) (lf 2089087) (lf 11879686285) (lf 11879686285)) (node (lf 14228750536) (lf 115457848393736) (lf 14228750536) (lf 14228750536)) (lf 14027448521))) (node (node (node (lf 1409359877) (lf 1745107) (lf 1409359877) (lf 1409359877)) (node (lf 46732801187861) (lf 1925351) (lf 46732801187861) (lf 46732801187861)) (node (lf 20535754804) (lf 3277083) (lf 20535754804) (lf 20535754804)) (node (lf 14564270279) (lf 1212436) (lf 14564270279) (lf 14564270279))) (node (node (lf 1630343) (lf 135804653068487) (lf 1630343) (lf 1630343)) (node (lf 103364630315148) (lf 1648386740299874350) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416639129) (lf 3260747) (lf 12416639129) (lf 12416639129)) (node (lf 1053962173398212746) (lf 137455463252086) (lf 1053962173398212746) (lf 1053962173398212746))) (node (node (lf 9597722763) (lf 121510733439179) (lf 9597722763) (lf 9597722763)) (node (lf 1324087980348203014) (lf 140204444672215) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819292335) (lf 3277179) (lf 12819292335) (lf 12819292335)) (lf 131405532717255)) (node (node (lf 113810124955787) (lf 6375989279) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049777679) (lf 140204310257855) (lf 61026049777679) (lf 61026049777679)) (node (lf 1630279) (lf 81373255860236) (lf 1630279) (lf 1630279)) (lf 16174948553))) (node (node (node (lf 4764803079) (lf 1810645) (lf 4764803079) (lf 4764803079)) (node (lf 12282224787) (lf 16577847527) (lf 12282224787) (lf 12282224787)) (node (lf 1515701) (lf 3309863) (lf 1515701) (lf 1515701)) (node (lf 972891882211819656) (lf 1359910) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 79791760605864921497911300) (lf 14564384981) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1302559) (lf 16175186128) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 3227987) (lf 1531963) (lf 1531963)) (lf 13758980237)) (node (node (lf 81000833945388945089052676) (lf 138003407855819) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531652230) (lf 140204578857179) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1564861) (lf 7305541231908302716936) (lf 1564861) (lf 1564861)) (lf 131406606491847)) (node (node (lf 7600842263877932630150) (lf 14967070879) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 3227907) (lf 131404458746023) (lf 131404458746023)) (node (lf 1468220762355195910) (lf 111060070252556) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 185823505580115))) (node (node (node (lf 9597689991) (lf 65426781003847) (lf 9597689991) (lf 9597689991)) (node (lf 963870386017157254) (lf 16577781927) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 1499191) (lf 3326259) (lf 1499191) (lf 1499191)) (node (lf 120410416455883) (lf 137452510462026) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 900812294115631238) (lf 14564368585) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 122058542669966) (lf 1990867) (lf 122058542669966) (lf 122058542669966)) (node (lf 12685058221) (lf 3318163) (lf 12685058221) (lf 12685058221)) (lf 1695823)) (node (node (lf 918820095555379338) (lf 14832853205) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11342766217) (lf 2072701) (lf 11342766217) (lf 11342766217)) (node (lf 1548465) (lf 108860778528776) (lf 1548465) (lf 1548465)) (lf 8191291231262545068174)) (node (node (lf 79724190736521) (lf 14966972575) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 3326211) (lf 11879702701) (lf 11879702701)) (node (lf 118210990497927) (lf 135249326424076) (lf 118210990497927) (lf 118210990497927)) (lf 1089988771796639890)))) (node (node (node (node (lf 1204363) (lf 51132995624981) (lf 1204363) (lf 1204363)) (node (lf 1220755) (lf 1810649) (lf 1220755) (lf 1220755)) (node (lf 11879686289) (lf 3211535) (lf 11879686289) (lf 11879686289)) (node (lf 1035945575865442438) (lf 1163278) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 11208351879) (lf 122609976631495) (lf 11208351879) (lf 11208351879)) (node (lf 1270064574955225098) (lf 137454927306954) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 16577454263) (lf 3342663) (lf 16577454263) (lf 16577454263)) (node (lf 981897982156300426) (lf 1949806) (lf 981897982156300426) (lf 981897982156300426))) (node (node (lf 122891) (lf 6107586635) (lf 122891) (lf 122891)) (node (lf 30239724216359) (lf 136355683926196) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 3252619) (lf 16980091037) (lf 16980091037)) (lf 114912858267791)) (node (node (lf 81604190059559036492267526) (lf 16980353229) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12684992653) (lf 69827243729007) (lf 12684992653) (lf 12684992653)) (node (lf 1671368) (lf 130851011411976) (lf 1671368) (lf 1671368)) (lf 14027448465))) (node (node (node (lf 1409392645) (lf 14295916693) (lf 1409392645) (lf 1409392645)) (node (lf 954862087519248530) (lf 1990887) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 20535787572) (lf 3359007) (lf 20535787572) (lf 20535787572)) (node (lf 13490512009) (lf 130851816718356) (lf 13490512009) (lf 13490512009))) (node (node (lf 13356032135) (lf 14967038151) (lf 13356032135) (lf 13356032135)) (node (lf 120956816359564) (lf 140203773485263) (lf 120956816359564) (lf 120956816359564)) (node (lf 12416622761) (lf 3293515) (lf 12416622761) (lf 12416622761)) (node (lf 1679437) (lf 130855977467986) (lf 1679437) (lf 1679437))) (node (node (lf 13624254603) (lf 138003542139083) (lf 13624254603) (lf 13624254603)) (node (lf 819750800968704134) (lf 9372058511608756486326) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292319) (lf 3383707) (lf 12819292319) (lf 12819292319)) (lf 113813078204559)) (node (node (lf 113811198828687) (lf 14967070935) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 3162371) (lf 97318524477583) (lf 97318524477583)) (node (lf 47834058006599) (lf 7305577262904345001996) (lf 47834058006599) (lf 47834058006599)) (lf 14027399313))) (node (node (node (lf 2617368583) (lf 14832803989) (lf 2617368583) (lf 2617368583)) (node (lf 819742003801768070) (lf 16040911047) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12685058197) (lf 3326247) (lf 12685058197) (lf 12685058197)) (node (lf 1486230763086635018) (lf 1622086) (lf 1486230763086635018) (lf 1486230763086635018))) (node (node (lf 110512261243017) (lf 14564384969) (lf 110512261243017) (lf 110512261243017)) (node (lf 1288081174635470862) (lf 16174940336) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 516155) (lf 3277139) (lf 516155) (lf 516155)) (lf 14027432077)) (node (node (lf 81000834017453136196747268) (lf 999920078253867210) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1384489) (lf 9372081034555501002938) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 8781280757807751200776) (lf 1564857) (lf 1564857)) (lf 122609439662223)) (node (node (lf 7600842271574514024582) (lf 14967038159) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 3260675) (lf 131403384938639) (lf 131403384938639)) (node (lf 1468220762757849094) (lf 115458116829196) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 185823505596499))) (node (node (node (lf 1122439) (lf 119311441748167) (lf 1122439) (lf 1122439)) (node (lf 963870386419859590) (lf 15503777959) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 7986405415) (lf 3350935) (lf 7986405415) (lf 7986405415)) (node (lf 113813212455051) (lf 1720402) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 900812294652502150) (lf 14564368537) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1409192) (lf 16846348531) (lf 1409192) (lf 1409192)) (node (lf 12685058205) (lf 3375457) (lf 12685058205) (lf 12685058205)) (lf 61028197556295)) (node (node (lf 918828891648401546) (lf 14832853197) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879653513) (lf 16980599005) (lf 11879653513) (lf 11879653513)) (node (lf 1515697) (lf 1114120) (lf 1515697) (lf 1515697)) (lf 8781650092566125297806)) (node (node (lf 114908697059469) (lf 1585318752055656528) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702697) (lf 3350935) (lf 11879702697) (lf 11879702697)) (node (lf 1035945575865450695) (lf 137448349712396) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1089990970819895442)))))
set_option maxRecDepth 524288 in
private def p10186 : Prog := (q (q (ReplayFast.packedGroup 6 0xef2237c04506f10f9615283e4881b091c206819880df0a6c002806e88db073c04f406f810e01ba233c3150195098e131826584ca10ea217c289050a07a412c81a687bb0a941ee4423839e119c158412b888610bc06e843301a6030407e814d0256058220cc12b083104ee08c80c280df04ec22f806f013e09f421142dd85ba044c164406f813e04ec037845e88cb022c1cf43a181160e8209dc129046611a40698421013502b609d80ac83af075c0e3828a872708b40eb81868627091c19d833103ee086c0c381bd0779088e11181848333012c0cc43078116021c1c942ad855a0b3a01ec18900790b9602182f880f30c4c0654069860e01a201ec07900790ab617282ac879f01f401c40f781ba03da19cc08707190a061e781f28297091c0258464827f0a0414481da827b06240de83fc80c308ac0c2405b827e04f4030815d027e04f4041805a82870ce40f9406180c207ac02d405f8286017a0a4c149029610920fac24703e911ae12e826303550f0e123804b078511a6119802d0309119e12281ac88cb0cdc0fa4457809e115a18fc04b063d10fe0c5843e87ef0fdc0d4446183c6118215fc2a1057d118e10c81688897014422543b181160ec2227c04f089d0b4615282d088bf00ac22f4435853e10d21e0c26707811086121842088c307940b3445f853a04a406a445d851a06c40b381e50351116e02781aa88b308741e64295852a0fb222bc1b5068e06ac158819d02cd0bce229801b064e05ca0b8c1bf02d205ac0c481af05e605c2083c1070109115610882150515114e00d82fc88a306140f281868863063c218444f836a069a226c2a30359112e01481cf00e5112609680d2825704bc09580d2856f06d40b342b3847a08d40c240e581ca039c0b042b180a2073c0d440f7804e0a6407b40818056049406a403f8532008406e8433085e03c406080f50832008401f8131018100fe01c8081007d040e15882b302060ada223c3f304ee05a411a828a87ef05ac0d58167047a09c412e830e848b09bc1fb419b848a066a222c0c3025e02fa070c0e101810ff601783fc88870374220c0bf027a0302212c29f08490c7e10e831e828b05140b043f7846e0fda21fc1b3031a0a2a04fc29b013d0ff614f818285a309540d5405d809a01f41fe805d0287050c058423984720b421e0c14505c5027e0168233030d026e04d8005013d0afe15f83c0887b097c13181fe8877018402e8107010510e60e781ac886f083c0b543e7805e034a1a3c04f068d0c5e0c481c100320c5c1f34435805e061201fc02101ba00fa219c0dd017d105e06b8416819303b400b80c88863008c0c2442f81ba0084068442d850e0a0c11f823b04ad10ae0378422885301440044427828603a2212c02f01a9108e0a880bc884300dc09980a4883f06340b44321864205ca20ec07700e604060808084883706fc0cb4419827a03f40b0410d823e043220bc113018105d610e8174882b0c6417b441383f2086c0b4818902e910461068168881f08340b5419b8336103619581f488170a841f2431f848e0c7a204c33703e5101e0c7816885b3062c0c142d785b20a4416b4199848e0662202c1e302cd05c60df817082eb006c0ba440382d2059c11a8263051510060c4820302d10f360b3816b0312080c0ba83cd03e50f6e17c831b02190d2e08a83da81e30a6407880d901a10d0e0dc816a863f066c19581f681ef03dc068431d85420a5c1f241dd83ba0bc20fbc24703ed0bf618f82fc861b0c7c18e430386860c32177c34b06050006177800085fb0bf400042f185e200021dcc02d077101660a1805887ff00a40c343fd809a01f402f43d3835e0f4a17bc2f700010fe601580a0879301ec035434d849207d217ac2f500010d1e0da81a885cf0d0c1a6417785ce05da1a0c04507910c8e02583f885cf0c8c173834706820ab21fdc17706430004190834b05e107761a581dc87f3092c0cd43f783d2097c145408183de02021fac10701d10fce11b8277061f0794145427f804a01c205bc27f061e02da1f8c04f034d0fbe0c7816687db0ae414943e982c60b0a1a7c29705610cfe02883e8861f0cfc1a7830e87d70374060431386260c6408643e9804e00221f3c049032d0cde000833706860bda1a4c297030d0c061a4830084d300b40c3425784d2095a1f2c2bb05250f8e07e80e883bb0c840ba419d83ca09c41f081dd0516067411e816a87c3097412f816a83bb07940ee828a84d307ec0fe82c104b507760c681dc82f705ec004405984d2016405943df84820b42185c34706150f7615f829287b7036c06043d9835e0662195c32b06690c261a3830887af0a940d643c1852a0a4a179c32105e60ca40cb43bb8236030a1dbc04d076d0bee00783c900020f0418542f980020bec17c4317877605ca17fc2ff062d0c1e1a5830687ab08ac01680a087a7080c0b543d182e606240b343cf82ee0f36190834b06650cae1a3832a8223047c08843cb836a05aa02bc0450156003c02b43c9815602a21e3c10f067207d21e2c343066d0cf600d80ca86730ce419e831a819b005c07680cc860b0d24182431986860c621e1c19900020cac1e0c34705e90efe03e801d009a01d2197c33d065d0ef6025819a87770ecc19443b98456061a1dbc02500110ed6026800887670d2c19043b184560802188c34b0621) (q (ReplayFast.packedGroup 6 0xadc0da8347033a116a0f5c04f056e0f2c1a3845d0559075e0eb81f283bb001c168820d02d209140fc41d381160eda0c2c241032905c60df8281040605c2037c45f025200ac037809f03a609f42154027804e0ed2044c437045602241dc4023804607aa0bac0b904fd00de08d83bb08c600dc02c41438536063c011818501ee08b4201410b8216050a02cc21900b205aa0a1c143080205d20c9c40908020772065c11f07b60be408983150182035c065419183260642107c22b0845072610f81fc817702ec0e441d5862602620bfc02d011608ac1dc818102fe0a3c0c58275083207f20d4c22b011600b40fd412d814a04b40d4414783aa0d22059c1470165082e10883ca83a708cc05041cb8272043a0e2c1c503a505f60b3816b004208f40ca416582ca05f2038c07104fa076a0d4c08b07a90596104818d02c905f6105842902fa072c0d4420b834a0a34148816b0412082c0b3818b043e0a2c10081cb000a061a103c207056107ee20a80a0811307ec107808904be09c412b40258116009419e4205851e0b1c10282c2843f08240814207851a04520a0c3c105c60504061420582820b8a0fdc20f011207ea0f9c20d08450696113821f039a07cc113821f039a109c0b5417d8852040c0d24065809e0194004817d056d07ce0c5816683e306dc0b341ed84160d0a0c1c2a505620c7c0c1419183220a2a0f0c1cd04160a14187816683af113c207824508210746145823f077907360d98438835b01441f341a983c20a2a0d1c2b104be0f220c1c02d039e07640d88183030101ce0c5818d005a0a2c0eb822f017601cc04c4183844a0a2a0bfc3b104560a3c134410384a209da05bc1cd052e0a8c05b84290206000c22681a904a2093421f828b043e05fa081c1ad039a0a5c0c181f3034605aa05bc1cd052e040c05b844d0006060c0f981a3852e10fc13c81d0816f040c12f80b7052e096413981d08207073415181a5016e06a400181f304de09aa05bc02d039a0a5c0c182a3016e068c0d281e902060bac21f41a3839a0a5c0c181f3046e0a8c12981ec80b7001c0b0805b05b905e606c80db02c104de06c80db05ba04640b040bd85760b8416240a782ae02f2032c005000e06d41e582b700ca0fc41f781790566062c0e781cb04ca0a2a032c00508ae0a340d1823480ab011400780ab040a081c188832105ee00040f88303060a0bec0538055026e0192188c045001e077216ac00707960adc1a382ad88d608f40e9c1d30515069e0028133000e060c1fe843f05160f840d34223831a087c0c24133831a088a066c1330891024606680ed023a0ab202cc059012109de126828a83df04a41fc41eb8862063c07b8277030503de23082d8810b00940424069801601a205bc2a5016d00fe07b803e83b300b416a415d80460cca07ac29901e9040614d831080e70014003807700e605740f5810082bb001400381ef083902c60ae80b0839301cc0ec81c9051508fe12f83928077064c0b4823f007511460168450850b0a9412a81a483a30a1415181d081a300bc14f80d08197047c065444f800e10ba0e8c1d102050f460d783d086a7003c1a9443983620a2a213c2270833082c145440d808a0bea163c28f058d0ff614d84268513062c14541ef83ca07bc03942638512098a1f3c1c50351078e21a81e307f90bc60798080846b061c16c823480d3010c008807b00d20bc21e4c051087109de13b840280bb058c02e434f840606bc20642d5845e072c0c0426d853e0f9a127c13301c507b612782d5051607b41a7408584fe021403b4261810204940a883c881fb0f8c07e815501f50786105816a835b07341518429052e082c10481ad0516000c11381f2816f0a5c149406583c2019413680b6815f0984057414d805e0a7c06883e7018202fc0a68418846b0f2c11a844e83cf06d41fb408583ce0212213c22d030d0c4e21380bc81f303f407c430d861a0c4a202c089041e0caa12ec27104ba08240eb828b033a101221ec0070006061c14781fc867b0264050823f06790186016806083c709dc0b381e3080510be15e820d06570cac0fe431782d605a40d78316835b10a40d481ad02c608d40bf4429831606c40b3441581320cf609680a48667022c0c7822b03020614147817902d20ec421e81e304120cf20bcc17902cd0c8e0df832285df0ccc17a4213842600d211dc415021d085e15782ce84270bbc1784145828a0d0c20f828a828b084c10b828a81ff030406180d90289035607f80d502a2058207fc0d301fe0352084c23b014102160848084884f053c04e4423811607ea0f5c1eb02cd037e06f80be85cb005c233801705c90ffe082842687e70a7c01040f581ea020203cc0c3017e044c06b8078879300ac04b426b87c20962059c26b016508d612e8235072709bc145432b872605a20fbc1f706560662122c24503660fcc0d6439382d609140ff433d84e20a2a199c30907910c9608d80c0825707942174021804204aa18fc05108450c46014839285ff0a6c23442e7805210a20f9c1cd069104560e783fe81c3045407041118146026a086c1bf063d042e192832706320bfc086810b0221050e10e814303e60ccc19d8311061a0434085c1130216030406b833c828708740a1811085bb030406180db01c90b4e17b831905ce043c16e82d2877b0b7c16b4247848e) (ReplayFast.packedGroup 6 0xc4094805105420a5405a401d803a01f40268071077d00d609c808e80630e5c0188129073e0eac01a83868063000401881d3006e00ec028c01b073e010c1d3403180a20d7c006803080a30004207820d03da06dc0828168807701f400e803b00a201740b34051809a06dc0dc80bb0515010e0df81ff06520cb41d983c502e610040fa403d827209240b2804705ee08ec181808c801f00340078354806704cc1ac800d06a500a623081da804b002c1b7401f86160c0c19a832d0221005e0b080e501bd000600b8001005a063c203842903b21152000c379006e0004007838c800300cc000819d003e11bc22983270051007e05980018066005c01282a5000201040fc83f7036604040e68191042205a2000c3970036032c110801b05ea0c2417c831506f20e9c00f8001007a0322012c46f006e0e5c00d80cb073e0eac08b82b9014e0092019c129072e00c600d839f02960e62014c103081e083415e81a10825005e00b835e804b0dcc1bb810b06f9005e0198031002e01ac0c181f8802f00dc09980130196005c0d183a8802f004c01b813305fa0cc419d80cb004a005c1d181110735005e009803702660be418a82fd068a0c7415d829b00520e1c00b809f04660dec0de809080530a6c17e8331057600a4030821507c20b7c0b582c9058606bc089823b026a0b5c1668187037a065c1cc403180660de402a8031008210a400980c50086047c08381f9016e00a40e7844b00ea054407c404380860e1c0e782e700e60ea2018c379002600dc09980cb00aa01441d480178026027c1198387037a00c400b4051804a073c173807300a1015603580370266004c06282f90636015202bc29b05720fb404f8233042e0a9a02ac0250161014605383a2806711bc07180370266004c06583a900b2050415f839706f200dc0998051002e00cc0cf4051802600dc099800180020c141f282a5057600dc1cf838d070e02ac02883f708ba02b40d782b50146015c0b482a9031201541a84059828201641cf4141841a10bc207816903ba07a40dd82870329038e01b80e302670034005836c81c7038c09982bd041a103c0b481b1030a0502099c46f026505060a083e882670de400980cb006e0e7c09980a7875a029c1c8413385720eac08bc2fd067604e41a6824904060b4a071c12900d6004c17c831b00260314058c0e3073a02c41d240e38396044c06180e3018104160ca8283046e096c0f94039817e11041fa803881cf045c07380c281c70414074815b01c5046e07280be822306641e981f4821f013c06341018506043a063c2a503cd02d61d4810b073d01860808029053604cc030828a81630dfc0c98360802f002c00b405987320d7c1bc8013032500de01b80c507760c9402c8105049d028e028817a80f7002c0bf40738852069a034c1ad0161019e00e83ce80b3046c02c4049831e01ca01ac049033500ce10d811d0032000418082f5061201ec018816f006a00cc06380a3043e019a018c11d0086002c000830100f6033403480c7016a04440184103857a08340eb82930452089c0818205048210420cfc19f074d066e0e0819a8107070400c821d034a0a0202fc08300be10ea0e2c28d03d506ae10683ca8353090c0ca4165808e05920bfc011008601ec10940b1800e0d1c0da80b1035503b600a80ec816700941cb40af8532102a02ec05d02d502b605980ad015e0b6a02ec21500b9043e129817e811f043c1e3831b04060cbc047406b809601aa0c0c015014d04a6045842e81531154054409d82520272066c011030102a60b4841f06860404144408d811a02a204ec29d005607bc04e80cd01a9060602181808337066c0d2c203062d067e00c81c307f5064e005814a81db0bf4193833101d9060600582ee82ff01440e283d682f7084410a8455038a094c1eb4165866e0d320b1c21d0325029e09c80a682bb04e41248340828f04ac0ca40d1801e064a053c2490819026618681ca811f0f640b54089810a0342036c11b011d00b60168398802f005c172841707b500b60f0839f004b022c115802d005200940e78115040e0604147816303f900960168029011605740448025001208ac016806d02fe082421e4025811608ac0168029013206a4012842d041d02260a3808880c300a40e3402d814e05940d28429011600b414781c9076100b6016808b030e01840cf817a825b04b4006800f06ad062e0c581f0825b0dc4005835a814f029c096411f823e01e2096c02d011608ac0ae812d051e08040fd832a828f0a3c202408f828e023a053c297014d051e06083ff018504b611584510772077c141827d011205740d440a7845600b40a3802d011608ac0ae822303aa022409680a7014907ee202825d041205fc0fd422d84f60abc0ef41a78536069a02cc059077508a60d8816a8283099c0a04037806e0c92113c1b302d504ce14d8132838f071c16c407188c201c2112c3a704430afc1d440ed837e0f4420d406b808a0dd201ec1c301da035c179803d00d507fe0df824683c3063c0b3834f080d052e0a5820302d606bc1e141dd8582095415281dc833b0b0412a808b040207fc11081e08163067415b4083887602c4041421f816a026a0f0c22903c1068e14d83dc83070a941e482530346073c1588029030610fc0c041f9808a011c1b541ad836a06b416a41eb83d6))) (q (q (ReplayFast.packedGroup 5 0x21c019814b06e900761f9835e80370d9c03d8382801f053406c80db01ae021c0f18421031a0624002829f01ee0fcc0aa812501ea05241788037010203a4096809b02a6030c10d822f022611540b581af039a074400781f700460d8a007c005071602641c4400d800e003c00d8039001a05540ac80e9017e0e1c07980b90109003600d800f001a00741cb8039000e109404a8089070d007600d80430556021c00e80ef008e058403781e3029a00b421080258092046407f82150595007607d80fd0049006e00782ab001a00741c38013010e00140038157024a0bc4079801b01720a7c0e2807f00ee00a409f84470506029404d401d81160fcc1f580dd006a0e14018801d0235003e006800f07e60e5a007c00f00c6021c0028007008e0a7c0f1814d0316063406d80d90842011602d8125006e026c117828b04c60d0a01ac007018e0112007c00d001e035c01a818903c6011e0068396801f011c01c80630556001404380bf0182053407e8113019e04741ae800f00220f6a01ac03906f201ec1af4023802201ec0a58380801b022c006802302da011401a803906be0e7c19c818106f1010e0af815b01d2111201ac0230755003601183ab0732119401a808706be00540a5800d071900d6125804b00420fac14c8113008600d41d0404386460cb418c81ca8047008c01c8021051a01a414c805108ca0ea41cc810d074d008e232804300a20e6400380c706be021c09983a900460de2021c0430116015405783ae80ab010c045830706ca003402580ec80870154086805500a2010c00a836880ab089410e80af03ee06bc22c801506cd0076079801c8073001406e8433088600e41f18093019d014614e8021057e0f74043846506be0e6400a814b008600341c7404d823202f2022c1c5000e06d415b812b02f900ee07d80ce804b036405f400f801e009201bc155029e0352011c045004500c6098812f00cd00b611c83df0869008e00a8162802f00ac07880f502c2048400b401b81e605d2001c0070006042404b4017853203d40bc80d280270d2c09b811a8003004c0008017006e07140d580b5072e006c0328114803707140118030802f00b40a1839702520e7c00d8013000200b415c81c5036a0f2c15b8017042a0f340c8821b05da049c167402d8026000401b802d08da00c602781b5079610a410a805e805b004c000810f0002004c094804f056e082c0a34013802600dc1c640138732012c0008031005a0d7c009800d01960ea4026811d024600ea026c2b90536027c17f823307da015c0f282cf05d202a4116403180620e6200bc0e101ca04ec00b403b824e039403c4031872e) (ReplayFast.packedGroup 4 0xe1c001829f072e070c10e808302c60a041cc8203009e03a400284330065000e000839501ea0e9c092802b00120084040801b000e0d7c0758003001a029410d8015072e009c0188378802b070c04180cd02ee0e641bc810f0755004e000839501ea0e9c0aa802b001201040078387053a0094010801b043608cc118835f072e00a40088171079a06c41cc400b80020e5401580090082003c1c3800b053e0a741cb83a9003208740098379005e03441c6400b801e0e1c000839500420d7c008802b0012004c1bc802f00160e341c3803d00a60f941d5400f80020e54011800f06f20e6400a8397053e053406d801f00de0bc40168179005e0e340ae804d075500560008395001e0e640118379006a00541af403580020e5401f8021074e043414e83a8802b00540c9403184da035c21280eb019a04f403d402f84320012014c1a90805009e073802f029a062c0bc8145000e08bc092800c800b00140364025800a0272011c005004d006e0028260801f001419f400d800a0282004c0050011001e0ab8036800b00140008394800b11940238087000a001c1f9829f03c6053407b818d0842036c06c800d008a0a7c1788012801b01bc0a680db005a021c0f18421001a003c0bc8025070e053406b81e303120fcc006801b016e0074008807b07e6)) (q (ReplayFast.packedGroup 1 0xc0ab815f02b6036c09080170075000e0078387000600041ca8019002200741cb400380020e54015800b00260ea407a83a702b205540048041001e) (ReplayFast.packedGroup 0 0x129073e003c00083950056))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10186 : (runProg 5 (evenMask 217) (s10186,get4 s10186 0) p10186).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h13 h21 h50 h52 h66 h75 h77 h85 h89 h98 h116 h118
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u96 := Z1626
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
  have u16 := (R (R (R (R Z6469 u21 21) u52 52) u85 85) u116 116)
  have u80 := (R (R (R (R Z6470 u21 21) u52 52) u85 85) u116 116)
  have u64 := (R (R (R (R Z6471 u21 21) u52 52) u85 85) u116 116)
  have u128 := (R (R (R (R Z6472 u21 21) u52 52) u85 85) u116 116)
  have u25 := (R (R (R (R (R Z7637 u21 21) u52 52) u85 85) u89 89) u116 116)
  have u54 := (R (R (R (R (R Z7673 u21 21) u52 52) u85 85) u116 116) u118 118)
  have u9 := (R u25 (R u13 (R u1 Z423 1) 13) 25)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u58 := (R u54 (R u50 (R u49 Z2527 49) 50) 54)
  have u18 := (R u54 (R u50 (R u49 Z2529 49) 50) 54)
  have u82 := (R (R (R (R (R Z7506 u18 18) u21 21) u52 52) u85 85) u116 116)
  have u122 := (R (R (R (R (R Z7675 u21 21) u52 52) u58 58) u85 85) u116 116)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s10186 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z2135 u97 97),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z403 u80 80),(R u112 Z2472 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1235 96),Z3351,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1813 u97 97),Z7012,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨(R u65 Z117 65),(R u75 Z2219 75),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u75 Z564 75),(R u113 Z2718 113),(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u75 Z1394 75),Z3644,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z1905,(R (R Z7669 u21 21) u85 85),Z1905,Z1905⟩⟩,⟨⟨Z194,(R u112 Z2285 112),Z194,Z194⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R u113 Z2936 113),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1558 96),Z3821,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z1990⟩,⟨⟨(R Z298 u66 66),(R u112 Z2378 112),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u82 Z1029 82),(R u122 Z3191 122),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z6828 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u48 Z2039 48)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z2164 98),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z441 65),(R u112 Z2478 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 Z1244 96),Z3385,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1818,Z7148,Z1818,Z1818⟩⟩,⟨⟨(R u65 Z127 65),(R u75 Z2228 75),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u13 (R Z643 u9 9) 13),(R u54 (R u50 Z2747 50) 54),(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u75 Z1406 75),Z3663,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z1920 u97 97),(R (R (R (R Z7676 u21 21) u52 52) u85 85) u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩⟩,⟨⟨(R u1 Z207 1),(R u13 Z2314 13),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z959 u17 17) u51 51),(R u122 (R Z2997 u114 114) 122),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1599 96),Z3866,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2013⟩,⟨⟨Z322,(R u112 Z2389 112),Z322,Z322⟩,⟨(R (R Z1145 u85 85) u118 118),Z3249,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z6872 u52 52) u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2067 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u122 (R u98 Z2176 98) 122),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z511 u66 66),(R u113 Z2515 113),(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z3500,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u98 Z1857 98),(R (R Z7236 u21 21) u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩⟩,⟨⟨Z162,(R u75 Z2234 75),Z162,Z162⟩,⟨(R (R Z720 u77 77) u80 80),Z2834,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u96 Z1451 96),Z3670,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u98 Z1951 98)⟩,⟨⟨(R u65 Z233 65),Z2332,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z985 u81 81),(R (R Z3103 u116 116) u128 128),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1606 96),Z5174,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2017⟩,⟨⟨Z347,(R u112 Z2429 112),Z347,Z347⟩,⟨Z1181,Z3319,Z1181,Z1181⟩,⟨(R (R Z1786 u33 33) u51 51),Z6913,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2084⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u122 (R u98 Z2182 98) 122),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u75 Z560 75),(R u113 Z2614 113),(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u122 (R u82 Z1351 82) 122),Z3559,(R u122 (R u82 Z1351 82) 122),(R u122 (R u82 Z1351 82) 122)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R (R Z7661 u21 21) u52 52) u85 85) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩⟩,⟨⟨(R Z188 u66 66),(R u112 Z2274 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u75 Z767 75),(R u122 (R u113 Z2921 113) 122),(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u25 (R u13 Z1485 13) 25),Z3704,(R u25 (R u13 Z1485 13) 25),(R u25 (R u13 Z1485 13) 25)⟩,(R u98 Z1968 98)⟩,⟨⟨Z293,(R Z2344 u77 77),Z293,Z293⟩,⟨(R u82 Z1016 82),Z3155,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u96 Z1645 96),(R (R Z6752 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2023⟩,⟨⟨Z353,(R u112 Z2433 112),Z353,Z353⟩,⟨(R Z1196 u85 85),Z3325,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1797,(R (R (R (R Z6976 u21 21) u52 52) u85 85) u116 116),Z1797,Z1797⟩,(R Z2130 u97 97)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2136,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z404 u80 80),(R u112 Z2473 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1236 96),Z3352,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1814 u97 97),(R (R Z7023 u52 52) u116 116),(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R u65 Z118 65),Z2223,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z565,(R u113 Z2719 113),Z565,Z565⟩,⟨(R u75 Z1396 75),Z3645,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z1911,(R (R Z7671 u21 21) u85 85),Z1911,Z1911⟩⟩,⟨⟨(R u1 Z195 1),(R u112 Z2286 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R u122 (R Z2993 u114 114) 122),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1559 96),Z3823,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z1996⟩,⟨⟨Z300,(R u112 Z2385 112),Z300,Z300⟩,⟨(R Z1040 u116 116),(R (R Z3208 u118 118) u128 128),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1749 98),Z6859,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u112 Z2058 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u98 Z2167 98),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u75 (R u65 Z447 65) 75),(R (R u112 (R Z2487 u80 80) 112) u128 128),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u25 Z1255 25),Z3445,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u98 Z1845 98),Z7169,(R u98 Z1845 98),(R u98 Z1845 98)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R u75 Z2230 75),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u13 Z676 13),Z2787,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1440 96),Z3665,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z1922 u97 97),(R (R (R (R Z7677 u21 21) u52 52) u85 85) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩⟩,⟨⟨(R u13 (R u1 Z212 1) 13),(R u13 Z2315 13),(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R (R Z960 u17 17) u51 51),(R u122 (R Z2998 u114 114) 122),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1600 96),Z3868,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2014⟩,⟨⟨Z323,(R u112 Z2390 112),Z323,Z323⟩,⟨Z1148,Z3251,Z1148,Z1148⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R Z6889 u21 21) u85 85),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2071 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u98 Z2177 98),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u75 Z541 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1307,Z3503,Z1307,Z1307⟩,⟨(R u98 Z1859 98),(R (R Z7272 u52 52) u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩⟩,⟨⟨Z163,(R u75 Z2235 75),Z163,Z163⟩,⟨(R (R Z721 u77 77) u80 80),Z2839,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u96 Z1456 96),Z3699,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u98 Z1955 98)⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z2335,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R Z986 u81 81),(R (R Z3130 u53 53) u57 57),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1607 96),(R (R Z6719 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2018⟩,⟨⟨Z348,(R u112 Z2430 112),Z348,Z348⟩,⟨Z1191,Z3320,Z1191,Z1191⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6973 u21 21) u85 85),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2189,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u75 Z561 75),(R u113 Z2615 113),(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u122 (R u82 Z1353 82) 122),Z3560,(R u122 (R u82 Z1353 82) 122),(R u122 (R u82 Z1353 82) 122)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7665 u21 21) u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩⟩,⟨⟨(R Z189 u66 66),(R u112 Z2275 112),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u75 Z768 75),(R u122 (R u113 Z2924 113) 122),(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1548 96),Z3706,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z1974 u118 118)⟩,⟨⟨(R Z294 u66 66),(R Z2345 u77 77),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u82 Z1017 82),Z3156,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R u96 Z1648 96),Z6760,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2024⟩,⟨⟨Z354,(R u112 Z2435 112),Z354,Z354⟩,⟨(R Z1198 u85 85),Z3326,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1798,(R (R Z6978 u21 21) u85 85),Z1798,Z1798⟩,(R Z2131 u97 97)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z405 u80 80),(R u112 Z2474 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1238 96),Z3372,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1815 u97 97),(R (R Z7109 u21 21) u85 85),(R Z1815 u97 97),(R Z1815 u97 97)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R u75 Z2224 75),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R Z617 u80 80),(R u113 Z2724 113),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u75 Z1403 75),Z3647,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z1918 u97 97),(R (R Z7672 u21 21) u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩⟩,⟨⟨(R u13 (R u1 Z199 1) 13),Z2312,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨Z936,(R u122 (R Z2994 u114 114) 122),Z936,Z936⟩,⟨(R u96 Z1560 96),Z3825,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2007⟩,⟨⟨Z309,(R u112 Z2387 112),Z309,Z309⟩,⟨(R u82 Z1133 82),Z3211,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z6863 u52 52) u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u112 Z2061 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u122 (R u98 Z2170 98) 122),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z478,(R u113 Z2511 113),Z478,Z478⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z3446,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u98 Z1846 98),(R (R (R (R Z7232 u21 21) u52 52) u85 85) u116 116),(R u98 Z1846 98),(R u98 Z1846 98)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z2232,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z2813 u51 51) u53 53),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u96 Z1445 96),Z3666,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z1923 u97 97),(R (R Z7687 u21 21) u85 85),(R Z1923 u97 97),(R Z1923 u97 97)⟩⟩,⟨⟨(R u65 Z221 65),Z2326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z962 u17 17) u51 51),Z3031,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z3870,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2015⟩,⟨⟨Z341,(R u48 Z2410 48),Z341,Z341⟩,⟨Z1167,Z3256,Z1167,Z1167⟩,⟨Z1765,(R (R Z6905 u21 21) u85 85),Z1765,Z1765⟩,(R u112 Z2073 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u122 (R u98 Z2179 98) 122),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u75 Z550 75),(R u113 Z2612 113),(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u122 (R u82 Z1348 82) 122),Z3505,(R u122 (R u82 Z1348 82) 122),(R u122 (R u82 Z1348 82) 122)⟩,⟨(R Z1869 u116 116),(R (R (R (R Z7572 u21 21) u52 52) u85 85) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩,⟨⟨Z164,(R u112 Z2269 112),Z164,Z164⟩,⟨Z724,(R (R (R Z2887 u116 116) u118 118) u128 128),Z724,Z724⟩,⟨Z1466,Z3701,Z1466,Z1466⟩,(R u98 Z1957 98)⟩,⟨⟨Z269,Z2338,Z269,Z269⟩,⟨(R Z988 u81 81),Z3143,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1643 96),Z6722,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2020⟩,⟨⟨Z349,(R u112 Z2431 112),Z349,Z349⟩,⟨Z1192,Z3321,Z1192,Z1192⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z6974 u21 21) u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2203,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u75 Z562 75),(R u113 Z2616 113),(R u75 Z562 75),(R u75 Z562 75)⟩,⟨Z1360,Z3561,Z1360,Z1360⟩,⟨Z1899,(R (R Z7666 u21 21) u85 85),Z1899,Z1899⟩⟩,⟨⟨(R Z190 u66 66),(R u112 Z2279 112),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z774 u77 77) u80 80),(R u122 (R u113 Z2927 113) 122),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u96 Z1556 96),Z3756,(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z1977⟩,⟨⟨(R Z295 u66 66),(R u112 Z2375 112),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z1018 82),Z3158,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u96 Z1649 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2025⟩,⟨⟨Z380,(R u112 Z2436 112),Z380,Z380⟩,⟨(R u96 Z1229 96),Z3327,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1800,(R (R Z6980 u21 21) u85 85),Z1800,Z1800⟩,(R Z2133 u97 97)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2143,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u75 (R u65 Z434 65) 75),(R u112 Z2477 112),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u96 Z1241 96),Z3384,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1817 u97 97),(R (R (R (R Z7112 u21 21) u52 52) u85 85) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R u65 Z126 65),Z2226,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u13 (R Z640 u9 9) 13),(R (R Z2731 u85 85) u118 118),(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u75 Z1405 75),Z3651,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z1919 u97 97),(R (R (R (R Z7674 u21 21) u52 52) u85 85) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩⟩,⟨⟨(R u13 (R u1 Z205 1) 13),(R u13 Z2313 13),(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨Z941,(R u122 (R Z2996 u114 114) 122),Z941,Z941⟩,⟨(R u96 Z1561 96),Z3854,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2010⟩,⟨⟨Z321,(R u112 Z2388 112),Z321,Z321⟩,⟨(R u82 Z1138 82),Z3222,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z6870 u52 52) u116 116),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u112 Z2065 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u98 Z2171 98),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z510 u66 66),(R u113 Z2512 113),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z3460,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u98 Z1848 98),(R (R Z7234 u21 21) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u75 Z2233 75),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z2827,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u96 Z1450 96),Z3668,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z1924,(R (R Z7819 u52 52) u116 116),Z1924,Z1924⟩⟩,⟨⟨(R u65 Z227 65),Z2329,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z983 u81 81),Z3051,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1604 96),Z3881,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2016⟩,⟨⟨Z346,(R u112 Z2428 112),Z346,Z346⟩,⟨Z1180,Z3317,Z1180,Z1180⟩,⟨Z1770,Z6908,Z1770,Z1770⟩,(R u112 Z2074 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u98 Z2180 98),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u75 Z559 75),(R u113 Z2613 113),(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u82 Z1350 82),Z3506,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R (R Z7654 u21 21) u52 52) u85 85) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩⟩,⟨⟨Z187,(R u112 Z2273 112),Z187,Z187⟩,⟨(R (R Z749 u11 11) u16 16),(R (R (R Z2892 u116 116) u118 118) u128 128),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u25 (R u13 Z1478 13) 25),Z3703,(R u25 (R u13 Z1478 13) 25),(R u25 (R u13 Z1478 13) 25)⟩,(R u98 Z1963 98)⟩,⟨⟨Z272,(R Z2343 u77 77),Z272,Z272⟩,⟨Z989,Z3154,Z989,Z989⟩,⟨(R u96 Z1644 96),Z6727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2021⟩,⟨⟨Z352,(R u112 Z2432 112),Z352,Z352⟩,⟨Z1193,Z3323,Z1193,Z1193⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6975 u21 21) u85 85),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z2217,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u75 Z563 75),(R u113 Z2617 113),(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u25 Z1375 25),Z3613,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z1901,(R (R (R (R Z7667 u21 21) u52 52) u85 85) u116 116),Z1901,Z1901⟩⟩,⟨⟨(R Z191 u66 66),(R u112 Z2281 112),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R u113 Z2930 113),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1557 96),Z3758,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z1989⟩,⟨⟨(R Z296 u66 66),(R u112 Z2376 112),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z1027 82),(R u122 Z3190 122),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u96 Z1652 96),(R (R (R (R Z6823 u21 21) u52 52) u85 85) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2027⟩,⟨⟨Z383,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z383,Z383⟩,⟨(R u96 Z1232 96),Z3328,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1812 u97 97),(R (R Z6981 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R Z2134 u97 97)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10186 ok10186)
