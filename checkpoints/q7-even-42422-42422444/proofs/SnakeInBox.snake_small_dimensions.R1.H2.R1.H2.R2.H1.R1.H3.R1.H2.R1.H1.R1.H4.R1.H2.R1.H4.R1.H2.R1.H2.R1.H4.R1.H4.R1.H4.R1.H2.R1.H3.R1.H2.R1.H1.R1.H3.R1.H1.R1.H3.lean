import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s19229 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 137447141310497) (lf 90117) (lf 90117)) (node (lf 8120639529) (lf 1071965570347876374) (lf 8120639529) (lf 8120639529)) (lf 1777873) (lf 3473751)) (node (node (lf 7674638256168252850316) (lf 891787497708224520) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1450145) (lf 93463991844906) (lf 1450145) (lf 1450145)) (lf 9372026984762365821102) (lf 7896026213243641315372)) (node (node (lf 30239724216359) (lf 1071933684510769164) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232104534087) (lf 16509747268) (lf 52232104534087) (lf 52232104534087)) (lf 9372081034554964132026) (lf 9298122885732774887482)) (node (node (lf 131403519221927) (lf 93463052107796) (lf 131403519221927) (lf 131403519221927)) (lf 5973401685) (lf 3277079) (lf 141298653020182))) (node (node (node (lf 110512261243017) (lf 141303082745938) (lf 110512261243017) (lf 110512261243017)) (node (lf 138001394393259) (lf 1108015258624950294) (lf 138001394393259) (lf 138001394393259)) (lf 16040911015) (lf 3342703)) (node (node (lf 1252047979033067543) (lf 9002650696090946486284) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 118211393167559) (lf 134151828045866) (lf 118211393167559) (lf 118211393167559)) (lf 8389599349) (lf 7600959373956556062766)) (node (node (lf 12416524455) (lf 78069889155086) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125297862) (lf 134153707094086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826975227999) (lf 9372026966613175435342)) (node (node (lf 3288719377) (lf 111055641018388) (lf 3288719377) (lf 3288719377)) (lf 52232909905995) (lf 3195179) (lf 1157518573862993958))) (node (node (node (lf 81000834017446539126980612) (lf 1071986462344200300) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058205) (lf 1071947978161815590) (lf 12685058205) (lf 12685058205)) (lf 8389533805) (lf 3244411)) (node (node (lf 1532063) (lf 1107962482066112524) (lf 1532063) (lf 1532063)) (node (lf 118761216090248) (lf 13556596786) (lf 118761216090248) (lf 118761216090248)) (lf 69826975031351) (lf 9150666020136072118318)) (node (node (lf 128655344107691) (lf 891790796243107854) (lf 128655344107691) (lf 128655344107691)) (node (lf 16174948553) (lf 15972810834) (lf 16174948553) (lf 16174948553)) (lf 2105599) (lf 1157502079175065608)) (node (node (lf 32439284441139) (lf 1108015258624950292) (lf 32439284441139) (lf 32439284441139)) (lf 105181121517887267174711324) (lf 3391803) (lf 141298653085738))) (node (node (node (lf 43433863536651) (lf 9224002615577585745928) (lf 43433863536651) (lf 43433863536651)) (node (lf 12819226783) (lf 134151559610406) (lf 12819226783) (lf 12819226783)) (lf 1135037413930401964) (lf 9372026932528314974224)) (node (node (lf 14966579343) (lf 1125976880844259340) (lf 14966579343) (lf 14966579343)) (node (lf 44535388921869) (lf 1071965570347876420) (lf 44535388921869) (lf 44535388921869)) (lf 136905775554745) (lf 8043735279319965663286)) (node (node (lf 130304007577741) (lf 93461307113492) (lf 130304007577741) (lf 130304007577741)) (node (lf 134155184308437) (lf 137454926381166) (lf 134155184308437) (lf 134155184308437)) (lf 3514795) (lf 141296774299662)) (node (node (lf 65424633258023) (lf 1071950177184858134) (lf 65424633258023) (lf 65424633258023)) (lf 14967070927) (lf 3162443) (lf 1318962)))) (node (node (node (node (lf 4630585349) (lf 17248600134) (lf 4630585349) (lf 4630585349)) (node (lf 12416622761) (lf 1098989367538040854) (lf 12416622761) (lf 12416622761)) (lf 1712289) (lf 3178845)) (node (node (lf 46731190542357) (lf 111059801817096) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 1107978974740906026) (lf 46734412161093) (lf 46734412161093)) (lf 13577380161132188794928) (lf 9372026947921477763116)) (node (node (lf 161631833538599) (lf 135249326424076) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197523471) (lf 1126029657402867780) (lf 61028197523471) (lf 61028197523471)) (lf 114852675792889672658288700) (lf 8855365006862502707272)) (node (node (lf 131403384971431) (lf 1062942977795899412) (lf 131403384971431) (lf 131403384971431)) (lf 8120901705) (lf 3424537) (lf 17247649814))) (node (node (node (lf 109962438312073) (lf 141304022384722) (lf 109962438312073) (lf 109962438312073)) (node (lf 16845889723) (lf 7453250308979743342630) (lf 16845889723) (lf 16845889723)) (lf 1108016365720617126) (lf 3506545)) (node (node (lf 31337759301653) (lf 76969169551372) (lf 31337759301653) (lf 31337759301653)) (node (lf 126458200129735) (lf 9076870034442821681194) (lf 126458200129735) (lf 126458200129735)) (lf 139104933028083) (lf 8043708253324154880046)) (node (node (lf 828759099802173576) (lf 6272640660667535507470) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465229) (lf 9076861042636729712710) (lf 5436465229) (lf 5436465229)) (lf 140204578889919) (lf 9298140915524447191126)) (node (node (lf 7583703081) (lf 135247849619476) (lf 7583703081) (lf 7583703081)) (lf 138003542139083) (lf 3326251) (lf 1157536166049300518))) (node (node (node (lf 112711552966797) (lf 1157562559026380908) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228341791) (lf 111061815083046) (lf 4228341791) (lf 4228341791)) (lf 68727060930605) (lf 3375485)) (node (node (lf 119859250970780) (lf 91268860657676) (lf 119859250970780) (lf 119859250970780)) (node (lf 1486237360290627659) (lf 135247849734194) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 135805995245751) (lf 9371765743541136310324)) (node (node (lf 33538124898317) (lf 1098956382189158414) (lf 33538124898317) (lf 33538124898317)) (node (lf 185823505580115) (lf 1071986461069115474) (lf 185823505580115) (lf 185823505580115)) (lf 3162371) (lf 141296639574028)) (node (node (lf 1482805) (lf 91264028819478) (lf 1482805) (lf 1482805)) (lf 14832804045) (lf 3440961) (lf 11409825834))) (node (node (node (lf 113811198713999) (lf 9126969352) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564861) (lf 9076861025044543668262) (lf 1564861) (lf 1564861)) (lf 69826572574767) (lf 9372026936926361485336)) (node (node (lf 270361) (lf 9395798028) (lf 270361) (lf 270361)) (node (lf 100344827939109294114897932) (lf 13556596804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2056315) (lf 9298122883533751631926)) (node (node (lf 8707709976289488486540) (lf 129749620015124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587159) (lf 9076870070726705397868) (lf 48934106587159) (lf 48934106587159)) (lf 3211529) (lf 1157555955648282638)) (node (node (lf 135802505322663) (lf 108856349327382) (lf 135802505322663) (lf 135802505322663)) (lf 17114587343) (lf 3293515) (lf 141303619682354)))) (node (node (node (node (lf 1122313) (lf 1157562556476244038) (lf 1122313) (lf 1122313)) (node (lf 1531963) (lf 134148203888662) (lf 1531963) (lf 1531963)) (lf 1990891) (lf 3490145)) (node (node (lf 46732801122309) (lf 130851011411976) (lf 46732801122309) (lf 46732801122309)) (node (lf 5704884293) (lf 8707755008982864412714) (lf 5704884293) (lf 5704884293)) (lf 1153054011731837136) (lf 7600878309163263246382)) (node (node (lf 126455515512999) (lf 9076897039547911536652) (lf 126455515512999) (lf 126455515512999)) (node (lf 131405666967695) (lf 1126035154961088580) (lf 131405666967695) (lf 131405666967695)) (lf 139105067180221) (lf 9372081008709192351820)) (node (node (lf 131403384938639) (lf 1125993373518610452) (lf 131403384938639) (lf 131403384938639)) (lf 16711885015) (lf 3490079) (lf 141303082745878))) (node (node (node (lf 2885804043) (lf 15972966510) (lf 2885804043) (lf 2885804043)) (node (lf 8389107771) (lf 9002776811174164250662) (lf 8389107771) (lf 8389107771)) (lf 15906726059) (lf 3277175)) (node (node (lf 101165808427144) (lf 1062926485121302540) (lf 101165808427144) (lf 101165808427144)) (node (lf 40136939708425) (lf 557106) (lf 40136939708425) (lf 40136939708425)) (lf 1135043461982863540) (lf 8855392014166615818286)) (node (node (lf 1342097980676988938) (lf 9002758783581515202574) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7583965257) (lf 129755928952906) (lf 7583965257) (lf 7583965257)) (lf 9445881521099733975230) (lf 9372081014206750490710)) (node (node (lf 11879702673) (lf 1062960569982205972) (lf 11879702673) (lf 11879702673)) (lf 1126021967399051466) (lf 3506479) (lf 1062940782329954342))) (node (node (node (lf 112161730035853) (lf 1157562559563251828) (lf 112161730035853) (lf 112161730035853)) (node (lf 8523341871) (lf 9224281855247157641254) (lf 8523341871) (lf 8523341871)) (lf 7315497005) (lf 3473789)) (node (node (lf 10478164998020239958028) (lf 765688907970199564) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120410416455883) (lf 16509747250) (lf 120410416455883) (lf 120410416455883)) (lf 9372063017957968232630) (lf 9297996782744185028662)) (node (node (lf 130304007577771) (lf 9224263827654508593166) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995624981) (lf 1108019656671526994) (lf 51132995624981) (lf 51132995624981)) (lf 3260675) (lf 17248124940)) (node (node (lf 11363716799950966136852) (lf 1098969576328445974) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 6376087639) (lf 3547567) (lf 1157560355573907498))) (node (node (node (lf 927837191354318991) (lf 6272640657369000624136) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105535) (lf 93463052173354) (lf 2105535) (lf 2105535)) (lf 1648379043718479918) (lf 9371765730346996776988)) (node (node (lf 1319065) (lf 108861046964236) (lf 1319065) (lf 1319065)) (node (lf 130305886871693) (lf 671812) (lf 130305886871693) (lf 130305886871693)) (lf 69827243499579) (lf 9298140897932261146678)) (node (node (lf 25841409253391) (lf 765703198936973332) (lf 25841409253391) (lf 25841409253391)) (lf 65426780905495) (lf 3244303) (lf 91270269943828)) (node (node (lf 135252279746726) (lf 129749620391958) (lf 135252279746726) (lf 135252279746726)) (lf 1827033) (lf 3162451) (lf 1318980)))) (node (node (node (node (lf 9740061028098951421956) (lf 1157560357721391178) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 67624193450027) (lf 16509747222) (lf 67624193450027) (lf 67624193450027)) (lf 958533) (lf 3539301)) (node (node (lf 30238650343447) (lf 8781713103371979554824) (lf 30238650343447) (lf 30238650343447)) (node (lf 47834058006599) (lf 1062942977796227114) (lf 47834058006599) (lf 47834058006599)) (lf 16846332147) (lf 8855274920576303972398)) (node (node (lf 26940786663433) (lf 9529622542) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609439694991) (lf 13288226886) (lf 122609439694991) (lf 122609439694991)) (lf 9445872510601273245884) (lf 9298122896727891165262)) (node (node (lf 8781505959783715651726) (lf 409620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14564270233) (lf 3260711) (lf 141303619682326))) (node (node (node (lf 42333143965709) (lf 17248993398) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107741) (lf 91264968441894) (lf 8389107741) (lf 8389107741)) (lf 16846250187) (lf 3449251)) (node (node (lf 1302685) (lf 909804095509020684) (lf 1302685) (lf 1302685)) (node (lf 48933166948361) (lf 137447141310514) (lf 48933166948361) (lf 48933166948361)) (lf 2023543) (lf 9371909855430677545006)) (node (node (lf 129204361732267) (lf 93468018163726) (lf 129204361732267) (lf 129204361732267)) (node (lf 16174948559) (lf 137452510462026) (lf 16174948559) (lf 16174948559)) (lf 1056895) (lf 9372063014101892137072)) (node (node (lf 16174686381) (lf 16375513108) (lf 16174686381) (lf 16174686381)) (lf 6241820749) (lf 3277107) (lf 1157559255793827878))) (node (node (node (lf 43432789811215) (lf 630578717978099720) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325179) (lf 1107976775717765158) (lf 17114325179) (lf 17114325179)) (lf 139104396091565) (lf 7895918111459421437968)) (node (node (lf 1302559) (lf 76971317280780) (lf 1302559) (lf 1302559)) (node (lf 128656686547147) (lf 909835981346619460) (lf 128656686547147) (lf 128656686547147)) (lf 2039929) (lf 7822347328837284118582)) (node (node (lf 103915460059277) (lf 134149948997646) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 135255768875116) (lf 64327135043605) (lf 64327135043605)) (lf 3350935) (lf 1157516373229092878)) (node (node (lf 1499191) (lf 909820588183601174) (lf 1499191) (lf 1499191)) (lf 6376054863) (lf 3211591) (lf 141300532297778))) (node (node (node (lf 82209907429036952849055752) (lf 765686708007419912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105533) (lf 1062942977795964970) (lf 2105533) (lf 2105533)) (lf 140203773255855) (lf 7896026205547059920926)) (node (node (lf 1409192) (lf 8707773006888699510796) (lf 1409192) (lf 1409192)) (node (lf 990906280989769868) (lf 137447141425220) (lf 990906280989769868) (lf 990906280989769868)) (lf 138005018534075) (lf 9372080996614564446262)) (node (node (lf 91277957943850287122169870) (lf 11140382740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1108007568621101254) (lf 3195157) (lf 141303082745876)) (node (node (lf 3825655849) (lf 137447141310486) (lf 3825655849) (lf 3825655849)) (lf 1810649) (lf 3293523) (lf 130849266237473))))) (node (node (node (node (node (lf 17314168836) (lf 1157536168196784198) (lf 17314168836) (lf 17314168836)) (node (lf 8120639513) (lf 1126008766681628694) (lf 8120639513) (lf 8120639513)) (lf 2105561) (lf 3359067)) (node (node (lf 7674638256168252850312) (lf 909801896486141960) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105521) (lf 11409063978) (lf 2105521) (lf 2105521)) (lf 9372026984762097385646) (lf 9371765739143089799212)) (node (node (lf 1324087980348211239) (lf 1125976880844521484) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197556295) (lf 16778215492) (lf 61028197556295) (lf 61028197556295)) (lf 9298289549712696230074) (lf 9371909862027747311674)) (node (node (lf 131403519221903) (lf 909820588183601172) (lf 131403519221903) (lf 131403519221903)) (lf 5973401673) (lf 3293463) (lf 17247387670))) (node (node (node (lf 92369178460297) (lf 141303216980050) (lf 92369178460297) (lf 92369178460297)) (node (lf 16845873339) (lf 1126034055449444374) (lf 16845873339) (lf 16845873339)) (lf 16577781959) (lf 3408241)) (node (node (lf 1252047979033116695) (lf 9224011624975863758860) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 127008023109831) (lf 135251339690026) (lf 127008023109831) (lf 127008023109831)) (lf 68727597867093) (lf 8855337970971087274030)) (node (node (lf 11342766217) (lf 9529638926) (lf 11342766217) (lf 11342766217)) (node (lf 8191291231262545068174) (lf 135253218738246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 115457138711704186097745982) (lf 9372062995410194464846)) (node (node (lf 7583703087) (lf 5503483924) (lf 7583703087) (lf 7583703087)) (lf 67626341195859) (lf 3244331) (lf 141298384650278))) (node (node (node (lf 81000834017453136196747268) (lf 1108015258624950305) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16980091061) (lf 1098969576328691750) (lf 16980091061) (lf 16980091061)) (lf 7584194637) (lf 3277179)) (node (node (lf 1794207) (lf 6272640659568023879692) (lf 1794207) (lf 1794207)) (node (lf 1663051) (lf 1062960569982206002) (lf 1663051) (lf 1663051)) (lf 1684412239320891446) (lf 9298239972726016966702)) (node (node (lf 128655344124075) (lf 78070829056014) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027399313) (lf 16375513170) (lf 14027399313) (lf 14027399313)) (lf 2105597) (lf 88519813021704)) (node (node (lf 168228903354419) (lf 1126030756914511892) (lf 168228903354419) (lf 168228903354419)) (lf 14832853205) (lf 3350935) (lf 1157533967294447658))) (node (node (node (lf 43433863667727) (lf 639585918440816648) (lf 43433863667727) (lf 43433863667727)) (node (lf 17114325167) (lf 135251071254566) (lf 17114325167) (lf 17114325167)) (lf 1135039063399170220) (lf 9371648634557661675544)) (node (node (lf 999903581619609742) (lf 891789696731480076) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59928551710789) (lf 1098987168514752580) (lf 59928551710789) (lf 59928551710789)) (lf 1153058410315284664) (lf 9371900852629469298742)) (node (node (lf 12684992653) (lf 4563582996) (lf 12684992653) (lf 12684992653)) (node (lf 134155184308437) (lf 135256305746036) (lf 134155184308437) (lf 134155184308437)) (lf 3547567) (lf 10805690382)) (node (node (lf 65424633258007) (lf 1098971775351734294) (lf 65424633258007) (lf 65424633258007)) (lf 17114587355) (lf 3195211) (lf 2105394)))) (node (node (node (node (lf 1409392645) (lf 1157554859894734918) (lf 1409392645) (lf 1409392645)) (node (lf 16711622837) (lf 671766) (lf 16711622837) (lf 16711622837)) (lf 9445732885817342951584) (lf 3318163)) (node (node (lf 29138736029701) (lf 9127477256) (lf 29138736029701) (lf 29138736029701)) (node (lf 5167980613) (lf 1125993373518823466) (lf 5167980613) (lf 5167980613)) (lf 132507192107217) (lf 9372080991117006307372)) (node (node (lf 100617059377319) (lf 137448349712396) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929432590) (lf 1108016358136594500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 114852675792886373586534460) (lf 9371873840927309676616)) (node (node (lf 105015105904783) (lf 1071950177184858132) (lf 105015105904783) (lf 105015105904783)) (lf 8120901657) (lf 3391773) (lf 270358))) (node (node (node (lf 1006739467) (lf 15839010924) (lf 1006739467) (lf 1006739467)) (node (lf 16845856939) (lf 765703201621360678) (lf 16845856939) (lf 16845856939)) (lf 16040960235) (lf 3539313)) (node (node (lf 84628054252200188107210772) (lf 76970377510924) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 126458200178887) (lf 108856349327410) (lf 126458200178887) (lf 126458200178887)) (lf 139104664576181) (lf 9298086850338686091310)) (node (node (lf 1400875) (lf 747675608032788494) (lf 1400875) (lf 1400875)) (node (lf 5436465225) (lf 9224434995226674561094) (lf 5436465225) (lf 5436465225)) (lf 140204578824415) (lf 9371927891819419615318)) (node (node (lf 7583703057) (lf 137447141310484) (lf 7583703057) (lf 7583703057)) (lf 16846135515) (lf 3391789) (lf 141298384912422))) (node (node (node (lf 94568470151309) (lf 1157559260625666158) (lf 94568470151309) (lf 94568470151309)) (node (lf 8523341883) (lf 8707773021182350671910) (lf 8523341883) (lf 8523341883)) (lf 62129722466349) (lf 3391869)) (node (node (lf 1286173) (lf 8707610877302113878028) (lf 1286173) (lf 1286173)) (node (lf 1486230763086635018) (lf 15838576690) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140204310192311) (lf 9372026952319524274228)) (node (node (lf 59926403964941) (lf 1107963581578117134) (lf 59926403964941) (lf 59926403964941)) (node (lf 185823505596499) (lf 1108015258624950354) (lf 185823505596499) (lf 185823505596499)) (lf 3195139) (lf 76971317141516)) (node (node (lf 31339638579221) (lf 91264968343574) (lf 31339638579221) (lf 31339638579221)) (lf 16980353237) (lf 3473729) (lf 17248370730))) (node (node (node (lf 95668115996815) (lf 74771354271752) (lf 95668115996815) (lf 95668115996815)) (node (lf 1564857) (lf 9224434977634488516646) (lf 1564857) (lf 1564857)) (lf 62129856700463) (lf 9372062965723380514840)) (node (node (lf 270353) (lf 1071933684510654476) (lf 270353) (lf 270353)) (node (lf 130306155323595) (lf 1071967769371164740) (lf 130306155323595) (lf 130306155323595)) (lf 69827377979483) (lf 9371909859828724056118)) (node (node (lf 1433647) (lf 130849265860628) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 9224480052113669275756) (lf 65426781003847) (lf 65426781003847)) (lf 3178765) (lf 1157560353694859278)) (node (node (lf 104465954168998) (lf 111055641018390) (lf 104465954168998) (lf 104465954168998)) (lf 1056861) (lf 3342667) (lf 141303753916466)))) (node (node (node (node (lf 22541666230281) (lf 13557309514) (lf 22541666230281) (lf 22541666230281)) (node (lf 33539064487979) (lf 15838576662) (lf 33539064487979) (lf 33539064487979)) (lf 16242262246) (lf 3514795)) (node (node (lf 10182981046451145187332) (lf 134149546344456) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 5704818693) (lf 9224263843047671382058) (lf 5704818693) (lf 5704818693)) (lf 1153054011731607728) (lf 7896026214343152943150)) (node (node (lf 126456052383911) (lf 9224470992137856385036) (lf 126456052383911) (lf 126456052383911)) (node (lf 122609439695047) (lf 111063962566726) (lf 122609439695047) (lf 122609439695047)) (lf 9445872513900345131196) (lf 8043744299713359953998)) (node (node (lf 131404458745999) (lf 4563812372) (lf 131404458745999) (lf 131404458745999)) (lf 14564368585) (lf 3522847) (lf 130852689133590))) (node (node (node (lf 5033287691) (lf 17248927854) (lf 5033287691) (lf 5033287691)) (node (lf 4094074909) (lf 9076563787469136674854) (lf 4094074909) (lf 4094074909)) (lf 16846282987) (lf 3309943)) (node (node (lf 118759605141657) (lf 1098955282677137420) (lf 118759605141657) (lf 118759605141657)) (node (lf 44535120453641) (lf 130849266237490) (lf 44535120453641) (lf 44535120453641)) (lf 1117027414004367540) (lf 9371900848231422787630)) (node (node (lf 1342104577746755594) (lf 9224119712466432475150) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7583965201) (lf 130855440597066) (lf 7583965201) (lf 7583965201)) (lf 9445881521099197104318) (lf 9298239996915272777818)) (node (node (lf 16174686383) (lf 671764) (lf 16174686383) (lf 16174686383)) (lf 6241869901) (lf 3162419) (lf 1157554857747251238))) (node (node (node (lf 918828892453732493) (lf 1157562559697469558) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8523341855) (lf 11140743206) (lf 8523341855) (lf 8523341855)) (lf 68726792233005) (lf 3383707)) (node (node (lf 85837127663781805736230924) (lf 93467883945996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314784459) (lf 16778215474) (lf 129207314784459) (lf 129207314784459)) (lf 9150697582724241866934) (lf 9371846809433940754486)) (node (node (lf 12684992683) (lf 9530130446) (lf 12684992683) (lf 12684992683)) (node (lf 64327135158341) (lf 1126034055449444434) (lf 64327135158341) (lf 64327135158341)) (lf 3293443) (lf 1157554856002420748)) (node (node (lf 16443187381) (lf 1125991174495322134) (lf 16443187381) (lf 16443187381)) (lf 6376087631) (lf 3178821) (lf 1157562554597195818))) (node (node (node (lf 113261375897743) (lf 747672309497905160) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548473) (lf 909820588183666730) (lf 1548473) (lf 1548473)) (lf 1648386740299874350) (lf 9371900838335818137628)) (node (node (lf 1319057) (lf 9002902897670079692812) (lf 1319057) (lf 1319057)) (node (lf 130306155323533) (lf 129749620506692) (lf 130306155323533) (lf 130306155323533)) (lf 1702429936701104186) (lf 9371927874227233570870)) (node (node (lf 61026049810471) (lf 91264028819476) (lf 61026049810471) (lf 61026049810471)) (lf 103367511432038939215052822) (lf 3293455) (lf 10804936724)) (node (node (lf 1107989974287311014) (lf 130849266237462) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1827025) (lf 3195219) (lf 1056836)))) (node (node (node (node (lf 9740205152083120300036) (lf 1157562556744679498) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 67623924949035) (lf 16778215446) (lf 67623924949035) (lf 67623924949035)) (lf 195720855257156) (lf 3342701)) (node (node (lf 47830836387863) (lf 639588114242846732) (lf 47830836387863) (lf 47830836387863)) (node (lf 179225630408775) (lf 1098971775352061994) (lf 179225630408775) (lf 179225630408775)) (lf 16846348531) (lf 9150422825756193669166)) (node (node (lf 31338833174537) (lf 1062927584632930318) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 1126008766681727046) (lf 131405532717199) (lf 131405532717199)) (lf 2089087) (lf 9371909873022863589454)) (node (node (lf 8781505959783715618958) (lf 129749620244500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1794139) (lf 3309863) (lf 141303753916438))) (node (node (node (lf 42334217707533) (lf 16778535034) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685107381) (lf 11140481062) (lf 12685107381) (lf 12685107381)) (lf 16846250155) (lf 3539321)) (node (node (lf 12550660253) (lf 76971317051404) (lf 12550660253) (lf 12550660253)) (node (lf 114912455614601) (lf 108857154650162) (lf 114912455614601) (lf 114912455614601)) (lf 69827109511255) (lf 8855419035764380090414)) (node (node (lf 129205167038635) (lf 9076563774274997141518) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027432137) (lf 9076861044835752968266) (lf 14027432137) (lf 14027432137)) (lf 1056893) (lf 9372081028500401651824)) (node (node (lf 11879653521) (lf 16509747220) (lf 11879653521) (lf 11879653521)) (lf 8389369941) (lf 3309875) (lf 1157560355305472038))) (node (node (node (lf 43433863553039) (lf 630578719186059272) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292335) (lf 1125991174495682598) (lf 12819292335) (lf 12819292335)) (lf 1135039063399416012) (lf 7822203192758487072784)) (node (node (lf 10551960982613844549654) (lf 9395650572) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 128657491853515) (lf 108857154650180) (lf 128657491853515) (lf 128657491853515)) (lf 113643749955258445950812216) (lf 7896134305132256542774)) (node (node (lf 130303739125901) (lf 135249460641806) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400518164) (lf 137454792163436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3416479) (lf 1157518572252381198)) (node (node (lf 31339772796967) (lf 93463991631894) (lf 31339772796967) (lf 31339772796967)) (lf 6375989279) (lf 3260743) (lf 5503336481))) (node (node (node (lf 79724190736521) (lf 93467615510536) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515697) (lf 1071950177184923690) (lf 1515697) (lf 1515697)) (lf 9372026984762366017742) (lf 9372026940224896368670)) (node (node (lf 1474728) (lf 8781559983183671934988) (lf 1474728) (lf 1474728)) (node (lf 1062970472298815628) (lf 15838576708) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 9372081034555501134042) (lf 9371864826031473524794)) (node (node (lf 97318524510375) (lf 1062940778772611092) (lf 97318524510375) (lf 97318524510375)) (lf 122060287959238) (lf 3277077) (lf 141303619682324)) (node (node (lf 8120639543) (lf 909835981346619414) (lf 8120639543) (lf 8120639543)) (lf 1810641) (lf 3342675) (lf 141303216980036))))) (node (node (node (node (node (lf 872488965) (lf 141300532396102) (lf 872488965) (lf 872488965)) (node (lf 12416639157) (lf 13556596758) (lf 12416639157) (lf 12416639157)) (lf 1777825) (lf 3391835)) (node (node (lf 7674638256168252833928) (lf 9127362568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105505) (lf 1071950177185071146) (lf 2105505) (lf 2105505)) (lf 9372022478413690945710) (lf 7896134299634698403884)) (node (node (lf 161631296618535) (lf 129751768203276) (lf 161631296618535) (lf 161631296618535)) (node (lf 43435743043599) (lf 1071986461069115460) (lf 43435743043599) (lf 43435743043599)) (lf 9372076526007534436538) (lf 8855419042361449857082)) (node (node (lf 105015105904807) (lf 93463991631892) (lf 105015105904807) (lf 105015105904807)) (lf 8120901719) (lf 3326231) (lf 141300532297750))) (node (node (node (lf 109961364504713) (lf 141303619682386) (lf 109961364504713) (lf 109961364504713)) (node (lf 12819325099) (lf 765703200681836582) (lf 12819325099) (lf 12819325099)) (lf 16577781927) (lf 3457393)) (node (node (lf 1253401) (lf 76967290503180) (lf 1253401) (lf 1253401)) (node (lf 1035945575865450695) (lf 137450362978346) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 68727597867061) (lf 9371846805035894243374)) (node (node (lf 11879653513) (lf 1062927584632946702) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125297806) (lf 137452242026566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 115457138711701987074490430) (lf 9372026969911710318676)) (node (node (lf 3288702993) (lf 557076) (lf 3288702993) (lf 3288702993)) (lf 67626072694859) (lf 3260715) (lf 1157533967026012198))) (node (node (node (lf 95118293082253) (lf 1108015259363229804) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992669) (lf 1107976775717650470) (lf 12684992669) (lf 12684992669)) (lf 7584194605) (lf 3309947)) (node (node (lf 14698373279) (lf 7453232280287582666764) (lf 14698373279) (lf 14698373279)) (node (lf 50033081294923) (lf 671794) (lf 50033081294923) (lf 50033081294923)) (lf 1684415537855774774) (lf 9372026949020989390894)) (node (node (lf 1417261) (lf 9530015758) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 16509747282) (lf 16174948497) (lf 16174948497)) (lf 2105593) (lf 10805641224)) (node (node (lf 168229171789875) (lf 1108019656671526932) (lf 168229171789875) (lf 168229171789875)) (lf 14832853197) (lf 3375425) (lf 1157536166317735978))) (node (node (node (lf 9961448981879765196810) (lf 74771354255368) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 466993) (lf 137450094542886) (lf 466993) (lf 466993)) (lf 1957999) (lf 9371765728147973521432)) (node (node (lf 270367) (lf 909804095509397516) (lf 270367) (lf 270367)) (node (lf 42336231399437) (lf 1107994367903711300) (lf 42336231399437) (lf 42336231399437)) (lf 1153058410315055288) (lf 8043744286519220420662)) (node (node (lf 15906349229) (lf 5503107092) (lf 15906349229) (lf 15906349229)) (node (lf 1761367) (lf 137455329034356) (lf 1761367) (lf 1761367)) (lf 3383707) (lf 17248141326)) (node (node (lf 65424633159703) (lf 4563812374) (lf 65424633159703) (lf 65424633159703)) (lf 14967038159) (lf 3244363) (lf 141303082745906)))) (node (node (node (node (lf 4630618117) (lf 1157555959406379078) (lf 4630618117) (lf 4630618117)) (node (lf 12416524441) (lf 129749620506646) (lf 12416524441) (lf 12416524441)) (lf 1925351) (lf 3375457)) (node (node (lf 46730922074117) (lf 1125974681821265928) (lf 46730922074117) (lf 46730922074117)) (node (lf 5704851525) (lf 891806190211219498) (lf 5704851525) (lf 5704851525)) (lf 132507192107185) (lf 8855247898978539700270)) (node (node (lf 127005875364007) (lf 8781713105571002810380) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300559) (lf 1126030756914511940) (lf 114912858300559) (lf 114912858300559)) (lf 139105067245805) (lf 9372026963314640552008)) (node (node (lf 131403384971407) (lf 1098971775351734292) (lf 131403384971407) (lf 131403384971407)) (lf 14564384981) (lf 3359007) (lf 1318934))) (node (node (node (lf 2885787659) (lf 17248911468) (lf 2885787659) (lf 2885787659)) (node (lf 1126004373065261226) (lf 93469628776486) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 16846266603) (lf 3211639)) (node (node (lf 84628054252200188107210760) (lf 76971317035020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1646665) (lf 111055641018418) (lf 1646665) (lf 1646665)) (lf 139104933028021) (lf 9371873826633658515502)) (node (node (lf 32438747488267) (lf 91268994875406) (lf 32438747488267) (lf 32438747488267)) (node (lf 7583965263) (lf 13556662346) (lf 7583965263) (lf 7583965263)) (lf 140204578824383) (lf 9372026971011221946454)) (node (node (lf 11879702701) (lf 13288128532) (lf 11879702701) (lf 11879702701)) (lf 138003676356811) (lf 3457325) (lf 11141390374))) (node (node (node (lf 112160656195725) (lf 1157560360137310318) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228309023) (lf 9002920926362240368678) (lf 4228309023) (lf 4228309023)) (lf 8389501005) (lf 3416479)) (node (node (lf 51129237020685) (lf 765688905822715916) (lf 51129237020685) (lf 51129237020685)) (node (lf 1486237360156401674) (lf 15972810802) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 9372063017957968363734) (lf 7896044233139708969014)) (node (node (lf 11068532865974057410572) (lf 1125977980356034574) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1744981) (lf 1099009158747635794) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 76974471659532)) (node (node (lf 33538661834773) (lf 11140382742) (lf 33538661834773) (lf 33538661834773)) (lf 16980353229) (lf 3506497) (lf 1157555957527330858))) (node (node (node (lf 113260302041231) (lf 74772293795848) (lf 113260302041231) (lf 113260302041231)) (node (lf 1564849) (lf 9076897053841562697766) (lf 1564849) (lf 1564849)) (lf 69826438094895) (lf 9372080980121890029592)) (node (node (lf 1319071) (lf 1107962482066489356) (lf 1319071) (lf 1319071)) (node (lf 114912724082829) (lf 1098989367538040900) (lf 114912724082829) (lf 114912724082829)) (lf 69827377979451) (lf 8855419040162426601526)) (node (node (lf 26941189349415) (lf 134148203397140) (lf 26941189349415) (lf 26941189349415)) (lf 47834326425623) (lf 3244301) (lf 1157562552718147598)) (node (node (lf 1107989974287311014) (lf 5503483926) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 106390194915959185433296928) (lf 3490125) (lf 141304022384690)))) (node (node (node (node (lf 40133852274697) (lf 17248632906) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638576115755) (lf 15972810774) (lf 34638576115755) (lf 34638576115755)) (lf 958573) (lf 3539297)) (node (node (lf 10182981059645284720644) (lf 135249057988616) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11953868503918762827780) (lf 111062083518506) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1153054011597390000) (lf 9150404811357684154414)) (node (node (lf 126456052433063) (lf 9224479999337111142412) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405532717255) (lf 9002920943954426413126) (lf 131405532717255) (lf 131405532717255)) (lf 9445872513900345000124) (lf 8855401038958056620110)) (node (node (lf 7010555477762724118670) (lf 111055640870932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16711885013) (lf 3211559) (lf 141303216979990))) (node (node (node (lf 5033517067) (lf 17248977012) (lf 5033517067) (lf 5033517067)) (node (lf 8389107765) (lf 9224137740059081523238) (lf 8389107765) (lf 8389107765)) (lf 16040943819) (lf 3408249)) (node (node (lf 972878685320454280) (lf 1125976880844013580) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 48933166964745) (lf 134148203774002) (lf 48933166964745) (lf 48933166964745)) (lf 1135041812513849524) (lf 8855401021365870575662)) (node (node (lf 1342104577880973322) (lf 765690006542303246) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027448525) (lf 134153975529546) (lf 14027448525) (lf 14027448525)) (lf 9445881518900173848766) (lf 9372026973210245202010)) (node (node (lf 11879686313) (lf 15838576660) (lf 11879686313) (lf 11879686313)) (lf 8389369947) (lf 3195187) (lf 1157555957258895398))) (node (node (node (lf 1171471) (lf 5239505895649074839560) (lf 1171471) (lf 1171471)) (node (lf 12819325111) (lf 1062940778772971558) (lf 12819325111) (lf 12819325111)) (lf 13429788193594314162220) (lf 3441023)) (node (node (lf 14832345229) (lf 76970377756684) (lf 14832345229) (lf 14832345229)) (node (lf 129207314800843) (lf 1071986461069115442) (lf 129207314800843) (lf 129207314800843)) (lf 9372063017957162926262) (lf 7896125297933001785398)) (node (node (lf 11611234445) (lf 129751902421006) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 130857722298476) (lf 46734814781461) (lf 46734814781461)) (lf 3318163) (lf 1157555955514064908)) (node (node (lf 16443220149) (lf 93463052107798) (lf 16443220149) (lf 16443220149)) (lf 8523604059) (lf 3260741) (lf 4563812385))) (node (node (node (lf 1187857) (lf 747672310437429256) (lf 1187857) (lf 1187857)) (node (lf 1548465) (lf 93463991697450) (lf 1548465) (lf 1548465)) (lf 140203773452495) (lf 9371909845535072895004)) (node (node (lf 12148121769) (lf 9076689873965052117004) (lf 12148121769) (lf 12148121769)) (node (lf 130306960629901) (lf 130849266352196) (lf 130306960629901) (lf 130306960629901)) (lf 1702428837122097210) (lf 9372026953419035902006)) (node (node (lf 61026049810447) (lf 909818389160312852) (lf 61026049810447) (lf 61026049810447)) (lf 135804250415303) (lf 3408145) (lf 17247649812)) (node (node (lf 135252682399910) (lf 134148203773974) (lf 135252682399910) (lf 135252682399910)) (lf 2105567) (lf 3227987) (lf 2105412)))) (node (node (node (node (lf 9740205152083657170948) (lf 1318994) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11585104751533025091626) (lf 1071986461069115414) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 16577847527) (lf 3285391)) (node (node (lf 47832447000599) (lf 639588117464072204) (lf 47832447000599) (lf 47832447000599)) (node (lf 179226167279687) (lf 129753781469226) (lf 179226167279687) (lf 179226167279687)) (lf 137455464251635) (lf 9297996778346138517550)) (node (node (lf 1333096279248805926) (lf 1071934784021889038) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 122609439662223) (lf 129755660517446) (lf 122609439662223) (lf 122609439662223)) (lf 69827243729007) (lf 8855419053356566134862)) (node (node (lf 3288719405) (lf 137447141163028) (lf 3288719405) (lf 3288719405)) (lf 51133398278219) (lf 3326247) (lf 141304022384662))) (node (node (node (lf 42334217805837) (lf 17249026170) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685107373) (lf 91264968589350) (lf 12685107373) (lf 12685107373)) (lf 15772246187) (lf 3187075)) (node (node (lf 1532061) (lf 9395421196) (lf 1532061) (lf 1532061)) (node (lf 119310502125705) (lf 13288128562) (lf 119310502125705) (lf 119310502125705)) (lf 69827109511223) (lf 9298140893534214635566)) (node (node (lf 102266259734699) (lf 9529868302) (lf 102266259734699) (lf 102266259734699)) (node (lf 16174948557) (lf 9076897073632771997770) (lf 16174948557) (lf 16174948557)) (lf 1056889) (lf 9372081032898448162936)) (node (node (lf 16174686377) (lf 16778215444) (lf 16174686377) (lf 16174686377)) (lf 8389369933) (lf 3326259) (lf 1157562554328760358))) (node (node (node (lf 25840603750411) (lf 630578720125583368) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819292319) (lf 129753513033766) (lf 12819292319) (lf 12819292319)) (lf 1135039063399415980) (lf 7896026197850478526480)) (node (node (lf 10551960982613844549646) (lf 1071933684510507020) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 128657491869899) (lf 13288128580) (lf 128657491869899) (lf 128657491869899)) (lf 13872528070710125068344) (lf 8855364996966898057270)) (node (node (lf 11879686285) (lf 137448483930126) (lf 11879686285) (lf 11879686285)) (node (lf 134155184308437) (lf 134156391448686) (lf 134155184308437) (lf 134155184308437)) (lf 3449251) (lf 141296774037518)) (node (node (lf 34638307680295) (lf 11408850966) (lf 34638307680295) (lf 34638307680295)) (lf 8523603999) (lf 3293511) (lf 8657715250))) (node (node (node (lf 97316511015053) (lf 74771354501128) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515681) (lf 891806189405896746) (lf 1515681) (lf 1515681)) (lf 9372026984762366017710) (lf 9371765736944066543656)) (node (node (lf 1474732) (lf 9224281840953506480140) (lf 1474732) (lf 1474732)) (node (lf 1695823) (lf 15972810820) (lf 1695823) (lf 1695823)) (lf 9372081034555501134010) (lf 7896134307331279798330)) (node (node (lf 97318524510351) (lf 1098969576328445972) (lf 97318524510351) (lf 97318524510351)) (lf 135254830153943) (lf 3293461) (lf 91270269943830)) (node (node (lf 3825639449) (lf 13288128534) (lf 3825639449) (lf 3825639449)) (lf 2105565) (lf 3424597) (lf 135247849619489))))) (node (node (node (node (node (lf 1409359877) (lf 13288874054) (lf 1409359877) (lf 1409359877)) (node (lf 12416639145) (lf 1062960569982205974) (lf 12416639145) (lf 12416639145)) (lf 2105553) (lf 3490139)) (node (node (lf 29139004497941) (lf 1125974681821151240) (lf 29139004497941) (lf 29139004497941)) (node (lf 9445588753034933305504) (lf 1098971775351947306) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 13577380161132323012656) (lf 9371900847131911159852)) (node (node (lf 161631833489447) (lf 130851279847436) (lf 161631833489447) (lf 161631833489447)) (node (lf 61028197556239) (lf 1108015258624950340) (lf 61028197556239) (lf 61028197556239)) (lf 2072701) (lf 9372026955618059157562)) (node (node (lf 96218744414351) (lf 11408850964) (lf 96218744414351) (lf 96218744414351)) (lf 8120901717) (lf 3408153) (lf 141300800765974))) (node (node (node (lf 109962438246537) (lf 141303753916498) (lf 109962438246537) (lf 109962438246537)) (node (lf 138001528610987) (lf 7305676356389798494246) (lf 138001528610987) (lf 138001528610987)) (lf 15503777959) (lf 3482023)) (node (node (lf 13745439023113) (lf 765688905285664780) (lf 13745439023113) (lf 13745439023113)) (node (lf 126457663258823) (lf 9076861027243566923818) (lf 126457663258823) (lf 126457663258823)) (lf 8389566517) (lf 7896134300734210031662)) (node (node (lf 12416524425) (lf 1098956382188781582) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125265038) (lf 9003074066341757288518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140204578889967) (lf 9372081013107238862932)) (node (node (lf 7583703085) (lf 130849266237460) (lf 7583703085) (lf 7583703085)) (lf 12765696389844770185290) (lf 3309867) (lf 909818394999078950))) (node (node (node (lf 112711552868493) (lf 1157560360003092588) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091053) (lf 108862791794726) (lf 16980091053) (lf 16980091053)) (lf 68727060930637) (lf 3342715)) (node (node (lf 1794235) (lf 747674509460684812) (lf 1794235) (lf 1794235)) (node (lf 50032947060747) (lf 130849266352178) (lf 50032947060747) (lf 50032947060747)) (lf 140204310421719) (lf 9372062977818008420398)) (node (node (lf 26941055131661) (lf 1071934784022282254) (lf 26941055131661) (lf 26941055131661)) (node (lf 185823237144659) (lf 16778215506) (lf 185823237144659) (lf 185823237144659)) (lf 2105585) (lf 17248092168)) (node (node (lf 168229171806259) (lf 765703198936973334) (lf 168229171806259) (lf 168229171806259)) (lf 16980353243) (lf 3408193) (lf 141298653347882))) (node (node (node (lf 9961593105863934074890) (lf 74772293779464) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 96718788214909369626001440) (lf 9003074048749571244070) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69826572574799) (lf 9371909843336049639448)) (node (node (lf 270365) (lf 76971317428236) (lf 270365) (lf 270365)) (node (lf 59928551710733) (lf 1126008766681628740) (lf 59928551710733) (lf 59928551710733)) (lf 1153058410180837560) (lf 8855401025763917086774)) (node (node (lf 15906218125) (lf 180244) (lf 15906218125) (lf 15906218125)) (node (lf 48934106587207) (lf 137455463252086) (lf 48934106587207) (lf 48934106587207)) (lf 3178761) (lf 1157554856136638478)) (node (node (lf 135802102669479) (lf 409622) (lf 135802102669479) (lf 135802102669479)) (lf 17114587351) (lf 3260747) (lf 141303216980018)))) (node (node (node (node (lf 4630683653) (lf 1157560357452955718) (lf 4630683653) (lf 4630683653)) (node (lf 16711622825) (lf 130849266352150) (lf 16711622825) (lf 16711622825)) (lf 1990887) (lf 3408225)) (node (node (lf 46732801155093) (lf 129751499767816) (lf 46732801155093) (lf 46732801155093)) (node (lf 4899512325) (lf 108863060230186) (lf 4899512325) (lf 4899512325)) (lf 132507191877809) (lf 9371756733043346669614)) (node (node (lf 100067236446375) (lf 9224434963340837355532) (lf 100067236446375) (lf 100067236446375)) (node (lf 131405666967751) (lf 1126034055449444420) (lf 131405666967751) (lf 131405666967751)) (lf 139105067245757) (lf 9372026965513663807564)) (node (node (lf 105015105872015) (lf 1107978974740693012) (lf 105015105872015) (lf 105015105872015)) (lf 14564384969) (lf 3408159) (lf 2105366))) (node (node (node (lf 5033271307) (lf 15972810785) (lf 5033271307) (lf 5033271307)) (node (lf 4094124085) (lf 8707628905994274553894) (lf 4094124085) (lf 4094124085)) (lf 15906726091) (lf 3252619)) (node (node (lf 84628054252200188107194376) (lf 9395404812) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 48933166964805) (lf 5503483954) (lf 48933166964805) (lf 48933166964805)) (lf 1135043461982863572) (lf 8043735274921919152174)) (node (node (lf 1342104577880981547) (lf 8707610878401625505806) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965261) (lf 1062960569982271562) (lf 7583965261) (lf 7583965261)) (lf 9445881521099734106334) (lf 9372062999808240975958)) (node (node (lf 11879702697) (lf 13556596756) (lf 11879702697) (lf 11879702697)) (lf 16846119115) (lf 3506477) (lf 17248337958))) (node (node (node (lf 112161729937549) (lf 1157562559160598638) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228243487) (lf 9076707902657212792870) (lf 4228243487) (lf 4228243487)) (lf 8389500973) (lf 3441021)) (node (node (lf 10478164998020239958036) (lf 765688907030675468) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1486237360290619402) (lf 16375513138) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 9372063017957968363702) (lf 8043618185729653817398)) (node (node (lf 11879686315) (lf 108861181181966) (lf 11879686315) (lf 11879686315)) (node (lf 48933972369429) (lf 1126030756914511954) (lf 48933972369429) (lf 48933972369429)) (lf 3227907) (lf 10805673996)) (node (node (lf 64324987412501) (lf 1062940778772611094) (lf 64324987412501) (lf 64324987412501)) (lf 16980353181) (lf 3522881) (lf 1157559256062263338))) (node (node (node (lf 113261375783055) (lf 9126985736) (lf 113261375783055) (lf 113261375783055)) (node (lf 1564833) (lf 9224480013630762303526) (lf 1564833) (lf 1564833)) (lf 1648386740367253550) (lf 7822203199355556839452)) (node (node (lf 1319069) (lf 1125976880844406796) (lf 1319069) (lf 1319069)) (node (lf 121509793849485) (lf 1126010965704917060) (lf 121509793849485) (lf 121509793849485)) (lf 68727731871803) (lf 9150566945342316298294)) (node (node (lf 34637770743847) (lf 137447140933652) (lf 34637770743847) (lf 34637770743847)) (lf 65426781003799) (lf 3211535) (lf 10804707348)) (node (node (lf 135252682408119) (lf 557078) (lf 135252682408119) (lf 135252682408119)) (lf 1827037) (lf 3457359) (lf 557089)))) (node (node (node (node (lf 40134926082057) (lf 1157555959674814538) (lf 40134926082057) (lf 40134926082057)) (node (lf 67624193450035) (lf 16375513110) (lf 67624193450035) (lf 67624193450035)) (lf 892997) (lf 3506533)) (node (node (lf 10182981059645553156100) (lf 137448081276936) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1630279) (lf 11409178666) (lf 1630279) (lf 1630279)) (lf 16577896691) (lf 7600896323561772761134)) (node (node (lf 1384489) (lf 78069889138702) (lf 1384489) (lf 1384489)) (node (lf 113813078204559) (lf 9076707920249398837318) (lf 113813078204559) (lf 113813078204559)) (lf 9445872513899808129212) (lf 9150548944137946316878)) (node (node (lf 8781505959783715651750) (lf 5503336468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564368537) (lf 3227943) (lf 134151224066070))) (node (node (node (lf 1155085) (lf 16510099574) (lf 1155085) (lf 1155085)) (node (lf 8389107757) (lf 91264028917798) (lf 8389107757) (lf 8389107757)) (lf 16040943787) (lf 3424633)) (node (node (lf 972878685320454280) (lf 76970377527308) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 44535120437257) (lf 135247849619506) (lf 44535120437257) (lf 44535120437257)) (lf 1135043461982617780) (lf 9150548926545760272430)) (node (node (lf 102816082665643) (lf 765690007481827342) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448521) (lf 135253487173706) (lf 14027448521) (lf 14027448521)) (lf 2105473) (lf 9372063002007264231514)) (node (node (lf 11879686289) (lf 15972810772) (lf 11879686289) (lf 11879686289)) (lf 6241869853) (lf 3227955) (lf 1098969579348983846))) (node (node (node (lf 25840603766799) (lf 630578715964833800) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 1098969576328806438) (lf 12819325103) (lf 12819325103)) (lf 139104396091627) (lf 3539327)) (node (node (lf 990895282853224588) (lf 909804095509250060) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 119860593524939) (lf 1099009158747635762) (lf 119860593524939) (lf 119860593524939)) (lf 9372058511608756486326) (lf 9371864823832450269238)) (node (node (lf 15906218155) (lf 130851414065166) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158293) (lf 134156257230956) (lf 64327135158293) (lf 64327135158293)) (lf 3326211) (lf 1157560353560641548)) (node (node (lf 134153036562613) (lf 891806189405683734) (lf 134153036562613) (lf 134153036562613)) (lf 6376087583) (lf 3342661) (lf 8657600562))) (node (node (node (lf 9346855575561) (lf 8707610875103090622472) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548449) (lf 11408916522) (lf 1548449) (lf 1548449)) (lf 131407143362735) (lf 9372026939125384740892)) (node (node (lf 12081004712) (lf 111060070252556) (lf 12081004712) (lf 12081004712)) (node (lf 1062970472298815690) (lf 134148203888708) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1702429936633724986) (lf 9372062982216054931510)) (node (node (lf 61026049777679) (lf 91264968343572) (lf 61026049777679) (lf 61026049777679)) (lf 135804653068487) (lf 3178773) (lf 2105364)) (node (node (lf 3825655861) (lf 135247849619478) (lf 3825655861) (lf 3825655861)) (lf 1826977) (lf 3277139) (lf 141303082745924)))) (node (node (node (node (lf 110512261177481) (lf 2105426) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685107371) (lf 1099008059235991574) (lf 12685107371) (lf 12685107371)) (lf 16040911047) (lf 3309935)) (node (node (lf 1252047977422454807) (lf 78074720927756) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 179226167328839) (lf 130853293113386) (lf 179226167328839) (lf 179226167328839)) (lf 2007157) (lf 9371783754641110941742)) (node (node (lf 11879653543) (lf 1098956382188765198) (lf 11879653543) (lf 11879653543)) (node (lf 131405532684431) (lf 130855172161606) (lf 131405532684431) (lf 131405532684431)) (lf 69827243728991) (lf 9371927887421373104206)) (node (node (lf 3288719401) (lf 108856349327380) (lf 3288719401) (lf 3288719401)) (lf 67626206978131) (lf 3522857) (lf 765703206922960934))) (node (node (node (lf 80999653353768227677749252) (lf 1071986461069115425) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685058221) (lf 11140628518) (lf 12685058221) (lf 12685058221)) (lf 1941613) (lf 3219847)) (node (node (lf 1794205) (lf 1062926485121318924) (lf 1794205) (lf 1794205)) (node (lf 118761216090310) (lf 111056177938482) (lf 118761216090310) (lf 118761216090310)) (lf 66528440148023) (lf 9371927869829187059758)) (node (node (lf 128654538801323) (lf 1071934784022134798) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027432081) (lf 15838576722) (lf 14027432081) (lf 14027432081)) (lf 1056881) (lf 141300532297761)) (node (node (lf 16174686353) (lf 1071986461069115412) (lf 16174686353) (lf 16174686353)) (lf 8389369885) (lf 3391797) (lf 93469293297706))) (node (node (node (lf 43432789794827) (lf 76974940848136) (lf 43432789794827) (lf 43432789794827)) (node (lf 17114325175) (lf 130853024677926) (lf 17114325175) (lf 17114325175)) (lf 1080994218401956012) (lf 9371765723749927010320)) (node (node (lf 12819095695) (lf 1107962482066341900) (lf 12819095695) (lf 12819095695)) (node (lf 1679437) (lf 1062958370958917700) (lf 1679437) (lf 1679437)) (lf 136905775554777) (lf 9150512902146787754038)) (node (node (lf 15906250925) (lf 9076861011850404134926) (lf 15906250925) (lf 15906250925)) (node (lf 14765719765) (lf 135255903092846) (lf 14765719765) (lf 14765719765)) (lf 3482023) (lf 1157536164438687758)) (node (node (lf 30239992635415) (lf 1062942977795899414) (lf 30239992635415) (lf 30239992635415)) (lf 14967070935) (lf 3342663) (lf 17247649842))) (node (node (node (lf 114908697043081) (lf 74772294025224) (lf 114908697043081) (lf 114908697043081)) (node (lf 2105529) (lf 909820588183814186) (lf 2105529) (lf 2105529)) (lf 8855513644349823500462) (lf 9372026945722454507560)) (node (node (lf 1368103) (lf 9395912716) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 16375513156) (lf 44535523139655) (lf 44535523139655)) (lf 9372081034555501002938) (lf 8043744288718243676218)) (node (node (lf 97318524477583) (lf 93461844148244) (lf 97318524477583) (lf 97318524477583)) (lf 1108007568621101254) (lf 3211543) (lf 141298384551958)) (node (node (lf 8120639541) (lf 1062958370958917654) (lf 8120639541) (lf 8120639541)) (lf 1810593) (lf 3359063) (lf 135248588226628))))))
set_option maxRecDepth 524288 in
private def p19229 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee413f82710f3207ac2d6470f8a8e150c22e46fb87da037430686538ca6163237cc0af0512034a37bc4c50b6a18b631f862c8deb048c07d46f38a8a150c2a08497099a133c258836503b20724371c347172e070a36bc7910fca09fc13881ef108e19460f1802088a7100c1fa837d08a61942364c5450a82108c267468b84fe09c40f5467d820e16645c581c288a7151c2a285410cf9112e2a385430a82114c225873a8d070e945f8455f8fca211c13f82710abd19fe33584bf0ccd19f633884470e7212fc39646718a8a150c2a0873d097e1cc2225c44b0d15114e2a3854108a519963a387f50562202232fc5470a8219a433f870d002e1d1a328c7eb171a1eea229c44708a61a22311c27f04e207ba308c4a5171d16b60ef8020896f15142a1840307fa0d7c25b459f886e2dba2c3c407050a0a0c00f80848aeb08ac27e455f8f6612860f683bb83c20082198c3310a82151c38785430e22110441643318a82151c2a1827904e2116c5f0842d045a214437d42898b1619342c3426587160eea0d3c16708b902de20383fd05f501e62b1859e804300840d3804988060ff41b14021893e15042a386f50a8a1bdc03c86d3071200842a186f9080e0ff44168449088e1a0c36b82fb006e011c024865f0ce20a2405b41a78a821b8c1fe8407004215042a186f90a8e1bd403c86d304ca1b5c17d80370a8a1bdc41684490d06011c024865f0ce2069c144c20103fe19f407a86c884cb111c14487f680f301e40088be4816f150c2a086f904720efc07585450dee14dc05b41a78a86150437c8239077e03ac2a286f70a6e128c1c380b789ba069c31a4079804215042a386f50a861be420383fd016e112422386830dae0bec01b80470092197c33880eb03560efc11c80790aea069e2ad858b01a101e601b80470cbe03ac03c40b7804220b203cc33300f100862a085450dee100c1fe8021070e0d7c37140218a8e150c0d3845b08ba15041fe828504f2128401086710092035a010c43f0a82151437b85470dea150c37c853708060a1413f83bf0472142c1dd864b04ca0804101855b0cfa199431180b70912008419886d2894315042a286f70a861be420183fd093e128c1b086e2877708e41df84dd0a1618d4197c64d0c9506a620382850506011c04241a78a82151437b85430df212840d4843f0a82151c37a85430df214dc01b81670d06069c11b814d0b5a157c328850b077e0ed433880bf0de506a61dd842f082210fc2a085450a8e1bd42a186f90a6e101c1fe828504f2035c33883bf0472142c325855b0c462fdc257861108c61b5c07a832f0cfa06a42444bf784f209fc0eb43bb882215042a286f70a861be41fe828504f21b2425884a50776035c5fb48518fc61f2c10d883c8f9f21443e7821b0fd10eee01b843f0a82151437b85470dea150c37c853708060ff40b38683034e08dc0a685ad06c6157c371865109460eec28544838b9618d2240c483081a12025fbcbf70ce12fe61fe828504f2035a5fbc54108060a1413f827903ae02cc3bd86c9010e19925fac03305952fce4088303109d2fc610d8b9897df0d2c2fbc0030bee18742a84bed883a11ea5f5c5470a861504219847b081e13f25f4c41f05552f9e09a85a30be92f9620384030581159e31e856697c70e941a44be18a8e150c218845a97bf12642094bdb835a05a25c8c54717b518461e482f8892b151c24a45c78b8e099a268c4d1081e13522f6c21b038d16be2b186148aff2e442bf45ab8aba18da2b0c64d0b550ef62b0861107d90ba611b83bd08a6053417485af0c2617b25eec63f0afd16fe32685be97b70d0424a4bd9885a118205ac0f1016a100c1434bd78936104a5eac43b08252f4e2138412816303c405847c1885a104a3dfc7c10f7e0a1a3cfc79f0f420a1a5e8c12101f52eae5d5857e979f18742d240b581e202d22cacbab0b292f362f285f497972dcc2f14bc9887a104a2b8c62f0ae12f1e21e82dc978b107420946258a4e107426b45258a7214922e5c64d0b15121e29f848704ce189431385ca978717d4320c62f0c812f060aa804a8bff194c2ff4b7b96f62dfa5c1c131170616825dfc5990b0318742c0475b82e605dc3ad4bbd880e0a1414180470101177630585dc97770b3c5bd8134977300c40b881348b53105441a45598ab216a25dbc5a70aab000c2a9c5550aa516762ac859c976b16745d9c29f0ab2177a2b7c63f0add15362a6810897630d2c5d7c29f175b17645d5c63f0be5179631785e4975307840e34b9d8a8e150c5ce45778c7a15da36ec46d08d21b722fcc40f0a8a150c2fc8349069a12bc41a45f9881e15142a185f90aaa16ec0e281c9096220d25d3c4a509462e960e28ba3972e0d225d0c60b0bf12e7e30e85f6973b055c22e4b9b82e604c25ccc34b038e2e5e2fc860b0b752e560bb8108972707845c64b918c7e16d22a6c5950a9a16d40e34b8f811e1dea5c6c1df0f3515ae31e856a971718742dc4b89859a2e1e00185e50c5e153a5c2c07b00dd2e0e5b98104970313043634b7f806a0b325bec4bf0e452dee2d385e98c1617a235fc2cf053e1c7c2f145d38c7a174a35dc5470a821aec35f8467059d2de62d381348e3f18fc2ec45a38c5e168a38ec71f08d21c725bbc10916eb16845b9c63f0b292dc6181829e96df151c2a0818908f92db63e581731065) (ReplayFast.packedGroup 6 0xd9414f436183da005419dc54300421b3c27586d0866313c4277806885ab0ff41fa83b085a7101c1fa8421084e0c820fdc40707ea07ec192428996f604ca132c00b0081093e236846b002107ee206840707ea07ec20f832284071a8438584690e1107ee2a38541050609c4240847b084206520dbc1b7010107ce23882cb0bd2187a09cc3e30a69035e34a8b810d6d034e5ba812e819f0cec1e2840a816f03bc06b40af826e2f6a056c83302e61eba055c431173902763c7836d103d01a62a1854108060ff41af87270eee1fd41aa881e80930124034828504f20ff406b85470a860cc4231844b0ea6112c41087790a82100c1fe835f0fee0d54339803d0d0d01a620383fd05f20bec217870e8093127c2a285430a8214dc20183fd07ea0a14141827f04f201a40b4843f01ae02b4059809d0cc619ac33683bf0472142c325855b0c6a02dc010804903f60df433380ab070a136a056c5450a8609fc13887830f1202b401081ef034a02ba056c78303b201245c9877f084e044c07a84b6813b09e4141806907fa0a1406b8169087e127c2a285430a8214dc20183f5016e0084024809d06fa1cc439780ad0ce902de2a2854308060ff413f827103de125c05ac35f095d02be24b86f3069a12ba056c20304c9026e24b841280d3101c1fe815701361a2c01080490abe114c03440ab8a8a150433f409b82ae15142a1842701360cc405584970962104c07a8139022102ae00885430a82100c1fa828504fe09c41be86d7016607bc22380210ce21cc4336809d0f35026e0ab80b68133111c42440398a86150401c40898ac6164a024c4970d9100563d7883903c21f8a008c279002a0ff414285410a8e004406b8676807310b42804011802a15042a38407050a0a0c13f827904e21e3c0088085016a19843348049066200e43a080a70e9101262038015013201161fe82f88023026400a840707fa004417c83308023012407385430a82151c39d83bf0472004402280d10e7a19a42a287390716080c04d80870d961e3c00a8407050a0a0c13c8039007a19843448081011205a407a81f3030e04440d2810e811315042a380e70a861cec1df823900220114068803d0d120b7c39e86690a8a1ce41c582030136021c3658049093e1e3c29b827f04e210fc22d850b01ea1034325855b0c6a136c25c81ef0042044c0f181e50f4501262a08547002202240248724808b15042a3801101121c9420183fd008a127c1b140458b16156c31a85410a8e1cf433485450e720e2c10180448137039c05640898a8215142a387390a861cec11c83bf08060a1413f80888133150c2a085470e7608e41df85450e72100c142827f0132004404d8725011302ac1c380e704060224056c0af0512033a04dc40307fa0d7a04cc5470a8202b439a878f002a101c142828304fe09e41388085016a198433480c30cf6026404d80210e5a07bc0d284c9082610bc21e82d505a605a4390806d0662112c02c8766815b15042a3840307ea0a1413880ad07a60f5c1e887210cf61cb4071831706f502b62a185410a8e1cec056870709de034a056c39b015a09e4138822d087a0b6c00a840707fa08de5ce82fa834b09fc13881eb084a07ba069c2c30a8615042a3873b04720efc2a287390a6e09fc13c83a70c0615943248509093e12940eb86ca815b0e6c3c785430a82151c20183f5050a09fc138843909f6126c0f7837d00421cb404e80ab816619a2034c2fb0661011629b84dc802b150c2a085470e76151439c80370e7a19a4074838b040600543658045015601142a0854701a619ec39e866901d202f403487070c9202fc12485650e6a16341eb80da80d3150c2a085470e76151439c80150d96129411a8537017a1c1c05f8735076a13bc28440458a8615042a38545002a034c33d873d0cd209fc138809b01321cb401081ef099212c41b04015802a01a42a085470a8a1ce439e866904060e2c01b85430e76101c20183fd0582004401180f9008a19dc1df8239015a02241af8724815b03a437c40698e7a00a432f40158b5a09fc13c81d7024603d424f85430a82151c39d8689046e034c33d85ad0a8a1ce439e866904060e2c0748537080e100c13f827105821c343328427054e005408586c5049e067413385c90aba18dc26d84b903dd00562a185410a8e1cec11b80d30cf616b42a287390e7a19a4101838b01d214dc0108115013209340348661034a005413380ad0b9218e42c44069880e0a1414180690105034e13f827101a607bc2a085470972151439c873d0cd2080c1c580e9006e150c39d8537017219dc1b083bf0472127c068848309b5034e2d685410a8e1cf4334854501a61094267849706c3150c2a085470e76151439c840307fa09fc13c81d706c21842069c791004102ae33b83bf010e034c14480aa8f2315042a285470e72100c1fa8791097e0df439647918a82151c39e866908060fd43cd837d0f3116b62a085470e7a19a413f82790f1e16b40eb81f38a8e150420183f504fe09c40f981eb00420274396837b0d920df22d6c5470a8a150c2a086cb0f22150c2a085470e76151439c84a50b591e4625881f38a8e150420183f504fe09c424b81f306fa1e423ccc09d0e59184639286110d951e46396809d00411d1e0ba87b48e7b0a1413f840301651c465b687ae81a708e406945ad8fd2)) (q (ReplayFast.packedGroup 6 0x4341be8047084e107c16a805504e20a0c0cd81fb06750a1614283f504e2038a0fdc04700aa109c1388283083e066c2a082d50d72108c207840d0a8607ec41988390a3a0b4c41e410d80ae108c20183f506fa0434023805500ae109c1388283083e066c2a38541046e093c35a84670d7108de11b8056821b1034023805500ae109c1388283083e066c0a184230a82043411b87af107205dc356851d045620f211bc41f106504360238055084e09c4141841f0336108c13f82a30f5e20cc02dc83902ee07b406b405780ae10940d183f5080e011c02a805708420c9c201842506f20a0c138805b03320434210846b1065016e207840d0a8615042ba805a821b2024184883280b7015c206805b028604342128421046d0d862c5871a80b7015c21281a308060fd402b842506f2101c023805508420c9c20685470a86016c086813708ba018c08780c705b908de26d883c80c715142a0871b0e2e1b6c04084bd108d016e108840307ea015c2128379080e011c02a8421064e103409f8059021e0b6416e8bbd018a0cec02d80630cb101662a285430a821c6c38b871908d621343f38823109e12f41bf405786c210a402b804700aa0a0c138819504fe07b420183f506f208dc02c42d3875e13ea0d2c811034a214a04cc2d30f7502062a385430e2a1c64224868480b3035c41c405780ae09c413f81ed08060fd41bc804700aa0a1400a80e3034600840238055081a151c2a18285080e0a0c34986e70dd219e423b86db00b21974040855d02822fac3668bbd02b613b404c86d48abb1a4c2a186e90a8e1b9c2068211026e117434084490fca15343d940578346011c02a83f5050a09c40718015081a05ac09f827f03da100c1bc84070506015c0aa80808677151c2a086a70d6a1ae40d4c4671065043e0d4810f10190b5616a817102ee1f3216ac7470f410b4e3d2836b0f5508de3d781710f9506a618383091005015e32e80570cf106961b5882882f320341b58822821f0c1440b40478eca011c213842105a6103420383f5030e04fc0a180c701820694039806b021e0c8416d81230351011e169840f081a150c2a08575008d030e28e85c90f69011e0bc8423083e0b4c19d855d01860b5418b806d081a0b5416c840707fa031c0a08047046d15762d885d8867715743b6433186760cc42fc45d9883e108c2ec827104fe07b400a80210c061ef428e87ba8c0709c413f81ed002a20f401085470a3a1fac4138819074a17e4376821108d215322fcc54300420cec27686f08bb309c413f81ed109e1ed442685c98fce205c0f08823004215142a183a50de21bbc27684bb173116c618b8bc68023151c2a180110e6613b438245a98b5220b2101c5470a82080a275c5430a821c6438d84eb0e250e162a18541070a0cc438184eb0e0116262a38541109a20644138303074a16222d6cb87059d11064068811101e202c28e8069088200422c9c02108ce1b9a2c4c71d0d510e162a18541070a1bfa0bcc17906c315142a0840307ea0d822b2c7b50fce077c3ca4563976616f22a9c10908cb000c2a9859a87af1fb40ef879c82f305e421443bb84e209fc0f68543109e1ed442687e7104607841b580210dd213b41bfc4eb17310946138827f03da2034408880f0f4a0eec3ec417984e209fc0f6876505a604ac206854708060fd4232818d0286031c060837f002a00840bc81a38346162440741a38aca158a0bcc6930dce19e43728251034603941eb80dd02f2164430985b08b1b151c2c6446b8a8e150423586a68b1b153436e80208b171b6c25e87168b1320141b787848acb0dac1b8878889df0db427742d385a61504207840d0a8613ec06384fc85a70b4c3e54563904e0db43cd455f89ee2f0c1a5455d84e209fc0f687690eb21dac3ae83bb8a3a0eea169c27104fe157421281ef05a6157441e842509b7136c41c455d85a609e4138822d0506065c41e85450a8615043f180ad04361a7c34e869b09d6207c5d385f88ab70c5c16e8537818601ca277c29f097f000c2ec863f0a950b4e210841d083e12fc1698765081a0c6c16e839b0842107c20e883d1072202400a87e3103e086c1b58b9889a307842a642d385a61f2a250c7d1050609c413f82790f3e12843df44bf8fa20a0c138827f04f21e7c3e9822d0f7e07b40f080210f861f442a1840307ea1e041bf83710d9a13b437442d385a62052229c8191006150420183f50f0e0dfc1b886b885a7114c1694483806a150c2a086ad0d5613b42758bba88a70fd421185450a82100c1b0c1a506f61342169c36108a6109c1698483107212fc08684ee88e7147423944ef89b62fcc3f6881108060fd41bf879d06e2078c36d44bf884e100c1fa827f04e20dfc0f780d78a8a150406b4483884e100c1fa837f090620e42a2854104f209c411681a509de093c28e80210e4612fc38d44ef901a1e543f383710436078c36644db90661e3c3f1851d0ca1120e1fa840306fe151c2a0884f10a620445f9879d06e211ae38d84690e29035e06b846b097a12ec349446b8a82151406b8021097e1ae2229c361107a20e4419844b8a3a111e13f827103da005401043e385fa0b3a1c5cbb502110d8620f841d084220f416a838b04fe09e4138822d06c10ed60f087de8717150c2a0840307ea086c19887d90fd61f7c1bc836b070b1ca4276872a86c7) (q (ReplayFast.packedGroup 6 0xe3c295837c8b3f016c275459389ba16ac32a459183c204222c6c1710211162e5bb81308a9f13642a7458982e204c22c2c11701f1160e37a812303aa0444089825b050d06060c0857a8aff029c003857d81421604061457b882e2bf22bac5550b76070a2afc5eb0595152e0038360830306042ae450f840e07ba0c0c4330ae6157c0c080350ada105c56e87f50fe2155c287839b069617cc2fa862d0a9617940c882cf060a25122abc2230aad143e24c84330a0a140c296850f050d15ce0e98bd08adb0dac2b4c41715b9158e0e1808f068d157e291855d882e105457f455784520a1a28bc517038506062108181023e044212ec25d01c5154600385548a9f0d1c0e1834d039212ca2a5c421022a04440ec84c50a36121423e8339037a12522a4c36b06de27f229ec2cf06ca0bf4155453583220442299c24704610b8e17189a48a630d5c0e786e28a5f051407e45238866107c5ef45218266071428cc1450a2f072407e444988920a7228aca5d082e28fa289c091011a142e0e1857f0141142617382ca87c712141cd83e289d713141a5851b07361412273c0210e21139601087ca89bb14f426e40d181ce0342271c5390a45122629f848889b714ec28444d58a76142a260c6130c0d12f6309859086c3170c1b044938b8616f2248c5c30b0911de305858288d7182c2be44538c7217f2225c64d0c09110630e857a883718bc2b643ed8c7e15a21bdc63d06f50f5e30c841a8783185c20d43bb8c2a0fb21dac60f07d90dfe30683ec86f718241e042678b9a099a001c54900050d862ab80028663152c00142518a8e011c2a0847a81b7039406d40dd81ca037209cc541027106de07981b6815f08f4057408581e60212041c0f30105038e07680e28497151c24942378a8e1242059c0f1016508c62a18518843b151427341ed8a8214d20f5c54509c906a62a284e2834b150429941798a8214c209bc5410a5d04ae2a18516821f150c28a40d78a86144a063c1c700c604ca062c26707da16bc2e7409d8b8a099a04cc2670ba2173a040c1c7026a018e5e785b880b3107c18f82aa80ab01ec02740219012008402385450a82100c1fa80550936016202ac021008e15142a0840307ea0154208805986f6133202ac40307ea0dec02a83f5080e0dfc02c8327107a02743b283090102031a02cc047013201640c380630286076410880c505fa1f8c04e8563038d031616e80c500e502661bf840707ea0c8404c8187028603060608072813307ac010c021087a026406b82dd075e20f206bc3f506fe101c193812b00b1008608780210352101c1bf83f50642100c1bc812b01ae188c0d288388103151c2a1846b026e020422e882c821f008404c81a906fe213c1bf884d0876150c2a08179104604ac3b4810f17620e6c23b41a9880e0dfc1fa8321080609fc13887b50f761ea418181ed06f2069611b85450a820d8209dc43102b6050206bc10f06061d7a063c5430a821c6437e84ed0e350266274802106fe101c20183fd07ea0de402a80c7087a0262063c1a300aa035c063840307ea0de41bf840702760e140a1839b030e0c9c0d285410e360c243b2413b88060fd41bc837f080e0844095832705ba0e6c09d81a58a3a209c3b58309176104ee2a0871b0612157c3b0412b808e188c03140d78042112c3dd40c780aa100c1fa837909d200841bf840707fa026619083b10132068c203837f07ea0c84275810f049e0c0c3af8819030e1474229409987fa0fd427483b108060de404c87a9060613aa061c5510005018e0c3811480b31ebc010c0ff03d6008202ac37f1065008607f837f080e100c1fe83f506f2008421d8431087a0ec419084410776015402c8063034a206c5f9846a80c703fc138827f03da0e142c483b50661016607f827104fe07b4203837f07ea10f419084310876100c1bc8211027601640d2881b17e6018a02ac16b018d008620183f506f20dfc07f812b0a860a0c13f8271018607b40a1816b0336015400a81a30042042436686e90b36092c27682310c1608742c185c10c9a163c063880d101e1cfc3c2852101ba028a063c0ff002a09c413f81ed08060fd41bc81a30a8e1b9c01081a907ad030e20183f506f203fc1bf854704fe09c40f6822b04a20eec061816b002a068c2c983d6818703fc1bf822b08060fd41bc82510776084406180d7018e2f1a06bc0ff04e209fc0f6840307ea0de42a382fd002a068c1eb802108d21b9a061c0ff08060fd41bc8251077609c413f81ed080e0c8402c87ed10a607842c6405987fa0fd41d880ff077609c413f81ed0b12030c06b8021049e0ed402c44bb80ee019a1bfc0470b3e0dfc3d744498e3e16d21bfc8090a82011c2a3843708f60bf423e816b08920dfc24b8b9d0b5107ae02385450a82100c1fa827f04e207ac1bd84d488ef08ac2804449808e167c3d7844910110ed61b583b48893068c02385410a8e10dc23e816b08f60bf42cf801507150f5e00a81a307150dfe02385450a82133c26681d906ca0e2a19dc04708250b56305857285a70dc414f42a38a86150434b86ad0d561a4427683d70f7908de2a28541046e2df401042378976130436f41fb8a9e000a086c5ef0c4e180202dc61d0c61015e30e8642808f011c02a8057084e09c4141841f033604341b2842304fe08dc02d87ae821b015c211840307ea) (ReplayFast.packedGroup 6 0x1f1c0ec8365074a00445cc834b0bf6124c0e181c90072128c0d5403988d200e20bfc1b1107213a41fe83f5076205fc40a41b189721474223804704fe09c42b641ab89621f3a0bfc015015a1b2402385410a8a13341b281d90356151c2a1803502fe208c3ef821b0102031c0e3824f028a16ec23185e905be01a20bfc035074a2fc43f3834b0bea1794167824f0d7501a601a82ca802b00543fa40498456050a01cc4ed0d79005600a85470a86104422e845b015a10fc2a0840307fa09e417182c305e2101c02484e906ba00e41688317177a02dc03486b30d6219bc357865b076e05fc1ea84c1074d01a6034882506aa1dea034c35306b21dd201cc04905c6104401c84f905b900e61d78038809302ac20385430a8e104422d82e305e20054272845d015a011c2a0827904e208b424180f50aca127414282ab0992045415181b100921f3c2338069094a1a3a233c5470a86119c36184a70d1901262a3854100921a7a142c27904e208b41688bf9050a0322241c01504fe09e40eb80fa880f150c2a3841108b60b8c17884e508ba02b42ad856502ae011c20384030906048c08a82c105521324311456d83de04522b2c047062e01bc2c382a68ab7011c08882e309ca104405680ab0ab6120e141827f04f209c43ad84830f3d153e3e9851d0fa10b8e2a185470822116c20383fd034e0be2024c4670d3100562a385430822117422d840707fa00540b382f8802b150c2a3841108b60bc424b849909ca11740a280ad008e01240ec8115002901263f1883d0a9e0b8c3ab851d0091153e05587ca89cb151c2a1841108ba051422d81ab008e139440b82f10ff61d542a787e70832212c0558bdf0f9a0b8c427454f8356011c0ec81150ac9128e2a2854100d21cdc25284a31746070a272c5430a8e104422e81670586151c2a18411008b116c2038044890705d40b987588407048c08841b1849e151c2a285410d82119c36340ad901206c440a80470fea02b420c883d106a07ce2168bde815b100c20382bf03560fd40d883210a92080c27286650606120c056812303e515260d5883289cf10bc17882d883e7011c08884e6836306c421781ab008e151c2a1845d08b60514178841303e6139408884e70ea21ebc3fa83330832168441a8b73092e005408441f3828a100c20382bf03e6199441982038a8e1504101824f0d46119c35241f38ea2048c08b80210f961ebc05681f2866700b409842e3805a086c06341f3805a2e0a0d8c0210f9610bc2a1854708b60bc43a8802d0fea003440481f305fa06c40918665010906c63e587f5035606c20f9c021085e06ac0f9804702221f2c3fa81b1815a06c20f9c5470a86116a0d8c7cb05e21d44006802d085e151c2a1845d028a17320d5c0470a8e1504215847c82ff06ac19986290911023623c81ec810b12fc14d407380e601b40d8808480b70c0420b808d147e157424c805b006a2ac42a7817f0ada2b7418182cb05c627bc0f1857f0a92048c442417f882e157455885cf128a00d421385c302d605fc0f982fd05560d944d287f50fe215cc4f7858303c615fc44245c3934a109c08a811103b2048c44285d113dd153e20b805b0bc61c7c2a7856d16e22b722a7c4170aba2ac40468a3f0932016c21385c302d607cc17e82ab06ca153c0f189ee8b8712642138ab1022a0764300408d882e016c01a8ab103c226944f7836f0b86166c23b8ba10aaa028404683468c03153c1b789ee8bfb0b041f9837c8bf30c0c16545ef855a0aa22e1c1730b8604222ecc0df031e01ca2e8c36f0afd152607d81c901f2051403180c7038605ac10885b50b7604443168ba1081a109c2a484ea8b9f0c1c2dcc17503e50cbe19785c68b2f2edc099458583921bd22b4c1e3038d14be0a285848a2b14bc09941e5847e06b41434181883e0a9a02dc30103ca016c0c080350a2a045c2cb8acc8a2b1454566405b8ad206040f2855d0932105420b803509d2173c08b81050b3617745d085b900b62ac22e7c515156117365db81308b93045c031410383c2040a2b4c5690ab917160f081c28ad3148c2b4459783c2040c2cb85990b462e2c0988519038514ae19e84948a2b078403144d986a625f2031c0fb01f207240a281c300c604c20c0c43f030214520fac1c901f5016e0f0836b068e0d2c1a683a100b607240e185b516e618b40fa405b81f612cc08b84d9020e130c02d859883cb14ac0f28301882e2bc20f2c43f0302145420b841515ba0dac01a84e903ca2ac42f985b503c2070c1a38331012226920f2c71f16e618b414e829f060207d40f289ee8b8707940f089e68b830dbc0f280a28b730dac14e457b86720a9a295c52b1682148c20a8b428a5710fc2dc85150af614aa2dec209025116e621f81808af7107c2bd4593882e2512295c171082e05ac57e84b9128a10cc18f82a70a560aaa238c1d301f5110e1b784428083052c0204451855a0d94154444383c615fa0f9c03503e6110c22884710262156431044e3801207ea135cb8b018508060998063038907d6084810702de1314261838909c608042c941f183ea09ac0f8407d80fa012a2d8c0070185153e2f185e70c5a2e2c5cf854f098516be1678bcd069116ae1ab83468a0317dc1a341f3806a07ca222c1e5021107ce16581f30bd611142ac813089ff140420884fe8b5312f4133452b890a)))) (q (q (ReplayFast.packedGroup 6 0x33e23f83170762033c31e469186ae0d22347c3050d7d1a3616f80548d17086c09a44bf897e0e62344c5eb0bf11a1e0a5813280530294014436385fa0d8a014c2ad00511a1629385048d030e645d685568b6715dc2d9467f801a002c4c0467b8cf6003400589628cf722dc00788a48cf319e4006800b135519e6477800f11690e4e1aa83928cef06e424a467586aa0d4c459467380560d821cbc3570aad0e4e1a9898c83eb0e4c1cb81f48ce30ebc16e466f8c86071a336c5a70b1119ae0b58048840f045410381108cd301ec0254667814a0282332c1e30ded19860e78094841b0b7c33040b180f607d41068026804702c4011466386da0a7a330c14500ea013a32fc36d175e155a32ec5f70aad0e661b6829c871b062408a40b1816202cc1cc8026867f0e341af42f585ea0a8a19ac3650c790bde19a82f68107090411f833f04ea090411f80830095196e2bb80948cb32e5c1a34655817e014203fc2f300fe013a19fc051067e012a177c2ed05dd18ee158829c864b0c942b2448b8a4e13ea187c30f091605e2131c2630349022612980890c7519465d580a08c9b0c5416e860f05b10a1614f82850695192e11585048c9307641b286248c8708440b5814284ff0bf413f42ef85de0a8a067c0cf05b918c61a98355123d07e62fb834880f307e403c43cb87920f2a0bcc41f02f112e612b84b8888f111c2414041805a0102144c03505110cee219833a88c7118c241440782f6101a1dfc4ad0c6108e61df82388c0310cc3004625893618921aec49b06b918fe21e82da8c7b109c1554639887a050a2a1c113022a048408f8542804b0094106c20d01650f2e1af840105f5091e12383cb025518de1b8829c8c63090c105810f07f208720fec0e903fa171a317c16701f1114e24d87c086b7114c1ad4629892e1872313c4250825023628184ff09360232311c41d0135187620e80aa8c330c6c302461788ae104a30ac51d0989152621782f105b50cde19b85488b1300c42c440eb81d203941b6809e807f039c075802d007d184e21e82d88c2310dc0c681428c1f2fa40678180866f0aa419b82aa8c1b0b6c19a82dc8c1710b424c850d0a0518260c5817d050d181e1aa83488c0b10d416e4603874a0d245e184f489b710241ff82f709b518062938bec8b9f08440e240ed81e603b42e1c31700d916be07980ef0095136e07980ef00990f7607980ef1781094e1ee825301b908e611c84da8b0f09ac0e34205841208140894583882208fc12184608af7059c07e4481804600a41a181b682c705940af828682bb05740b1828688ff0c5c16c4179855611fc240843302f10d061a0857b049515b65c8857b0929159621383b105560e3c1604535884214d22adc42517ad155e1b683468a9f05540a0454985820aa21e3c3c70255151e09584b48a8b05040a18153029e150e0c2828683cb055409f814103ca12e22a0c3ef05f51326131808c88f710f425b80fd01f2050411d84c8836711ec24281b3092913e621e82d9178e139615382ab019f0f7c06744b982aa068c25384b901f9135e1d285ae8983050409f80f901fa12dc11d84c0897308ec25c44cb886e04fa264c43d081604fc260c257097306bc14344b781fa082407c4127824e03ea253c1550346082407e43418682092a252c1230941128e21081910229128607c823f01f512461d2834a8723133c26b8391043902361f4808c8907109c08a4469814e00721e7c189027d02de05b83cf0191033e1c780ce816f10ec11584ff0a0a05040648499048e08c409d80b688cf0be422f4463887a111e2138143022204fc12a82070479102e21e8140847b06d411e8286880f047c0a78111081a04fa201c225050d0ff63a180f181e603c4091802287eb03cc076818700d50f56018836087770db45d843b784fa09bc0f743b1884e0a9a1c2c33d04950de624885de86bb107429384cc84bf077c2328106823b083c10e407980f202640ee811c82f30f9c12f84cb02f10cee24d8bc483cb04fc12b8140802300440f242e38022155a067c011019d0a8e008840a850f00441434151849608dc0d98151027d0a161cd828385fa0b7213fc39b178d09e6297812e84e30c5c16e425182960cca127c49b17a908b60eb80fc83eb01ec01241b1887608ac0a04011802220b420b87f4809310ec02441ab843602020d3c03100cd068e0aa80f88333048c014415b81120eea022c12301f100463fa8011008902d60a28332802302d42088010816b15142a1840307fa02d2022c41910690046022801081eb08ac09d40ad822e07d2055c42b082501162a38543034d004600885470a860112023c145025d00463fa84190021008618b84e6802302b441a842f0022011c141827f04e21c3c0ad8497015609440cc8021032e12dc07a81ef02250666055815b092e011c20183f502ff0df415540ab81560044141827102fe0c5418b819882ff10bc2a1854708b60b44274827904e2056c116849708060fd41bc81a3070902b62178835015a20f20adc42f067502b60238bde802b084427e4011802210bc00a833a8023005402380110862104a01cc43102b604fa008c011002a011c209842d107900462a484e9008e09fc138817f0022153c2b684a0802309c413c827f050605fc3df87c509d208b400a80ad008e15142a1854107fa0fd436484cd0762) (ReplayFast.packedGroup 6 0x13041fa840907ee0c922bcc0ff168e11ac25243cf8c522d1c2bc8a970856055c1e745798b2a11ae01a82478436091a234c453167d09de5d0860681631ba4236813508d211ac13b8579084617bc3598035006600bc28385d501611ace00786030da22a9441d84c08cb71eb42608a2c8c07003c28a8a650ace2d8228ac355074a086c3038ba50bea07242d185148bdf17bc01a8033005e141c05884c101821d8a058c7c911a602c449c45ef8c52108c00784190da22d9213bc46b08d21ba423682770af315e45248b331672204c34984c1152915e6314827d88322cd213bc42308da04d422880a7006a00bc2bc422d8982055c13b827d045915e62bc85d58982055c2d7874e8af30d5400788d3154a15ec1d2865a88d711a409a846d084603c4163846b111203c401a850790f61d14260446b884611b409a8469058e1ba407886ef013610c44448497026a0d54211889710f60e9426b821b05fa180c5d282ab0aca141c0e4837507f60d7c25a42c786aa003c0538451058e17540e480950af211ac2bb83ed0b7617c40e1834703b20d9408982a9022e1aca2eac57b01fa055c54a802d11ed0b1e1aa800f006a00bc37881c9012a11042bb85d50be2181c1a382c706ca17bc14a46f18af603f40ab88d28ddf11442cac0f10832224a234c4171662108c09a846d0dd205640b486ed03be105c017859508d11bb620b8a5c88d3108c23481688cb7196c303459596b624141d281a30c0e045c2ca465b8be2072432d4469882e11a20b4c00f082e2d6c3688b3082b3105c3768169080e2cc44158033005e25540ac89048ddb03c420b8451111d1ba6211845309362f5420b8a9d084611b409a833b09362f5422981690dce105c01a8b308dcf105c54e85c988a2003c20b85c90d6e159c36b46b7882e2d522e4c8771132159e0ef85c888a30d5400780a708a216c408b84410d6e03ea0b4c355001e105c0788169022e1b742288469966200d454e44518b62000c5cf8567068e114423446e5882e2cfa260c43109811b7e04d8431152d04d609a89b28db7125c36d46dd882e223a36dc419082e2d5a36bc0f114b91b562178a9c8b0f077c2c34135884604d4209849705e91b461d282bd86c20af2365c77109810bd620c89b8857b2fbc2f5853c826b04d4365846c8163108c18e82bd05ea02c2365c4230d9a114c21589bd086226dc36589870d2625e2365c42301e221a2349c1df0d2504d620b81350d95138e01a821b0b0d04d6366842b086210bc4db8987043626bc1d2803509c6168c2f2864102691a4e10d86928d9b105c4da46cb937a10b44da45c982e6172412f46c9839215ea236c46d001e259a2ffc5ff06e5187601a82ce88db11b450544c182ae1302236c6c908da108c30e8413092e1b2c36b86cd0846104c24b83b108321e5c49386a713c6055c23d46a7843600c435346cd882e106450f46cb8dae1b6c36684930d8e1b4450481cf038a084410d86cb13b11b4636886d502ae050407e84b7043e075a36dc41912d91b5e20c8a228c3b1b2423684110d8e18742178431143615644b346d58832278a368c03506c115665028a1513ba0e940b9803504362f9c30344f78832295a236c559139904d609a84f708da0b3a2acca0b0846156404d86cf8832285a366c5fb0c0e10641d28a088ab3105c509842f0d92108c363843112ce286c4ee821b0ab217ec30383a5140915662ac8493038e076408a816b026a00d450246cb82ae0502364c4230936104c21686c7882e284a2cac595020d02de21e822b075e02dc04646af83be078c52c43b78d5e0edc1c6461180621842362c451068d1b0e2f985fb16e6184e249810709f302b42e240ef89f203bc30946c188720b7235fca2d07aa24b2176c92307aa277205fc56505da02fa101c36f0cb215a2078c0f104051af601a803312511aee2198bde8d5f062421b8446898f05cc2aa859b0b4e1aba0cac315086a0b5c155841304de0a041fb840501da06541be84c709091ae621c8bd68c73071c0b582110c711ade0e480948d6b02b40e146b3855a11a2058c31d057a02c2358c1730d5f04c429781048d5b055407e440386ca0162123c5510b4e16ec29041878966091c2584159830e05542538159080604f2355c2870c12089409e44a5903a294c101888a82b3087c0ac813c840712941018123008a044c07d81ad04b608141434011840a004234cc4fb04b207b2326c3cd05f5011e07e816b008d136e16b83150d310f761ee81e482f30c7c0c88179094512860ea80fc82d303ec07c84a10226044410281ad02d2096c26d815c87eb0fd40c3844685af10d432640bf85ae0a9c2b280bf068601322a9c1df0aa51aa6211824e8d4f2edc5dc46a5839e1a7e0ef85748d1b073c0e142f585e60bd215dc1450d1902c603d80b1009a0aec34f46a386b2261218ec377063a0aaa350c3af0a911a7e06a82a2804b0094013469d875e0b6a325c4c9075e192a336c02d11ad18462aa866c8b9b05d42e6401f863e064429a806f003e0a9a060c611031a0c7c060469b974218ca15ec375057a0aa21d8c47f062e03b41d840cf81da033a34cc40901e2159234bc31701da13e2079c3150c9a0b64077c3ff081203bc0798bc105f519be0ef866e8d2b077c5ca466f8b3616ec33781088d2705cc2a6463d8f92033c49c44e583c618521d8c4e505b9)) (q (ReplayFast.packedGroup 6 0x139c1d788bd143600b40d540b78a1a12d2040c0150162105c040843d0d2e02fc09b817f0336003c1aa82ed0b3a02dc1b080e307fe2da434a895e81c71ec449781e508d902de21e869701622f2405f817f01de0c4c0788407026a111c0c284c901c602dc24e85730a8a087c143419b8102005421e8697016202fc0bf86cc832b077c4df891b0d2a05dc2cc854d171608440e1854f039203ec08b88b1001a00ac12f417f816213040a8812d87ee04b209bc0b1002a020405f817f026d04b620280f1025905fe21e869701fe054420b8a1d144224940f08b9512d2167417641518982055c1378281033604fa09bc081082e04dc05880f10d8e04d42604137939e1df4260413587ee1014096c37d066d02fe16b831507ee10140bf4081802a02c420b8135010203fc0ef8195017e0d541ff812d154e2aa421783b105da0edc49d412d817e003c0ef8137085e0bb42ce849306c2042409681c6826f02fc1aa83ff01fe105c3738b6900621a4c4af83f516d502fe20b89bb06de0f7c1ff834b051a0e6c05f8989085e0b7418983ff06de03fc0f881df072605444c581f30a3a04dc36982a10dd502fe1b783df06960e6c1ff829303be1b342178549076202fc1a0c58d0062119205fc91d0c621a4c2b381f3005a228a040c135002a02c420b8081001e0d541a081e306de14c41a385fb092615a40e181c9017e2a74217857b07620f54494867311850f5621780f10de2141c228863c817f003c20b83d5043602fc233842f0762104c49884991265119e4978a6b07eb10e41d840bf817e10bc1fa83b103e625721a0c00f082e2d6421783b105da256c1ea8aa282b303c44494081930e04d40ac81e3002a105c4da842f076225e448c84db006226dc0ba8081043610641a04159816226ea09ac015026a05644b381e10d8e10bc176859d0c250fbe07d8117020d0ede2ce8b94826b27340ac801512ce04d436342ed86aa003c2fd85d70c0e0d1c1cd836505b60aa416f82ad052904d6078842f0762136c09a82fd001e106450a89dd142e248c17681f302ea18842398a1a82b302c450c4151931e26441ff81f3072501461ca81ea802b02c420b815900a20544206840f083e00541db800f06aa0ffc59b8b5916be03cc1e78aa2876f10344da80f313760ffc14989af136e0f3c4c3401592f229740798a4906aa298c0f1836f0a620d1c5168a610be617ec01a862d0926180c26285690a1a146c00a415180a202c40a883b706aa0ffc59b805102a20edc1aa83ff01620fbc0818aa3001e077c01a840981862e2c35a825e87ff0dbc1ef834687df02c416343b7935e054402880b10d9a040c0ef89bb06de10641ef834b068e0edc1d2839303e626421efc1df0d850ede3418341937a07cc4dc4277874a185434d834a82a301440ac80b1082e05443d38a4f1496078c1b784c1145225d41aa8531068e29342fd81f30926294410d856882a3056420b8151020629720b4c0a70141054613b835502b202c402881f102d205440f1836f068214c41a382fd0bf6124c0e181c90af60edc51888c303e600bc26b8a34876f0edc17288c882a328cc01a851514de07cc0a84169882e28bc53480350b92078c1b781690a62148c533427782b225e20a8c41914d90146028841704ee103420f8a1301e71304079840902a10c9632d8a5c858f105c5ac427780a21b1c081c4310982055c163822c80a301445024063882e2cc2028c41912ce0564058841700a2107c4e68a131432078450a89dd142e15640b98035143602040318211022e182c081839b04ee166a028c41912ce05640588417064a28640f080b103e21b1c1a082fd13ba0d5400783b705be0b9445e81670af601440e480cb0b8a16cc04b43b786aa003c03485e10bce174c5cf86c505290d061aa800f054e0aac1568365071e0df41a383ef07be17c41af85d30db21b841628294864b273c4e389d1006a07cc28a89d285d7084430542c788260ffc20480fd0b5e0be4255846082b3109c175832502b2109c07882c70b2a141c44480350a2a07cc44b43258162109c20b8325135e109c0788417136a261c43482f5006a002436881f313790c961db8407068226d4079c4310982055c07942eb882e109c4b3841914261e3417584c113b90bae5028a17006a14540f98a1a81e70ffc20485af08cd02c607980b10846105c20c8b3f085e026c5a14135885e0b64175856481e70c9421180b10d7204d4079842f013608b41d885d5001e106453089590d4e2d92079c423016203cc36d8bc888a300ac228446d8056232a079c417153a108c192846d016203cc35c841714ba1adc3498b5a81e710d40798194864b04d4058846d064a13dc211842f013608b42eac419154113de211842f01360fd621783b1083216544ac803108a10c962118135016211b419280f1082e1b742288a9d105610f434b81e512aa00ac4824325884604d4058846d017f03c420b86dd08a200c40168955120a0c5c05f40b181622cb405883250dca0fd427b84230dbd13de1168a9687eb1b9420b842308da04d400783f5006a13dc31485d508d611a425245d5969e159c52d44f7806a105c211846d026a003c1fa85d508d213da2eaca5b0d4a2d4a234c0350436161a1fac33b09362f542298b49153229541e7c0350acd0c9605881350846105c2348b3f079e15e40788a970862) (q (ReplayFast.packedGroup 6 0x5cc06940e9885e284a073c0e701d1021e13c80eb00ba011c187841706820e9430385f30bea1c7c2f2808706060d0a043c08713c210ac4ef4087886e021a1a1c29b05160b221a0c9d90862281a192c1c903820fba187c0eb00ba10f4217841713bd03a6074809284f303ac02e804700420c944eb8279061e27ea13cc42f04f10c96010843104f3105c4ff412f861e2812075c04700ba03ac10d812f08320d5413c89cd142e066c50c836b068e17cc2fd871f092618ec0e2858510dd09e610d80d302e6071c50b8a190c4628520e3c36b0cb22ea2069c0d3039207142da85b716e6168c13c810481a703ec07e8117028a034c082412f80ba045601089fc81d701744ee841700ba040a043ca1d0f26130202ec04706aa017407580870aae17ec1b08115006a105c560842f159504560238355010e155c2f9871f06da03ac02e811516e2105c0978a7308622b0a097c43d085e29e208ac0eb00ba105c08a8a79086e2b5208ac431085629ea043c08701d70174206804706aa03ac2ab865d0bea17ec2d1849305820c9410d802d006a071c0e281d9039203f40a2812f02d6045420b8341149615ec4624341885e2972192c3550aae17cc38f836d082e04b60968b71064a2a7421b8b54825b0d040968a94868310f436a4325886210ac54f42c186aa155c2fd84930be62dcc16b40eb80ba011c075841705810c4e07d80fd024205720c7c1e9031e0452160c02105822c4c187c0350a290b062178b1c81d7105c01080ec80bb011c1aa805d01d6155c2fd8361058200b401a865f05fa105c46d8ac109ce2b2a160c05d042f105c53b8acb0fc21302075c05d010f008455e405d808e0d5420b841900ba0db42ab865d05e2197c34085f30be216ec31982fd06560a2c15782b117ba03ac043815b043600b401a81c7038a077c0e4821714c61bd444a42178582297452484e71191056e1768159061d021e0f18203098a070c05080a3042e14e428f84f109da021c02f80dd06f6056a187caa3106e13045ac415982b2066c1924159861e10940ac430f94621edc2608a6685db16ec2cd82d783be1ad4083405d8832105c023835500420174076821b04062c8c0cfc19f1641017620c8417008e0d54010805d03be03b410d84690d26071c2c38b1f0b7600b45d0860707360b5c3118b29162e152447a42d7964e2c542a488f281db03b454742c1884a066c0ac419f8336291a023c96713320a8417885bb0b4e067c10d8569038e07140ec81df039226ec4bc8425008e0452116c5390a7613ca0cfc2a1082e08b40cf82c1131210ac217898b13060e9418183ba858310c44da422d85ae25a20cfc417033e0db4178822c833f25fc0cf899a845b261c319866f045a0b04176830e85830b044bd430f937613944db422d936a1b2c0cd822c85e317745d08399051a155a176c421071a06240a18111044a143a16bc9610ede1302160c6cb12e10a8601089ac851f10945b3428181e2225a13fc293051e1a02137c28d097d094e0108b24849309fc1a541f183be10220f2c4350c4506ae20c8b208337125c313412d9026130459841038f1a130450940ed900e130458e40bf8c960122040c50d08b5008600a8021017e103420f8427082e020456540bf833600840c28103017e03b409684c0833f1dcc260419b80420614218809b0459061600a80ce82ff105c54e41398dae223a010c01514ee04e42118427083e008400a8a3b15a22b340b9836f088a166c5d0834706aa266209cc015027229da0a8c54905e2059c32a41398272008400a80cf08322b3c5608999085e0ec40078355013624f4568803106de140209cc01514ee005420c8035082e2b3c56581f315a60e944cc800f0bee181a067c4171595007e18f80590946064400f82a7071e0c3c16040b184da04e2054c343058100864f38015882e00540a88015152e033c0bf801501fe02c435780a9001e105c2048035006200b459f8b2d12a6008447f40518962049c02840cf819e005452940cf802a2a5c0c2842702fe02a400780150162105c59f8b45094a2d040f1819b165a10bc0678953006217342a881450b76145a0cdc579085a2f7c0cac4191685061600a8a97002a136c21380a902fe02c45968b45094a00d40f1846b168e154429185bb0d1a2d0a0bfc0151415054659f881d098103b621880ed020504de2bd862f01c7072408b867c815300544d9408181da03ca02ec1df06de0d1c2f985fb17ba2dcc316849306c217040508445020e13142e2856901ca0924054805d033e14e412981cd0b5100560588417002a0204206841f084e038c0768151026e05fc1aa83ff16b105fe206866f1742109c20f80ed082e27041b7834b07362f1c18b8194826f0054040840d083e109c09b80e282a30054040840d083e109c07180ed0d8d04de37680ed898203b40a840e38102109c20f840d002a02c420b80e3026e0d540bf81df07fe2d7c5518b5902e61a4c2a68b67083208441d7860b16c505fe1aa800f14be298c0f1836f068e17cc2fd862d0d7e185418b867114c904de0718081084e02c44bc8137081e10344c381df02e61a4c084854d137626f42cc821106de0f7c2cf41378102107c4db413588ca2e52077c50d0d32182a071c9670102109c20f840d002a02c44e684171426003c4ee8a19142a07840b980e3062e0d0449140e385ba) (ReplayFast.packedGroup 6 0x47406b41a98986221208ec1ad023a06a4107811d035a06a426441ad823a06a40de8389092906a610584ad0351047620e824b037a06e407c410f84fe06b454d40d7821e035c24d811d04ea09ec11b821d07f2185c118423781ae043c286833b046d047606b810f0676092a06bc10f077e047424b80d70713116407e411d823a185c06bc49504ea035a08ec3bf021e137c1c4811d041f06e407b410f841e07ac0d483f90952104c22b8495046e09d4219810e841f09ec105820f0993125422c80f6821f043c09584a90155040e24c842d02050bce0b382f302590df620784b28557108c15542a985520df415344c5881e0042261c0211115130618285b8897f003c0048868891f123c007800d0012215a247c48f10ca0014455448f8016001c42d42f988020fe417c447d883a11f2199c1730665095e07e84b7035e095a0d9c527086618040d9848f0a5512f621c849917a505ee0a0813f044a087c0bd80e0823b06f41c4811c88fb149c219847c872710e41c9430b86560c2a12ac1e10ae908f612a823c8977003401781f88973083c070435b80d200d45c3424595ce086c53e404d80aa0914026430b87b20c2a12dc35b0c9d095e11d825701c10046088811301f603e412d801087a7101c070822505d50ea601a858a86ef19942b442ab86ee0aaa1c9c3a905b509fe13f8a8106ae26020d6c393150d065e0d68196858b0f4c19482c4896b09d413d81d6895700d401688c4834b10ec21b81a4894b16d42f98562893b126c2198684876b0ac43404011876a0042175c3b505d50c4e1da831289170ed4260447b876a1aaa177c3b505dd11b61da860e88d70ed42a1415d876a0572234c3b50a89058e1da816288cf0ed4304423d876a08f2231c3b5097111461da847a85c70ed423142a3876a0b8a143c3b5054503861da828680e70384039444b80660c14042444785fa198a222c42d0ab5102610d83f4880b0c145fa43ff8bd217e21dac3b50fe1004e009806487fb08441fa43f7886a0b621fac55516f10fbe1728b7e84df09bc0fd43e58312132a1efc1cf04d50f562118bd4876700bc284401b8766006a1ddc46502090e661cc8bb8876f078434643b580422072135c26b03890ece1f68330874f16241cccb750b190a3e24d828e871f00042c5438d974217a429e834a86fb0f941be437986f20a721c4c24b0c521252162c2c507660ed422583a686170a64185438782aa04f21bdc14f068b049407c4343884e03c21a0c02d00160cc2187c1730209099e002861081b70f6c13384bd01b5038e07e80e301f10bc621d850485d710f42a242d7887a04fa160c2c1147a290c1ab897285830b0426c897685830d641aa8a56855f0d1412542a5838616d438f86368543029c0038094851f10cc2454281805e0b941664177950a05dc512427f86a61a8a09ac02b026909be2b884ba84a7105c59540bf817e080a127c317040508be0ff859d09260b5a10bc59b0b7618e408441ff8bbe17ec14240bf887602fa0c7c0330d1d05e6212818e82b710841c6402780f6009a0acc53f0a7211ba09bc365055a0a9200fc42702f214d400f81bd0ad9045624c842d17a5040e28684fa81e7077c09b4047862e0aaa010c02113ce040c0108047022a03cc20b8a0512ce2864509835506d6021c1a389cd0be61c7c31d8b71142a10840f9859481e7040c01080470676105c50289671426003c21680f30ab627744e680350aaa166c2d386b1142904b62868bd8820700844f38021008e04b41aa84170832045408181591432284c1b583470be61c7c31d83fd142e21bc1d78573008a182c114816282b3040c08a812d06aa00844e680871431040e20c84170206011c21c80210676156c4e68a13142a285c1d782eb04f104560108114827307842c641038042105c08189dc825b00844b3412788760f7205bc50d08b9028e0e981268113126405b4021811209fc01040898042003c150402181460d5401080890aae04b42fd8361158200d410b412d8042028c1aa80470cbe03a617e820281472664044c02106da011c074841902720d5432f86810aae197417e82af056217cc2fd8ba1082e080c38f8bdd0c5a124c0448b37006a04b40ad408983c6131426181c3014607fc02f808909b904e6010836d083203a417889bb0b7618cc0f185690986070c0ff822f03a216fc31a84dd07120e1c34040ed88721a72074c02106da011c20c80ed06aa197c34085570cba0bf415885f30bf60b0420b871f16e6124c10180e9006a04b40ac40e981d21034216813881d3156c0744203887219c2076c021008e03b420b80eb040610ec21c842d131200d44d842038ab625e2076c02105e20bb2010c021157a011c01082a106aa03b420b841916460dbc0f18203068e08442f9862d098a146c127840d081e13f4590850d1639093e59081f3163903b60238021082e1064076842d1639067e0ab81b081db067c0768b1d03be07c409b802d11e1071e20b8b1c825f105c54840eb84fe0db4137850081d30b5c524405d884a093a023c04700ba286a043c36b038e0d1c2f985fb16e6124c19285c480bb011c569805d01d20d542ab85f317ba1a0415882ad05820db4023808714ca0a3c44b81e30cce0662074c0471379021e1408a6480bb094c023c05d001e011a02ec05d13ce017402380eb010e105c074812e84f3))))) (q (q (q (ReplayFast.packedGroup 6 0x23a44d286a9005e27bc1c98b00886f005421b432b874a0caa16dc1df05b5031e0ef80c68927124c2ce822389f2088a18fc21b063d132e006800b1325132601a802f118512ae2558a28897300d451644af806a00bc4674161813218ac0b0444b87d22c021d4c44b075112b657e841916b90ec621783b089531b1c4f744a582fe2a0a244c5d515050dde28e8376852715ec149862e85b70b6c031427d84fa2ba2031c06315d109c610d8270890b23a423bc00b134911d6476800b135111b60b880d2874f078422583a688d712fc43e80071325116e25f8887000e26aa22cc4bf10d6001c4b14457897e21cc0038972818f031c225c14501c5111e0b8821b01a510de1a18a3e8813102444e800b122d1026007800d11350ad615a889d000a218a1fcc3f90012003442c43f990fa001446a43f787ee221c006886087ef001400488ee87e7166c2d386b087d7055407143e988322d8a1f3ca17082a284a056c255015a088a1f2c61107c714bc0fb43e18b0e190c2a943dd87762ac21edc55d16ae106457d43cd9596105c55843c992b210644a243c5882e25521dfc42701e222121ddc419159d0eb61688a3e852708242c181d6851b0a34149433f87860cfa05bc42d016d083e21d820e87330dbc045c5130dc60d1c04586508143176c38f858101410e4e1b781df0d3e15f40478500871723e420b88e487131d2c3a685c687070084541437f806a00bc469435d951a005454041ed83c207b219ec3c906bd009e08b80268633126c18c43398866107429383e309390c8e216850d0c1604b405b84fd067a02c218cc423082509d61838bf483b310cc293841d04ea11f206bc62506ba0764084816b08fa121419c80d706460f8414742dd82960cca16cc1df06da0e2a138c03104e10a1621183b0847b08f45d085dd06d60a120d9c43903660b6416e83ad05dd06ce18c81b305de0e4a083c41d020d0df621186b8825f04bc53e4373831a132a1b1c36f09210d661d285ac865716b41958bee820f2dcc38f85270866041c08281d902d618941b1848486a705cc01a8408866b00d42fb8be285270a4c225432d86c21a22013c2ad004d0c5618a861486570bf419a431f839e071218ec00506c10c361b681df0dc50c2e0f085750aaa07242cd80fb022e088a152c1e305490b6e0ab80e285330b6c306864c821b0e0c0864273912e21ec4378693112104361ec8299061604341b9427182ea0fd2105c10307d2024a0f5cbcd17c506ce18681b28257103c09581eb04e6082c2a3412b881e0df409584ae848709c420680468257090c09543158c6611dc0b4431388fe0f1413842d18832298215ac00d00122152159c41714a90a861808af2853b0c54302831508da0c541fb4287804224da13dc11f02420382126c11f024209ec189404d80f601320dac1b5097108f60f0821684670dac114c3570a01081e0f0821b073107fe1b581fe80a701d402941f7806205c41dd41e78a2211720d9c319050d068627286330c5a11dc050c4a5014106263168b9f09d506061088177873612720adc5b108820a82089c1e708d5044601a868a81df03bc114892a81df05dc0b88175148103960508bbf0211037601885cc81a310740d9407387e601ca049c42d0125033601a813080bf108402f409f863e060204ec4230639024e24c80ee80d3134c1f384ce80c305c41828105179601a200cc5f317ba0db400c80d9013e029c049405f82b606241f284370222081c11e8142803317cc38f844700c217ec16883610be61c7c1b68bdd07da008404980a70142027c00c809d00be198a04ec021128900660ec806d00ea006408b8113084a2c040f18ab0812700844d24061804226942fd82d106c20db4010809306a20d3c51f85f317ba0db405380a1013e09342fd82d106c21c7c14e829f056601841ed80e500421fcc37d40938be62f7405380a1013e0934072871f0be215dc04982a103ee28fc14e81df053e0ad4159806107b6037404e8653019a1f5c1bf409d8be215dc2f98b7317ba0fb405380930542039c04f823301ba163c32985cb01a20fac04e8119020a068400c406196e62f7402f8061013e005c08242d18042001c4d242af85ce00bc1d28b8884ff164c4aa427586721212114c229128d08fe4d38173130108a60b9893483db23040ef88de837f06fc15741b98636080a055c3d907060a6419585ff06fd022604482750156126428684af041608fc0dc4161865a1222055c50d085a116c0448499095e082c11481eb0156080c0b040ab8a1a08a40448499095e082c0f5842d08b602ac28182d102c309d40b382f88157058424c850d095e0224105822903d60fc412c81ed08ea02aa0b0c4990a1a12bc044820b045207ac216845b02061434216849909fa022413a84af04160ebc151816105f108a6286842d011209d411f8499095e082c13f80e10a5208a427e427f82be09d20dcc42d0a1a12640dc82a301c213f42968529049610040f5427b83aa038213ac50d093212bc044820b01f204b4216850d08ba0cf424c81bd03aa092c07081e98a5a0a8c27e40b18162092a0f3c1e903ce038209dc43d07b900e609d8463007108de115849c844f089c0704231800a1552111c1e1020d083e0a084ff079a14ca0d6c1ad12da27d41aa8a10835b06b44b2835913d906b61ab835312c5047611184fc81af) (ReplayFast.packedGroup 6 0x2c7c3038173073600f204ac4bf06760c2c591403d87fa182a01dc2f90679005e00e81af002e236c478803b1216008414e89010d2622ea01dc8af097e00f4485803b11f61a4c45c403d883e00f448188fd06aa105c01a890f0a02106421583651226026c02c89150272228a01ec8f70077086c01a84e304d6165c1fa81dd03b6105c0e6819d029a15841c4801b86aa0cd200bc1af003a12fc01d8017005a0d842f5801b132e2674194899480372b4c5628355066a2b0200bc4bf0572005c016801b0702270c2b3896e803710644de802d0aaa191410d86a703a2161c156809f1245005e01680030aee0d842eb85550b4e166c00d83b9007a0d5400b817316c100f601684c7169d006e01680030aee0d842eb85550b4e166c00d8b4706aa14041b2805901ce005e1fa8105021204c40e08095012e005c01e829481cf05c44ae401b805a0d842eb86a703fa006c156809f12a500ee25f838d157a2664569802d082e0a741f6803b0fba1f6c5638161159100ee01683ed000615dc1b084170bf6155430f829d06aa181c073850107360d94121803b02e605640b08ad0807700ec49f8171050609ba1f6c419082e0a7421184c715ae00ec04d43e382e209ba0b0c02d0aaa187c2d3859b02e60c3c199851d07ea11cc08c811b029211bc10c8160871b12fc15c838d053a0ee41e8c021168d0ee6016821b03fa161c1fa8173141d0e7e0b98590871b0a744de8381805a086c2c383f502e625aa15cc02d097e08d459242b58a32165a0fec02d06c217ec3038355068e0f44001857701ce175c2aa86450b76086c2f6801b073e07142cb822d03ba076c15b82b9039a051c06240e9806a23da01dc42f086a2b5200ec0211116008400e80e9152d007601081af158a007401d8866803b00840d78ac5003a00ec456401d804212fc01681f1003a2592074c8ff097e0ac4074850f0bae0ad40fe8294856b0b9459641fd869a1b94044819481d323fc01680e90011023e1f2893c803700b410d801b04d500ee25f803b111a217410d802d0b0e21b201dc8ff003b0ac428782b50bae2d1c00dc02d0aaa16ec1a083ed043617b41fa85970202007400d808f00760a520e8c02d06620fb42aa85bb043617b4116826b07ea165c0ee81db02da04040a481d1003a16fc0fe432985ca092215ac02d04d6086c5a34225874a12ea0d7c021152d021601a802d11c900260048084829f27c44f589f910d6132445b4143829e03e40d7813c827f119c0a18225027d0a2610d829d000a13643538b050762251a12dc9f711da13ec588422f805608bc15a894d046b030c0fd821b1716168c290422f88da086c47783f707c6221a100c36d045d04ce20b8b5a80af0e9401a821b0266080414485a70b4a2e8402b8349092213d41dc8381089a08d412d84d485d30e945f185f5071a234a148c3a5043607145d285bb0bd20a441244111874a00d410d81c5040216ec2db85e90b461904124861d022213d4194816d05d10ffe1ff83f28a732ab414e8ab2899f00cc017889e88cb27ac53f8883099e0014232453793aa27dc1d38920805700ac018802d113900ae467802b126914d60ae80f88a67077c1f5421793de085c574452f89160f6a295c1ab15b9147e19d8afc8a37071c56e41d988fa076433b4517951a008453e451595be2b8416e88e28a2700844ed450f805a00341b044c78012131a145c303006a0fcc2ee85e905160a6a249c49303fd14260068507805a131a281c17104de0c1c56643e387c6099a10bc1df042d06f60de812889ff0bf416c44fb805a031a124c3a516fd085e10b836d049113e610d82788893086c2244225829e089407044c9800a0aba09cc0310271020621680808957132425544e5858e2c021ccc1e307310c8e24c8322859f0d2401585f6831f152c2fd869081af149c20e843300660c141618297059e063c2f1836516e6035a14fc00f09c90a360198305051909265d085dd04920a7a0c4c36f06620624061444986e211242b444e5860a139203bc52700ed13c6286828e88430c141d94413806213c208ec499075e080c08e84450415047621084350825036e58081ff15e101de216811c80cb01dc018826f026201940a380da89ef21fc010887c89e300ac46844ed88421aea08ec511023906460c88619063614da042c2b1010913ae01688e886f30de40b4445f82c6117a266c3570cc10c9e1ca84cc85170a2c2fc428d851a135a178c63f178e18342a08326841f083c24c82f08343078c0d0426f805609ba11ec43d0479139e181803509dd0dde1b8837689cb00d4042828b06b5137610d837684df001413744d9805a13640028bb689b7086c26cc02d0d0d134e0f1831484c700b40058bb704a1087610e839107e2098a045c08b086f2ac416dc0211589022e045843705b600544d089eb03be038c267800b11ca059c03144cf83e200b4232c06301e6239209cc46502710b6e00a8a7f05b627aa21bc08b06862922045c01501150ea62118452871b1794140408b886e0ea4267803515e22c0c0458b0108462bc41d2803513de0e340ef85bb0bd9031e10d80c6899f0ea421b8af115062c0c2458afb13de077c1f58485055e23a21c9c00b07250ea621b84cf006a2bc40458b0106762bf40b983a913dd022e0f089ef134a0dbc04583928753077c1d444cf886e2bc45418127090a)) (q (ReplayFast.packedGroup 6 0x14340448095164500fe01f88e9007e016601088fe807f00fc0068476807f00fc01680aa807f008401f401d964a00744d6403f805a005e0f88a0a8007000c00b887d0006005c43c8003002e123c42d802d03e221aa009c36f0341000e04d8013000600fc00b8a83053a03fc2478059005603bc2aa83310aa6166c2d3856f020a042408d81e103ba01e41be894b11da1ff43ff82670292019203cc3e501d10166127848f053a031421f805900e700b40564013800600fc00b801300e604e2009c48f002602642aa85bb03e2036c1d483e68027123c042811901b208bc2aa85bb00f2046400982bc81b3107c09b40138aaa16ec03c83610bf604641d289ab161e16ac20180128007026c098803f002e123c0a380d900562a0c1018aff05fa000c45583e3122d000e2aa85bb0d1a073c0ef826b0422000c4f640d9891e036453e8981150e073c0878a81061a275206cc0d91156267c016820313460bf4277896281b306e457f84eb0027073c2aa869f07e627ca001c1cf04aa0cc42b780030aee15540c783570736198404b83f30196032406c814d02e2004c0fb414d929612744a34147828e123c09cc981150e04e40e7869f13a9051e24780850aaa07c41f989a5091e15542dd83610bf606b44fa80db13e627b41a386490d1904c6098809a827312bc53f41318262005c5414131802e13ac247801702710166581821b00b209ac09883f482732c0c10d858713dd04de2568353160504c61eb81cf047d03a64a6891701d2252208ccaed15de2684074c21b07bd036e4fb89f5076e258a03ccaf915ee0c7c4d1403f813600fc03c80171506148c24780990aaa0fcc0f889f2813300ac127808480f300fc00b807914e2005c01f8079093e0fe455c89930fae1f5446a802d0aaa169c06d853902e6094404c40db805a0d842f585fb0faa1f5c55784c9066a0d642488249069e0d441ec80da80f301e454140e7853a0c5c2e1806f04c2065a06dc2e1077a0f0203cc07911d2123c062808503e2155407340c5853a0314056c0ad11dd03160168bb7018901e6247849f00f2021406d848f010a15541f9830b01d2096a03cc43f053a10bc03c88ef11d6086c353817309a2227414288ec80f30a7401685550b7601e458682890436108c5d48b0a81d3108c31480e880f315542d3859b06c218840b98b9b061e0fd40ac810907ae05240a3821b100201e2074cb0d0da22baa06dcaf90436161c4f6409f806a19b2039c007000a229a01fc09f00e6005c1e6848f150600fc0748afb11d200b418e82310296169c5cd8afd0872079406d40e995be238c4cf814b04c618440b9894103722b8201fc08501d22bec47485550b4e166c001856b06c2186c2f584e9093e052c26c8251007e2e6c10a821302da07c4192857503b627ac17383b300860bfc24384550a760cbc11c40e9810a15542d383610bd62b7c471899f15b2145426c8263042205ac19c830b15c9027e039809f079902b645b869311d502ae11a8b02813f01cc252801700e6027c05588e8807b086c1b0855507ea165c32385bb02de05cc227803d175213d4279865707461492055c017091e00b411883610b4e02ac06281f1015a00b411880e78b4e053c05540c5818a2c2416e8b0c818b00b410d84db07ea05cc58240ad886a07fc0f28b1109b62c1a055caf309b62be204fcadf11c6091426c407380e6026e00b8ab0813300b42aa85a70b3605cc199830f07ea05240a383d70236086404c4073802e01cc4748a83091e02242868499005a155418583f316022bf404ac41d051e149c1e1833f064e0d7a039c01711d2005c0398a8281270ad41354073887e0014016849f134a0d843238b0307ae1fbc01e40598aaa16ec1b08647043617b41fa822d04d607740ed816d02e608fc0e687f9013100f62aa85bb043617b41fa822d04d607740ed816d039a026200bc017098500761aa81eb0491005e0d78017003a12fc01e8abd00b20df446d802d082e0a742aa85a707762b345658173012a2e6a02cc03d11b6007400b803d157a105c01684bf06c217ac02c83bb1582140c56582e507de24f41d4835b07360bf4039809280b3148c1dd403d802e12fc01e805906fa026c14e809f0b361554018824f113d026e016837d053a15542cd80ad005a15542d38b5f09ca0fa40b98333012b0fd40a282110645016625f809501d20d8420b85fb0aaa166c47f841900b2026c1d4809f920e0e7c484409b871624341e788be80b3148c19d867512220d1c09c836500b2228204ac4bf012a027c01685550b76166c062809b081a103c05581e117520424108817303122852055cb3716be0f3c50c409b818a106401684170aaa166c056802d06c2175c2f585fb013607cc59d89c1108a210c5b482e507de0d541e7835b052a0e740558346818b108c2298063005a0d842f582e507de0e841ce850906c2105c2eb89bf107e210450e835503be161c34f825f0afe0da414a82150426072c08c82b70189027e25f85230676106420f802d0aaa166c056809b805a0d842eb8b3d138a0b941ad83550a020bf409b8294812b00b425f85550b36105c04a84190136108c5a0839f1689026e04d809f03c204240b98b4903e62d3204fcb4b03e62d4204dc453165e2d241e78a0c812b148c0ca403d803a23c400b801d005a12fc58c809506c217ec0d581c7135a) (q (ReplayFast.packedGroup 6 0x2e14068818303260134070407f92b602645804009806a0094028801d09d2023c03f83610aaa177c2fd85d707e6224457e8831105e2d0415880090c760d543038367058a0a52047c03500a603fc046807f06160f940478afb167e2d64048c3550201023e198841700a62c044a28107022e03e4238853503260762046c4330a1a15ec317816708ba074c246812880ff001c0078884804b009455e40718a1a02240b3846103ea0cf2012c051003a049c53b8025127a0a7c558402580a601440128055159a02b41e64055860605cc013c035004e16842f180cd05760b2a012c051003a049c53b802508d6023a012c051003a049c53b8051011a2ac200ec05100aa007401c851a803b007402a8097004a2b9c549809912a100964a78447151d0076028805301fe007435684a703460754038401d80aa014404b8053003a0244051807b0a3615ec0b3807f03aa021406f806d06420fc415f8024812302440798a011406275c22c8352803b015404b805100a60074056851a803b014c07f809b0af618bc21581d503a616f413680d905be2a3c01a80e9013e007458d409f81d2086c0078092813704bc01a81c701d1024604f8091006a04ba048c12f00fb031c22c823480ab014404b805500720fac0ef84a880e3026c0948467070e055401c81bb00fa013c06a80bb00e1015602a8091154a2a5c541828d1271024601a8055012e024400780c28123025c02a806b9606086c236894480ab01440558091154a01ec02980a3152e0e94252857b02ce075402a808505be037c036806b05fa05ac16480270bc5024602880ab012e00d40488b03001e03aa056c0a30af607540568084812300d401b82350436031c00780d302d62e1417e89ed0222024426b40c387ca08d44ae40ab812e014406180070156036c01a823501d715541768a1a8157025c54180ab0187221400780c281b7105c54e80cf81e62772061c87b006a08d444b40ab800e00d4055409b86f6129c0aa847a80e30bdc038409780a2025c01c83cc812f2ac453b800f15a6006c562408d806a003c07f80cf018615ec3178167088207242de807d0196025c1aa8ac480a30144589809b00a6036c075808d002503ae0758051038d03ae0288adc81b7014456e88f1164a2c641aa82248137014455e409582c6128404d4051812a0144009848b00c50256560805182120144245801280a3042424580511562025401782e5159a0ffc53b409581b62332028c10909160142046c15700f301e4044405195620194028835501d6236a028c0530006028c084842b011a12642868089012a01440ea809b04da07a2084c109021a003c1aa8417120a03ae01782e501d5043608483cd0026046408688e9005e046c582830309de27c208dc02f055e0b9c1968b0d08760f844f9411995f6004c08688e9005e0abc17383610aaa17ac2cd85bb059a088c1cd8b01046e2c0a087c1d309c2061a086c00b11d1042659f83cd00260414005802f05ce0d8419685eb08420ecc17e8417001607ec20d8af512860dcc0c6814504ca01d40374105882e23a2075c50106c203ac196836b0bd6175c2af8405021a0a52046c03f14e9012621e822b04060ebc024829905e2062c04640e381da080c1d7822b009211e410740538a5e014c1ed815101c5014e02984888203024c0c081f881df2ab40108abe81d322041238ae680c3225419d889080a7014c13e402796e61c7c14d80270209014e07183db0af618bc0b381170412075c12080e9011619a406283c902e20f94082800f0b360b5456e8171060a01840d382df00a503a62bd862f096a03fc2de40e380260f7206dc28b11b90366070848d08bd02ce20080b2818b0bd44d240ad80f6064c05640b583262e12056c0df00d5027e1298ae6813703840b183448133003c1f2408581c205741a2403f802600fc032c4cb1152003c46a403f802600fc46c802111a900fe0168013007e01940098ac50aaa0fcc1b08013010a00845598ab7086a07fa042c55507e6004c1ee81e5159901965558021157500fe009803f11c222a446c88d7066a0d5446a403f8026027c1b085eb158a2ac4560832915a5004e01f84a5000600fc032808b00260df414e8203075e082c2444013807e261c252800300ca022c217803f01360a7414b80ad010a00541ae8099150a2a2c1428013151102b60f8808480cb00fc032809b8cfe233c00788a6813300ac14380210825021628989d480e7143404a808880cb00fc03284a5085e00fc28b81af150208044ea4065807e129401f88d3007e12245418a8f152e261c54a8355005e0b9417484bb010e0cb4552839b154613c454f405981c605141c7403f800600fc045805900ca0df403984750116093c1d3840880e7000c01f806500b20264045837d03e2093c29b406580ca000433c80c70cf50196001803f0116016414e807303e227ba02cc015007f016401f88e9005a12142aa83f315f900fe02c88e9007e019402c808500b21212042c02d03e2030c0fd85550662024c5c585a30b360c9411185750136041c4fb406580b2267c471800b005a07c44f4405980b2019401f800d005a030c5c585550b36088c0fd85a303e2142404983250386026c0428a148137045c08080b501f102161988107143101964788065007d01e601d812c80cb142458f802d001a06ac0e384990616) (ReplayFast.packedGroup 6 0x6ac031c4990a1a006c05b84fd0a5a0e12030c8f100b304b4216857b08c212dc28881d680af0fec02ac40106bd014e0bc801a80a3289c5128871138e0ed4515404f866e17f4154404782ae10c4023817a809b0484216827b02c6079a024c36f0065011e090820501ed00f601f803c80730dc40f183788067078c2854027805a001411a4025800e08a2011c34d01120b0200eca2b0042289200dc573049a14d200bc4690442089a009c023090202cc0db4009815e095c07c400380662e1c13a40018012000c09d8151094a000400980150012005c21c8001004e004a00bc001002600240018151002e006c1038132802f000400b8009000605441e24001802e004c0008945074e2c0200dc0130002111c5b34017802600240018151002e0a740c28afd02e6034c10d824f1605005e00980010012014c07f801708722f7c0128428802f004c001800900a6007400b801b004201245a0401d8072007200dc009000604ec00d40398012004c21a8025804a009e00080090006054428d82c709261b92012c009086a000456e8af109262c0200ec0090006054409d801300360004139851b058e04cc25482b10891005e00e831b0169000600480030276054425280ff0012000c09d8001002e00940a8818506fa01ac5584025862e01ec03680e7017219a200bc0090006054400b80390012014c0008003008e10dc012804d009e003c0108026809f05cc4a28add15e20c2416c89ee809b014c004800303ca054435b851e804b028c24b8024808f002402981e50026011c024c009000604ec13c801b04360f42023c00900a6079457e8021168100e600480030276054425240258366137c0fa84b303aa0214136852908720ebc151850480030024001813b0001005e00b89b48003002400180ff004a0df4023804900a20124004800302a2000401c4049927a11ac1f28a768003000403e845a808f108c18b809d008e0a9c1ba80a905de039c027403987ca09fa013c3e512a500960098025004e0024001815100421b92013c00915ba2bc428f8a8302e6080c27f89ee804b004c004805303ca000c0a8801b026605fc004800302a213e435b401b960627bc541869315f9004e001800902a20f32001c01b0916004c012800314ee002414e8038804b0024001829d00ca009c55940038026006c02980250012000c01e83af007f040c12c860a807b028c04a40398072142401088d880730084563402791aa141c5384025807e29da00dc01b136a105c4d2801b804a0f3400a80090072009c029801b11d2002c0048039004e00941e68053007a012427281e1026a2512024c43d0d2e11fc18983cb05f61004095403d853a2bf2013c009004a0f34029849708462f240094025801200e401280e30091009628d802700120f3401c8025047a1b92012c027004a0b1a013c009079a00e40128b01047a0a82012c51b004e0024029803903ca00f4012800b087a0bc41cd8417167e25541aa82ce807b002401c83cd0586085c578403980260f32012c497087a009416b840b031605f410f80e103a6138425883c70531009624b8153021e04fa00dc499017d002600489af007a01542bd81c901fe00e401b800900a60094026801b137a26cc1488986803726044d5801b1345015602a848b00790156009804d8012266201ec009136a002400b401b80a6127c088851900ad005e20b89a480130024245801a801300f4004801701160054232403d802e03ba00dc063002f005c00d8035007a00e40678a768037005c004808b00a603fc01e80390af618bc01281c9022e006c02680070aaa097c2dd81c51436086c4ee404d911621ec44b82911109006e2358ac514ee2b4c00d8ab0807b005c004808b0916000a00bc017079a0024045803d01fe013401a8051802a2a0a026c1550d5a068c2de81bb028602f4025403d802e0f34004808b009a001c2aa85bb01fe00f435681a3039216f42e78142807b155402981f113ba282c3c58a13007a0fcc50d852314290136445886f03be14cc0f8887b07320164063817300c2225a00bc00901160f340098017009a00bc0f6885f099e242447f88bd01820dbc053890709a60394335890a809b005c004808b079a0134003830b03e22862026c89510be21bc1c9888a802f002404583cd002e00bc013c1051209005e029849700260f54013800700a6125c1ea8017009a07c4509404d800e07c445e84c91435009e42f888f1116225c00582ae8013014402a8027001201c2012c025009901c60798a0480ab002456040278012018a00ec0a302ba1284042400980a6014400e80ff0012009c026851a804f00240298051003a03fc28d802588661264286857b0c5e02340ea81d3024a07a40424009804a014c028801d024e03fc0048027094a0136216850d0af618bc0b3805508ba074c0de402780a612640938a83152e0d54043817f00e62a8a004c025003a014402980350012009c026805500e2003c1f2855507e6255a038cafd128a130457d4055885a1434317816705e61174092824a809b009c0298055009a1adc02a8afc809b10b40384027806a009c026800f06160f944ad809112a501360138945074e11b403f821102ee035a013c03500a602b4013804d001e0c2c163404d95f6016c580402780a602b4051804d05fa0c44013816b08fa07641a28494809b)))) (q (q (ReplayFast.packedGroup 5 0x12dc015826903aa08ec09e8141021610441c8821d00d20692015c407084a044a00ac01515e200ac54b4015803e2bc400a803d158a2d141b88039055a0ac444586f503320724052803280732b1400f82a503921bd44d98039111500f6578803d006200b44a988ff00a6065201ec42501e212fc16d86e5046a114c5a3401596322bc400a8ac4807709740644023884a008a01bc48b0565005e203843b002d00ae24586e4804b11440a983d28047054c089401f93de0084505400d877e2b72001c03502ea0c1c06e8003041a019a005c00100160a5c015801e801700340058001148d007e0068a3a801700040068023003e002c10182fd004a28f432f89c8804b0084529401f9472008451b400d885a03fc2ad819f001a00ec00f8037004a015403c4025804a2bc42258aff15d212144d2837f046500960108194803f00ec006819f085a156c1a18115003e13dc07782db13ca12bc4c98aaf156e2ad41b780248077080c17e811d001a067c216855b01fe0f74244844b0076031401582d306e2078c38f80a106820654473403b8d9e27ba006c1670c5e15ec0228059096e047c151800d03ae09a4041804d070a128c0f7849b00ed0036317811f02ce10b4031400b9492002c51f800d05a200f4168800d0c16084407a845709721b24135400d85a2008c1d5839b01ea00ac14b8499011214341af83950962072401d800d12ee003c4e5815b0b5a21d418281f5125900ee01a86bd03ea0142006c02307360d242fa85e5059a0b7c0b3812c8017002c1d684990a1a01e401f816502c6074c25881b501f5002e464800b033e12ac524839b0046003414085e7173e0d24529400d80460e6c0fc8a3c8017002c0068972805710b401b8319006e007c0238037083e00ac0258089009e01e401d815f0102015c125404f84060ebc105404b806e007c1d6404783e60eb2015c0370d42022c00f8a4901ea005400e8a3d12e621cc4e4803508860ea4522401f822a109c1a180470f820ea403084c5009e048401581670af6075c12082690106012c026801f037d00ae00a82f9076200ac0324061884e1f0408a82930752011c1a18061002a12bc032cb01134a2214578844313dd0186076801515d100de52380370a56047402a4037806e0474295403780c200dc0358ad880c300dc0a8805900ca2b6201bc2c3006e14ac02ac42d09321434044815f02ce00ec040857302c60a8c01f84fd075614a42968055016100de1618061006e2b74035c079035501860d8842d00c229f4471803500b22b6c317857b008a12dc08f82a300c622040e4899f15c60d5c0ad89e880c301844788065885a18bc25b811f0546) (ReplayFast.packedGroup 4 0xd4017804911d207243568a828013005421b800f003e078c1b780190686002434184dd0bda16d45ee801b053a22240b489ae801300641a18437001e007c0f1836f003a009414e8009130e21ec18a8a9e80130064213801102420b8c24582eb08c60022012c00f00422ba200ec437001e007c0f1836f06c609dc2f98bdd0036017c4c3816910f5006e00f843703c6003c1b789b702d2224200cc00f0026008456e401380260056000801c8027003c00f8021002600540d4801915fe0e5c4d24015802610dc07886f5024610940e480150895004e007801f003617cc00c871f0cc60bf40d4857302460114012862f02c617640094025886e03c437a8123084a072400a84e48037003c21b8021003606a407886f5024610940e480151601006e0078021134a007c1b6834b073615cc003801b1606005c2768a8315fa00942738ae8804b007c007836d086e0084360843905fa066c3318b0103c6028200dc00f004226940038573003e0db421b849115d200945418027046a086c4748031003625140c8817915fa0ddc580401d801e008451f4015803e0dc415280290065003e00a800112ee28f4007802b003a00b41808a54805b00540008a390016296c11a8035005a29240a888c68057005400080371479008e212805f080e017401180f901fa)) (q (ReplayFast.packedGroup 3 0x269400380a70b6207ec19584410ae22c0c266833b15fe2bf4029800312890026007802111d1001600a800f086e00840138005088a2c0a002c035000a07ec2f2841b0aaa169c00784370126084400c8015084e0af41cd802115f600d400c82e7029609441d98041008605ac17e80750196120c155806f00750006000800f004228fc004800f00422c0c005800f00422ba400c801f086e078c007836f004212f457f85311349002e00c8427002204841a180090036225c00b887b00b6002c447401b8012006c00e8019084e004409089bd002e261a00ec009003626f402d800b1369006e00f843703c6003c01085d1014e) (q (ReplayFast.packedGroup 2 0x1400180150032003c21b802115d20a741be8afd1606009c474815115f62694003841504e22bfc0298944800b00141c1800e800b0054000800f0042008c58040038002003c0108b0100060054007802100462a0a001c0150026003c010800d001e00040108b01003e00d400c800f086e005401080050012) (ReplayFast.packedGroup 0 0x26003c0108015001a000400780211602))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19229 : (runProg 6 (evenMask 217) (s19229,get4 s19229 0) p19229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [15] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [63] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h67 h73 h77 h82 h98 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s19229 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6565 u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1431 32),(R Z7366 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2481 112),Z3721⟩,⟨⟨Z403,(R Z6839 u98 98),Z403,Z403⟩,⟨(R u96 Z1655 96),(R (R Z7645 u98 98) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2837,Z5448⟩,⟨⟨Z941,(R Z7018 u105 105),Z941,Z941⟩,⟨Z1988,(R (R (R Z7757 u52 52) u98 98) u116 116),Z1988,Z1988⟩,Z3155,Z5741⟩,⟨⟨Z1181,(R (R Z7228 u74 74) u98 98),Z1181,Z1181⟩,(R u48 Z2243 48),Z3427,(R Z6248 u75 75)⟩⟩,⟨⟨⟨Z187,(R Z6636 u105 105),Z187,Z187⟩,⟨Z1501,(R Z7390 u75 75),Z1501,Z1501⟩,(R u113 Z2614 113),Z3825⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6898,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1796,(R (R Z7675 u52 52) u116 116),Z1796,Z1796⟩,(R u50 Z2957 50),Z5543⟩,⟨⟨(R u82 Z1017 82),(R (R Z7058 u75 75) u98 98),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z2024,(R (R Z7784 u52 52) u116 116),Z2024,Z2024⟩,Z3228,Z5834⟩,⟨⟨(R u32 Z1209 32),(R (R Z7249 u74 74) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2306,Z3519,Z6404⟩⟩,⟨⟨⟨Z270,Z6675,Z270,Z270⟩,⟨(R u96 Z1557 96),(R Z7593 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 Z2745 50),Z3869⟩,⟨⟨(R u77 (R u73 Z656 73) 77),(R Z6930 u75 75),(R u77 (R u73 Z656 73) 77),(R u77 (R u73 Z656 73) 77)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R (R Z7706 u52 52) u89 89) u116 116),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,Z3018,Z5581⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z7128 u98 98),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u112 Z2073 112),(R (R (R Z7819 u52 52) u105 105) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5956⟩,⟨⟨Z1255,(R Z7285 u74 74),Z1255,Z1255⟩,Z2373,Z3591,(R Z6452 u89 89)⟩⟩,⟨⟨⟨Z316,Z6730,Z316,Z316⟩,⟨(R u96 Z1606 96),(R (R Z7620 u52 52) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2785 u114 114),Z4900⟩,⟨⟨(R u77 Z765 77),(R Z6991 u89 89),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1928,(R Z7737 u98 98),Z1928,Z1928⟩,Z3082,Z5688⟩,⟨⟨Z1137,(R (R Z7176 u74 74) u75 75),Z1137,Z1137⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z7839 u52 52) u116 116),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3337,(R Z6144 u105 105)⟩,⟨⟨Z1375,(R Z7339 u75 75),Z1375,Z1375⟩,(R u112 Z2429 112),Z3661,(R (R (R Z6510 u52 52) u89 89) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6580 u52 52) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1450 96),(R Z7374 u75 75),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2485 112),Z3742⟩,⟨⟨Z472,(R (R Z6857 u52 52) u116 116),Z472,Z472⟩,⟨Z1723,(R Z7650 u98 98),Z1723,Z1723⟩,(R Z2866 u52 52),Z5505⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7025 u52 52) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1996,(R Z7762 u98 98),Z1996,Z1996⟩,Z3181,Z5764⟩,⟨⟨Z1187,(R Z7233 u74 74),Z1187,Z1187⟩,(R u48 Z2259 48),Z3434,(R (R Z6268 u75 75) u105 105)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6652 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u77 Z1508 77),Z7570,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R Z2626 u116 116),Z3831⟩,⟨⟨Z568,(R (R Z6906 u74 74) u89 89),Z568,Z568⟩,⟨(R (R Z1815 u67 67) u97 97),Z7683,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2973,Z5561⟩,⟨⟨(R Z1040 u116 116),Z7095,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u48 Z2032 48),Z7789,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3250,Z5855⟩,⟨⟨(R u32 Z1219 32),(R (R Z7255 u74 74) u98 98),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2329,Z3525,Z6420⟩⟩,⟨⟨⟨Z293,Z6688,Z293,Z293⟩,⟨(R u32 Z1575 32),(R (R Z7606 u52 52) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2749,Z3873⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R (R Z6965 u52 52) u116 116),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7716 u89 89) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3041,Z5597⟩,⟨⟨Z1103,(R Z7134 u98 98),Z1103,Z1103⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7823 u105 105),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3317,(R Z6036 u74 74)⟩,⟨⟨Z1307,(R (R Z7322 u75 75) u98 98),Z1307,Z1307⟩,(R u112 Z2385 112),Z3616,(R (R Z6470 u52 52) u116 116)⟩⟩,⟨⟨⟨Z336,(R (R (R Z6758 u52 52) u74 74) u116 116),Z336,Z336⟩,⟨(R u96 Z1643 96),Z7625,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2796,Z5053⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6995 u52 52) u98 98) u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1950,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1950,Z1950⟩,Z3105,Z5696⟩,⟨⟨Z1145,(R (R Z7183 u74 74) u75 75),Z1145,Z1145⟩,⟨Z2193,Z7844,Z2193,Z2193⟩,Z3352,Z6156⟩,⟨⟨Z1404,(R (R Z7353 u75 75) u98 98),Z1404,Z1404⟩,(R u112 Z2435 112),Z3668,(R Z6524 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6600,Z141,Z141⟩,⟨Z1466,(R (R Z7380 u75 75) u105 105),Z1466,Z1466⟩,(R u113 Z2515 113),Z3762⟩,⟨⟨Z479,(R (R Z6870 u52 52) u116 116),Z479,Z479⟩,⟨(R u50 Z1729 50),Z7655,(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R Z2887 u116 116),Z5524⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z7034,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z2013,(R Z7768 u98 98),Z2013,Z2013⟩,Z3193,Z5816⟩,⟨⟨Z1193,(R Z7237 u74 74),Z1193,Z1193⟩,(R u112 Z2274 112),Z3465,(R Z6276 u75 75)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6659 u52 52) u116 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1523 32),Z7575,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2714 113),Z3855⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6912 u74 74),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1822,(R (R (R (R Z7691 u52 52) u89 89) u98 98) u116 116),Z1822,Z1822⟩,(R Z2994 u114 114),Z5568⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z7104,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u48 Z2047 48),(R (R Z7803 u52 52) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3260,Z5862⟩,⟨⟨(R u96 Z1235 96),(R Z7267 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2342 u105 105),Z3542,Z6430⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6708,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1581 32),Z7611,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u50 Z2753 50),Z3877⟩,⟨⟨(R Z695 u13 13),(R Z6975 u105 105),(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1899,(R (R (R Z7721 u52 52) u89 89) u116 116),Z1899,Z1899⟩,Z3048,Z5661⟩,⟨⟨Z1125,Z7144,Z1125,Z1125⟩,⟨Z2143,(R Z7830 u105 105),Z2143,Z2143⟩,Z3323,(R (R Z6080 u52 52) u116 116)⟩,⟨⟨(R Z1333 u18 18),(R Z7329 u75 75),(R Z1333 u18 18),(R Z1333 u18 18)⟩,(R u48 Z2402 48),Z3620,Z6488⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6806,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1647 96),(R (R Z7633 u89 89) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z2810 u51 51) u53 53),Z5137⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7003 u52 52) u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1960,(R (R (R (R Z7748 u52 52) u98 98) u105 105) u116 116),Z1960,Z1960⟩,Z3121,Z5700⟩,⟨⟨Z1160,(R Z7215 u74 74),Z1160,Z1160⟩,Z2209,Z3385,(R Z6182 u74 74)⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R (R Z7357 u75 75) u98 98),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u112 Z2473 112),Z3697,(R (R (R Z6546 u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z6624,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1481,(R (R (R Z7386 u52 52) u75 75) u116 116),Z1481,Z1481⟩,(R u50 (R u49 Z2530 49) 50),Z3783⟩,⟨⟨Z518,Z6874,Z518,Z518⟩,⟨Z1770,(R Z7668 u105 105),Z1770,Z1770⟩,(R u113 Z2924 113),Z5538⟩,⟨⟨Z995,(R (R (R Z7047 u52 52) u74 74) u116 116),Z995,Z995⟩,⟨Z2018,(R (R (R Z7776 u52 52) u105 105) u116 116),Z2018,Z2018⟩,Z3210,Z5826⟩,⟨⟨Z1198,(R (R (R (R Z7242 u52 52) u74 74) u89 89) u116 116),Z1198,Z1198⟩,(R u112 Z2286 112),Z3503,(R Z6284 u75 75)⟩⟩,⟨⟨⟨Z262,(R (R Z6668 u52 52) u116 116),Z262,Z262⟩,⟨(R u32 Z1535 32),(R (R Z7581 u89 89) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2724 113),Z3861⟩,⟨⟨(R u77 (R u73 Z645 73) 77),(R Z6924 u75 75),(R u77 (R u73 Z645 73) 77),(R u77 (R u73 Z645 73) 77)⟩,⟨Z1833,(R (R Z7696 u89 89) u98 98),Z1833,Z1833⟩,Z2999,Z5576⟩,⟨⟨Z1072,(R (R Z7112 u52 52) u116 116),Z1072,Z1072⟩,⟨(R u112 Z2064 112),(R (R Z7807 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5870⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7280 u52 52) u74 74) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2359 48),Z3559,Z6440⟩⟩,⟨⟨⟨Z309,(R Z6720 u89 89),Z309,Z309⟩,⟨(R u96 Z1602 96),(R Z7616 u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2775,Z4778⟩,⟨⟨Z724,(R (R Z6985 u89 89) u105 105),Z724,Z724⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7733 u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3052,Z5680⟩,⟨⟨Z1129,(R (R Z7160 u52 52) u116 116),Z1129,Z1129⟩,⟨Z2156,(R (R Z7835 u52 52) u116 116),Z2156,Z2156⟩,Z3328,Z6120⟩,⟨⟨Z1360,(R Z7335 u75 75),Z1360,Z1360⟩,(R u48 Z2406 48),Z3644,(R Z6500 u89 89)⟩⟩,⟨⟨⟨Z379,(R Z6819 u98 98),Z379,Z379⟩,⟨(R u96 Z1651 96),(R Z7638 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2833,Z5252⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z7011,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1972 u98 98),(R (R Z7753 u98 98) u105 105),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3150,Z5707⟩,⟨⟨Z1172,(R (R (R Z7221 u52 52) u74 74) u116 116),Z1172,Z1172⟩,(R Z2236 u105 105),Z3413,(R Z6216 u74 74)⟩,⟨⟨(R u32 Z1418 32),(R (R Z7361 u75 75) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2477 112),Z3704,(R Z6553 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z6572,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1432 32),(R Z7369 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2482 112),Z3733⟩,⟨⟨Z404,(R Z6840 u98 98),Z404,Z404⟩,⟨(R u96 Z1656 96),(R (R (R Z7646 u52 52) u98 98) u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2838,Z5453⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7021 u105 105),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1989,(R (R (R Z7758 u52 52) u98 98) u116 116),Z1989,Z1989⟩,Z3156,Z5742⟩,⟨⟨Z1184,(R Z7230 u74 74),Z1184,Z1184⟩,(R u48 Z2247 48),Z3428,(R (R Z6252 u75 75) u89 89)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6640 u105 105),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u77 Z1502 77),(R Z7396 u75 75),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u113 Z2615 113),Z3827⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6900,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1808,(R (R Z7676 u52 52) u116 116),Z1808,Z1808⟩,Z2958,Z5547⟩,⟨⟨(R u82 Z1018 82),(R (R (R Z7062 u52 52) u75 75) u116 116),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2025,(R (R Z7785 u52 52) u116 116),Z2025,Z2025⟩,Z3235,Z5836⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2307,Z3521,(R Z6408 u89 89)⟩⟩,⟨⟨⟨Z272,Z6681,Z272,Z272⟩,⟨(R u96 Z1558 96),(R Z7594 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u50 Z2746 50),Z3870⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z6959,(R u77 (R u73 Z657 73) 77),(R u77 (R u73 Z657 73) 77)⟩,⟨Z1871,(R Z7707 u89 89),Z1871,Z1871⟩,(R (R Z3023 u51 51) u57 57),Z5582⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z7130 u98 98) u105 105),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u112 Z2074 112),(R (R (R Z7820 u52 52) u105 105) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u112 (R u96 Z3306 96) 112),(R Z5966 u75 75)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7289 u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 Z2375 112),Z3613,Z6460⟩⟩,⟨⟨⟨Z320,(R Z6738 u98 98),Z320,Z320⟩,⟨(R u96 Z1607 96),(R (R Z7621 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2786 u114 114),Z4920⟩,⟨⟨(R Z775 u75 75),(R Z6992 u98 98),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1930,(R Z7738 u98 98),Z1930,Z1930⟩,(R Z3100 u116 116),Z5692⟩,⟨⟨(R u82 Z1138 82),(R (R (R Z7178 u74 74) u75 75) u98 98),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7840 u52 52) u116 116),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3339,(R (R Z6146 u52 52) u116 116)⟩,⟨⟨Z1376,(R Z7340 u75 75),Z1376,Z1376⟩,(R u112 Z2430 112),Z3663,(R (R (R Z6512 u52 52) u89 89) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6584,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z1452 96),(R (R (R (R Z7377 u52 52) u75 75) u105 105) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2487 112),Z3756⟩,⟨⟨Z473,(R (R (R Z6863 u52 52) u105 105) u116 116),Z473,Z473⟩,⟨(R u50 Z1724 50),(R Z7651 u98 98),(R u50 Z1724 50),(R u50 Z1724 50)⟩,Z2869,Z5508⟩,⟨⟨Z967,(R (R Z7026 u52 52) u116 116),Z967,Z967⟩,⟨Z2002,(R Z7764 u98 98),Z2002,Z2002⟩,Z3184,Z5767⟩,⟨⟨Z1188,(R Z7234 u74 74),Z1188,Z1188⟩,(R u48 Z2261 48),Z3452,(R (R (R Z6269 u52 52) u75 75) u116 116)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6654 u52 52) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u77 Z1512 77),(R Z7571 u105 105),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u113 Z2708 113),Z3832⟩,⟨⟨Z588,(R (R Z6907 u74 74) u98 98),Z588,Z588⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7688 u89 89) u98 98),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2979,Z5564⟩,⟨⟨Z1042,(R Z7097 u98 98),Z1042,Z1042⟩,⟨(R u48 Z2035 48),Z7790,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3251,Z5856⟩,⟨⟨(R u32 Z1221 32),(R (R Z7256 u74 74) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u77 Z2331 77),Z3528,(R Z6424 u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6692,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1576 32),Z7607,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2750,Z3874⟩,⟨⟨Z671,Z6966,Z671,Z671⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7718 u52 52) u89 89) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z3044,Z5649⟩,⟨⟨Z1105,(R Z7135 u98 98),Z1105,Z1105⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7825 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3319,(R Z6073 u105 105)⟩,⟨⟨Z1310,(R (R Z7325 u75 75) u105 105),Z1310,Z1310⟩,(R u112 Z2386 112),Z3617,(R (R Z6472 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6769 u75 75) u98 98),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1644 96),Z7626,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2797,Z5055⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6997 u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1953,(R Z7744 u98 98),Z1953,Z1953⟩,Z3108,Z5697⟩,⟨⟨Z1148,(R (R Z7184 u74 74) u75 75),Z1148,Z1148⟩,⟨Z2203,Z7848,Z2203,Z2203⟩,Z3372,Z6164⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R (R Z7354 u75 75) u98 98),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u48 Z2463 48),Z3670,(R Z6528 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6606 u52 52) u116 116),Z158,Z158⟩,⟨Z1471,(R (R (R Z7383 u52 52) u75 75) u116 116),Z1471,Z1471⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3763⟩,⟨⟨(R Z481 u9 9),(R (R Z6871 u52 52) u116 116),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u50 Z1732 50),Z7659,(R u50 Z1732 50),(R u50 Z1732 50)⟩,(R Z2891 u116 116),Z5526⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z7035,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z2014,(R (R Z7770 u52 52) u116 116),Z2014,Z2014⟩,Z3206,Z5823⟩,⟨⟨Z1194,(R (R (R Z7238 u74 74) u89 89) u98 98),Z1194,Z1194⟩,(R u112 Z2279 112),Z3467,(R Z6278 u75 75)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z6660 u52 52) u116 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1531 32),Z7576,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2718 113),Z3856⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6914 u74 74),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1825,(R (R Z7693 u89 89) u98 98),Z1825,Z1825⟩,(R Z2996 u114 114),Z5571⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z7106,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u48 Z2050 48),(R (R Z7804 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3261,Z5864⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7272 u52 52) u74 74) u105 105) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2350 48),Z3553,Z6432⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6712,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1582 32),(R (R (R Z7612 u52 52) u105 105) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2754,Z3881⟩,⟨⟨Z697,(R (R Z6976 u52 52) u116 116),Z697,Z697⟩,⟨Z1905,(R (R (R Z7722 u52 52) u89 89) u116 116),Z1905,Z1905⟩,Z3049,Z5671⟩,⟨⟨(R u82 Z1126 82),(R (R (R Z7152 u52 52) u105 105) u116 116),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2144,(R Z7831 u105 105),Z2144,Z2144⟩,Z3325,Z6084⟩,⟨⟨(R u82 Z1348 82),(R Z7331 u75 75),(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u48 Z2403 48),Z3632,Z6492⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6808 u98 98),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R Z7635 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2813 u51 51) u53 53),Z5177⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7006,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1966,(R (R Z7749 u98 98) u105 105),Z1966,Z1966⟩,(R (R Z3127 u53 53) u57 57),Z5701⟩,⟨⟨Z1161,(R (R Z7217 u74 74) u98 98),Z1161,Z1161⟩,Z2214,Z3388,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R Z1411 u75 75),(R (R Z7358 u75 75) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2474 112),Z3699,(R (R (R Z6547 u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z6628,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1484,(R (R (R Z7387 u52 52) u75 75) u116 116),Z1484,Z1484⟩,(R (R u50 (R Z2548 u18 18) 50) u52 52),Z3817⟩,⟨⟨Z519,(R Z6884 u74 74),Z519,Z519⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7670 u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2930 113),Z5539⟩,⟨⟨Z997,(R Z7048 u74 74),Z997,Z997⟩,⟨Z2019,(R Z7781 u105 105),Z2019,Z2019⟩,Z3211,Z5827⟩,⟨⟨Z1199,(R (R Z7243 u74 74) u89 89),Z1199,Z1199⟩,Z2295,Z3505,(R Z6288 u75 75)⟩⟩,⟨⟨⟨Z263,(R (R Z6670 u52 52) u116 116),Z263,Z263⟩,⟨(R u96 Z1546 96),(R (R (R Z7582 u52 52) u89 89) u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2725 113),Z3864⟩,⟨⟨(R u77 Z647 77),(R (R Z6925 u75 75) u105 105),(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1851,(R (R Z7698 u89 89) u105 105),Z1851,Z1851⟩,Z3005,Z5577⟩,⟨⟨Z1077,Z7116,Z1077,Z1077⟩,⟨(R u112 Z2067 112),Z7810,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5871⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z7281 u52 52) u74 74) u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2360 48),Z3560,Z6444⟩⟩,⟨⟨⟨Z310,(R Z6721 u98 98),Z310,Z310⟩,⟨(R u96 Z1603 96),(R Z7617 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R Z2781 u114 114),Z4819⟩,⟨⟨(R Z747 u13 13),(R (R (R Z6986 u52 52) u89 89) u116 116),(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7734 u98 98) u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3075,Z5681⟩,⟨⟨Z1131,(R (R Z7161 u52 52) u116 116),Z1131,Z1131⟩,⟨Z2162,(R (R Z7836 u52 52) u116 116),Z2162,Z2162⟩,Z3331,Z6124⟩,⟨⟨Z1362,(R (R Z7336 u75 75) u105 105),Z1362,Z1362⟩,(R u48 Z2410 48),Z3647,(R (R Z6505 u89 89) u105 105)⟩⟩,⟨⟨⟨Z380,(R (R Z6823 u52 52) u116 116),Z380,Z380⟩,⟨(R u96 Z1652 96),(R Z7639 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2834,Z5309⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z7012,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1976 u98 98),(R (R (R Z7754 u52 52) u98 98) u116 116),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3152,Z5724⟩,⟨⟨Z1175,(R Z7222 u74 74),Z1175,Z1175⟩,(R (R Z2237 u75 75) u105 105),Z3417,(R Z6224 u74 74)⟩,⟨⟨(R u32 Z1420 32),(R Z7362 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2478 112),Z3706,(R Z6556 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6576 u105 105),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1440 96),(R (R (R Z7371 u52 52) u75 75) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2483 112),Z3735⟩,⟨⟨Z405,(R (R (R Z6842 u52 52) u98 98) u116 116),Z405,Z405⟩,⟨(R u96 Z1657 96),(R Z7648 u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2839,Z5482⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7022 u52 52) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1990,(R Z7759 u98 98),Z1990,Z1990⟩,Z3157,Z5743⟩,⟨⟨Z1185,(R (R Z7231 u74 74) u105 105),Z1185,Z1185⟩,(R u48 Z2248 48),Z3430,(R Z6260 u75 75)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6644 u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u77 Z1506 77),(R Z7568 u98 98),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u113 Z2616 113),Z3829⟩,⟨⟨Z565,(R (R Z6901 u74 74) u75 75),Z565,Z565⟩,⟨(R Z1812 u97 97),(R (R Z7677 u52 52) u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2959,Z5550⟩,⟨⟨(R u82 Z1027 82),(R Z7063 u75 75),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z2027,(R (R Z7786 u52 52) u116 116),Z2027,Z2027⟩,Z3236,Z5849⟩,⟨⟨(R u32 Z1215 32),(R (R (R (R Z7251 u52 52) u74 74) u98 98) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2312,Z3522,Z6416⟩⟩,⟨⟨⟨Z287,Z6683,Z287,Z287⟩,⟨(R u96 Z1559 96),(R Z7595 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u50 Z2747 50),Z3871⟩,⟨⟨(R u77 Z660 77),Z6963,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1873,(R (R (R (R Z7712 u52 52) u89 89) u105 105) u116 116),Z1873,Z1873⟩,(R (R Z3025 u51 51) u57 57),Z5583⟩,⟨⟨Z1095,(R (R (R Z7131 u52 52) u98 98) u116 116),Z1095,Z1095⟩,⟨(R u112 Z2076 112),(R (R (R Z7821 u52 52) u105 105) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u112 (R u96 Z3309 96) 112),(R (R Z6006 u52 52) u116 116)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7290 u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2376 112),Z3614,Z6464⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z6754 u74 74) u98 98),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1636 32),(R (R Z7622 u52 52) u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2787,Z5001⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6993 u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1931,(R Z7739 u98 98),Z1931,Z1931⟩,(R Z3103 u116 116),Z5693⟩,⟨⟨(R u82 Z1139 82),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2189,(R (R Z7841 u52 52) u116 116),Z2189,Z2189⟩,Z3341,(R (R Z6148 u52 52) u116 116)⟩,⟨⟨Z1380,(R (R (R Z7343 u75 75) u89 89) u98 98),Z1380,Z1380⟩,(R u112 Z2432 112),Z3665,(R Z6516 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6588,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1456 96),(R (R Z7378 u75 75) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2511 113),Z3758⟩,⟨⟨Z474,(R Z6868 u105 105),Z474,Z474⟩,⟨(R u50 Z1726 50),(R Z7653 u105 105),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2870,Z5517⟩,⟨⟨Z980,Z7027,Z980,Z980⟩,⟨Z2007,(R Z7765 u98 98),Z2007,Z2007⟩,Z3189,Z5785⟩,⟨⟨Z1190,(R Z7235 u74 74),Z1190,Z1190⟩,(R u112 Z2269 112),Z3460,(R (R (R Z6270 u52 52) u75 75) u116 116)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6656 u52 52) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1514 u89 89),(R (R Z7572 u52 52) u116 116),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u113 Z2712 113),Z3852⟩,⟨⟨Z590,(R (R Z6910 u74 74) u105 105),Z590,Z590⟩,⟨Z1818,(R (R Z7689 u89 89) u98 98),Z1818,Z1818⟩,Z2985,Z5565⟩,⟨⟨Z1056,(R (R Z7101 u52 52) u116 116),Z1056,Z1056⟩,⟨(R u48 Z2038 48),(R (R (R Z7797 u52 52) u105 105) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3252,Z5859⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7259 u52 52) u74 74) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2335,Z3531,(R (R Z6426 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z6696,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1578 32),Z7609,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u50 Z2751 50),Z3875⟩,⟨⟨Z689,(R Z6971 u89 89),Z689,Z689⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z7719 u52 52) u89 89) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z3046,Z5657⟩,⟨⟨(R Z1121 u18 18),(R Z7136 u98 98),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z2136,(R Z7827 u105 105),Z2136,Z2136⟩,Z3320,(R Z6075 u105 105)⟩,⟨⟨Z1313,(R (R (R Z7326 u52 52) u75 75) u116 116),Z1313,Z1313⟩,(R u112 Z2388 112),Z3618,Z6480⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6772 u75 75) u105 105),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1645 96),Z7630,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2807,Z5056⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6999 u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1954,(R Z7745 u98 98),Z1954,Z1954⟩,Z3109,Z5698⟩,⟨⟨Z1149,(R (R Z7185 u74 74) u75 75),Z1149,Z1149⟩,Z2204,Z3375,Z6168⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z7355 u75 75) u98 98) u105 105),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2471 48),Z3677,(R Z6532 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6608 u52 52) u116 116),Z159,Z159⟩,⟨Z1477,(R (R (R Z7384 u52 52) u75 75) u116 116),Z1477,Z1477⟩,(R u50 (R u49 Z2527 49) 50),Z3764⟩,⟨⟨(R Z483 u9 9),(R (R Z6872 u52 52) u116 116),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1734 u33 33),(R (R Z7661 u52 52) u116 116),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2892 u116 116),Z5529⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z7036,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2015,Z7773,Z2015,Z2015⟩,Z3207,Z5824⟩,⟨⟨Z1195,(R (R Z7240 u74 74) u89 89),Z1195,Z1195⟩,(R u112 Z2280 112),Z3500,(R Z6280 u75 75)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6664 u52 52) u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1532 32),Z7577,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2719 113),Z3859⟩,⟨⟨(R Z616 u75 75),(R Z6916 u74 74),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1827,(R (R Z7694 u89 89) u98 98),Z1827,Z1827⟩,(R Z2997 u114 114),Z5573⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7108 u98 98),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R (R Z7805 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3262,Z5865⟩,⟨⟨(R u96 Z1238 96),(R (R (R Z7278 u52 52) u74 74) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2351 48),Z3555,Z6436⟩⟩,⟨⟨⟨Z300,Z6713,Z300,Z300⟩,⟨(R u96 Z1599 96),(R Z7613 u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2758 u53 53),Z3883⟩,⟨⟨(R u77 Z706 77),(R (R Z6982 u89 89) u98 98),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1911,(R Z7723 u89 89),Z1911,Z1911⟩,Z3050,Z5674⟩,⟨⟨(R u82 Z1127 82),(R (R Z7158 u52 52) u116 116),(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z2145,(R (R Z7833 u52 52) u116 116),Z2145,Z2145⟩,Z3326,Z6088⟩,⟨⟨(R u82 Z1351 82),(R (R Z7333 u75 75) u98 98),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u48 Z2404 48),Z3637,(R (R Z6493 u89 89) u98 98)⟩⟩,⟨⟨⟨Z353,(R Z6811 u105 105),Z353,Z353⟩,⟨(R u96 Z1649 96),(R (R Z7636 u89 89) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2830,Z5182⟩,⟨⟨(R u82 Z920 82),Z7007,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1970,(R (R Z7750 u98 98) u105 105),Z1970,Z1970⟩,(R (R Z3130 u53 53) u57 57),Z5704⟩,⟨⟨Z1164,(R Z7219 u74 74),Z1164,Z1164⟩,Z2223,Z3393,(R (R Z6208 u74 74) u105 105)⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R (R Z7359 u75 75) u98 98),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u112 Z2475 112),Z3701,(R (R (R Z6548 u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R Z165 u3 3),(R (R (R Z6630 u52 52) u105 105) u116 116),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1490 u13 13),(R Z7388 u75 75),(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u113 Z2612 113),Z3823⟩,⟨⟨Z522,(R Z6891 u98 98),Z522,Z522⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7673 u52 52) u116 116),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2942 u89 89) u105 105),Z5540⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R Z7049 u74 74),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z2021,(R (R Z7782 u52 52) u116 116),Z2021,Z2021⟩,Z3222,Z5828⟩,⟨⟨(R u32 Z1203 32),(R (R Z7247 u74 74) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2300,Z3506,(R Z6292 u75 75)⟩⟩,⟨⟨⟨Z267,(R (R Z6672 u52 52) u116 116),Z267,Z267⟩,⟨(R u96 Z1547 96),(R (R Z7590 u98 98) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2726 113),Z3866⟩,⟨⟨(R u77 (R u73 Z650 73) 77),(R (R (R Z6926 u52 52) u75 75) u116 116),(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨Z1853,(R (R (R Z7699 u52 52) u89 89) u116 116),Z1853,Z1853⟩,Z3006,Z5579⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R (R Z7122 u52 52) u89 89) u116 116),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u112 Z2070 112),Z7815,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5872⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7282 u52 52) u74 74) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2362 48),Z3561,Z6448⟩⟩,⟨⟨⟨Z314,(R Z6724 u105 105),Z314,Z314⟩,⟨(R u96 Z1604 96),(R (R Z7618 u52 52) u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z2782 u114 114),Z4843⟩,⟨⟨(R Z748 u13 13),(R Z6988 u89 89),(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z7735 u52 52) u98 98) u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3078 u52 52),Z5683⟩,⟨⟨(R u82 Z1133 82),(R (R Z7162 u52 52) u116 116),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R Z7837 u52 52) u116 116),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,Z3333,(R Z6128 u89 89)⟩,⟨⟨Z1371,(R (R (R Z7337 u52 52) u75 75) u116 116),Z1371,Z1371⟩,(R u48 Z2411 48),Z3649,(R (R Z6507 u89 89) u105 105)⟩⟩,⟨⟨⟨Z382,(R (R Z6829 u89 89) u98 98),Z382,Z382⟩,⟨(R u96 Z1653 96),(R Z7643 u98 98),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2835,Z5362⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z7015,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1977,(R (R (R Z7755 u52 52) u98 98) u116 116),Z1977,Z1977⟩,Z3153,Z5726⟩,⟨⟨Z1177,(R Z7224 u74 74),Z1177,Z1177⟩,(R (R Z2238 u75 75) u105 105),Z3418,(R Z6242 u75 75)⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z7364 u52 52) u75 75) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2479 112),Z3710,(R Z6561 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6578 u52 52) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1444 96),(R Z7372 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2484 112),Z3739⟩,⟨⟨Z471,(R Z6847 u98 98),Z471,Z471⟩,⟨(R u96 Z1658 96),(R Z7649 u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2865 u52 52),Z5493⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7023 u52 52) u116 116),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1993,(R Z7761 u98 98),Z1993,Z1993⟩,Z3158,Z5749⟩,⟨⟨Z1186,(R (R (R Z7232 u52 52) u74 74) u116 116),Z1186,Z1186⟩,(R u48 Z2254 48),Z3433,(R Z6264 u75 75)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6648 u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1507,Z7569,Z1507,Z1507⟩,(R u113 Z2617 113),Z3830⟩,⟨⟨Z567,(R Z6905 u74 74),Z567,Z567⟩,⟨(R (R Z1814 u67 67) u97 97),Z7680,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u50 Z2964 50),Z5560⟩,⟨⟨(R u82 Z1029 82),(R Z7065 u75 75),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2028,Z7788,Z2028,Z2028⟩,Z3248,Z5852⟩,⟨⟨(R u32 Z1216 32),(R (R Z7253 u74 74) u98 98),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2319 u13 13),Z3524,Z6418⟩⟩,⟨⟨⟨Z289,Z6684,Z289,Z289⟩,⟨(R u96 Z1560 96),(R (R Z7599 u52 52) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2748,Z3872⟩,⟨⟨(R u77 (R u73 Z663 73) 77),(R Z6964 u105 105),(R u77 (R u73 Z663 73) 77),(R u77 (R u73 Z663 73) 77)⟩,⟨Z1880,(R (R Z7714 u89 89) u105 105),Z1880,Z1880⟩,Z3037,Z5585⟩,⟨⟨Z1098,(R Z7133 u98 98),Z1098,Z1098⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7822 u52 52) u105 105) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u112 (R u96 Z3310 96) 112),(R (R Z6008 u52 52) u116 116)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7320 u75 75),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2377 112),Z3615,(R Z6468 u105 105)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z6757 u74 74) u105 105),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1642 32),Z7624,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2795,Z5046⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6994 u98 98) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1934,(R Z7740 u98 98),Z1934,Z1934⟩,(R Z3104 u116 116),Z5694⟩,⟨⟨(R u82 Z1140 82),(R (R (R (R Z7182 u52 52) u74 74) u75 75) u116 116),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2191,(R (R Z7842 u52 52) u116 116),Z2191,Z2191⟩,Z3351,Z6152⟩,⟨⟨Z1395,(R (R (R (R Z7347 u52 52) u75 75) u89 89) u116 116),Z1395,Z1395⟩,(R u112 Z2433 112),Z3666,(R Z6520 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6596,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 Z1457 96),(R (R Z7379 u75 75) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2512 113),Z3759⟩,⟨⟨Z475,(R (R Z6869 u52 52) u116 116),Z475,Z475⟩,⟨(R u50 Z1728 50),(R (R Z7654 u52 52) u116 116),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z2876,Z5520⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7030,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z2009,(R Z7767 u98 98),Z2009,Z2009⟩,Z3191,Z5813⟩,⟨⟨Z1191,(R Z7236 u74 74),Z1191,Z1191⟩,(R u112 Z2273 112),Z3462,(R (R (R Z6272 u52 52) u75 75) u116 116)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6657 u52 52) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1520 32),Z7573,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2713 113),Z3854⟩,⟨⟨Z591,(R (R (R Z6911 u52 52) u74 74) u116 116),Z591,Z591⟩,⟨Z1820,(R (R (R Z7690 u89 89) u98 98) u105 105),Z1820,Z1820⟩,(R Z2993 u114 114),Z5567⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z7102,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u48 Z2044 48),(R Z7798 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3258,Z5861⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7266 u52 52) u74 74) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u77 Z2341 77),Z3533,(R (R Z6428 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6700,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1580 32),Z7610,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u50 Z2752 50),Z3876⟩,⟨⟨(R Z694 u13 13),(R Z6972 u98 98),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z7720 u52 52) u89 89) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z3047,Z5658⟩,⟨⟨(R u82 Z1122 82),(R (R Z7139 u52 52) u116 116),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z2140,(R Z7829 u105 105),Z2140,Z2140⟩,Z3321,(R (R Z6078 u52 52) u116 116)⟩,⟨⟨Z1317,(R Z7327 u75 75),Z1317,Z1317⟩,(R u112 Z2390 112),Z3619,Z6484⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R (R Z6773 u52 52) u75 75) u116 116),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1646 96),Z7632,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2809 u51 51) u53 53),Z5108⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7000 u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1959,(R Z7747 u98 98),Z1959,Z1959⟩,Z3115,Z5699⟩,⟨⟨Z1159,(R (R Z7187 u74 74) u75 75),Z1159,Z1159⟩,Z2205,Z3384,(R (R Z6170 u74 74) u75 75)⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R (R (R Z7356 u52 52) u75 75) u98 98) u116 116),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u112 Z2472 112),Z3684,(R (R (R Z6545 u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z161,Z6616,Z161,Z161⟩,⟨Z1479,(R (R (R Z7385 u52 52) u75 75) u116 116),Z1479,Z1479⟩,(R u50 (R u49 Z2528 49) 50),Z3782⟩,⟨⟨(R Z484 u9 9),(R (R Z6873 u52 52) u116 116),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1765,(R (R (R Z7667 u52 52) u105 105) u116 116),Z1765,Z1765⟩,(R u113 Z2921 113),Z5534⟩,⟨⟨Z989,(R (R Z7043 u74 74) u98 98),Z989,Z989⟩,⟨Z2016,Z7774,Z2016,Z2016⟩,Z3208,Z5825⟩,⟨⟨Z1196,(R (R (R Z7241 u74 74) u89 89) u105 105),Z1196,Z1196⟩,(R u112 Z2281 112),Z3501,(R Z6282 u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z6666 u52 52) u116 116),Z247,Z247⟩,⟨(R u32 Z1534 32),(R (R Z7578 u89 89) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2720 113),Z3860⟩,⟨⟨(R Z617 u74 74),(R (R Z6922 u75 75) u98 98),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1831,(R (R Z7695 u89 89) u98 98),Z1831,Z1831⟩,(R Z2998 u114 114),Z5574⟩,⟨⟨Z1070,(R Z7111 u105 105),Z1070,Z1070⟩,⟨(R u112 Z2061 112),(R (R Z7806 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3264,Z5867⟩,⟨⟨(R u96 Z1241 96),(R (R (R Z7279 u52 52) u74 74) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2352 48),Z3557,Z6438⟩⟩,⟨⟨⟨Z308,(R Z6714 u74 74),Z308,Z308⟩,⟨(R u96 Z1600 96),(R Z7615 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2762,Z3886⟩,⟨⟨(R Z723 u74 74),(R Z6984 u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7727 u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3051,Z5679⟩,⟨⟨(R u82 Z1128 82),(R (R Z7159 u52 52) u116 116),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2146,(R (R Z7834 u52 52) u116 116),Z2146,Z2146⟩,Z3327,Z6096⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7334 u75 75),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u48 Z2405 48),Z3641,(R (R Z6495 u89 89) u98 98)⟩⟩,⟨⟨⟨Z354,Z6813,Z354,Z354⟩,⟨(R u96 Z1650 96),(R (R (R Z7637 u52 52) u89 89) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2832,Z5189⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z7010 u52 52) u116 116),(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R Z1971 u98 98),(R (R Z7751 u98 98) u105 105),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z3131 u53 53) u57 57),Z5706⟩,⟨⟨Z1167,(R (R Z7220 u74 74) u105 105),Z1167,Z1167⟩,Z2232,Z3412,(R (R (R Z6212 u52 52) u74 74) u116 116)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7360 u75 75) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2476 112),Z3703,(R Z6552 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R (R Z6632 u52 52) u105 105) u116 116),Z186,Z186⟩,⟨(R u77 Z1500 77),(R Z7389 u75 75),(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u113 Z2613 113),Z3824⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6895 u52 52) u116 116),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7674 u52 52) u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2946,Z5541⟩,⟨⟨(R u82 Z1016 82),(R Z7050 u74 74),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z2022,(R (R Z7783 u52 52) u116 116),Z2022,Z2022⟩,Z3223,Z5831⟩,⟨⟨(R u32 Z1206 32),(R (R Z7248 u74 74) u98 98),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2301,Z3515,Z6402⟩⟩,⟨⟨⟨Z268,Z6673,Z268,Z268⟩,⟨(R u96 Z1556 96),(R (R (R Z7591 u52 52) u98 98) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2734,Z3868⟩,⟨⟨(R u77 (R u73 Z651 73) 77),(R Z6927 u75 75),(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7705 u89 89) u105 105),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3009,Z5580⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7124 u89 89),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u112 Z2071 112),(R (R (R Z7818 u52 52) u105 105) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5918⟩,⟨⟨(R u96 Z1247 96),(R Z7283 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u48 Z2364 48),Z3564,(R Z6450 u89 89)⟩⟩,⟨⟨⟨Z315,(R (R Z6725 u52 52) u116 116),Z315,Z315⟩,⟨(R u96 Z1605 96),(R (R Z7619 u52 52) u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z2783 u114 114),Z4848⟩,⟨⟨(R u77 Z764 77),(R Z6990 u89 89),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1924,(R Z7736 u98 98),Z1924,Z1924⟩,Z3081,Z5684⟩,⟨⟨(R u82 Z1134 82),Z7165,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R Z7838 u52 52) u116 116),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,Z3335,Z6140⟩,⟨⟨Z1374,(R Z7338 u75 75),Z1374,Z1374⟩,(R u112 Z2428 112),Z3651,(R (R Z6508 u89 89) u105 105)⟩⟩,⟨⟨⟨Z392,(R (R Z6832 u89 89) u105 105),Z392,Z392⟩,⟨(R u96 Z1654 96),(R Z7644 u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2836,Z5414⟩,⟨⟨Z936,(R (R (R Z7016 u52 52) u105 105) u116 116),Z936,Z936⟩,⟨Z1978,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1978,Z1978⟩,Z3154,Z5738⟩,⟨⟨Z1180,(R (R Z7227 u74 74) u89 89),Z1180,Z1180⟩,(R Z2240 u75 75),Z3424,(R Z6244 u75 75)⟩,⟨⟨(R u32 Z1426 32),(R Z7365 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2480 112),Z3716,(R Z6563 u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19229 ok19229)
