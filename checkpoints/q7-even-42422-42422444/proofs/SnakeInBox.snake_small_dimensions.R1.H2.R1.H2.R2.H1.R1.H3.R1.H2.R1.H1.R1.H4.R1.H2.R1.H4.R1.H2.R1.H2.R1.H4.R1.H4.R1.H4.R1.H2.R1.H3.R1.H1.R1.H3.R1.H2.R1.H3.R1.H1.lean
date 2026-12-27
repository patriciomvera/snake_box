import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s28912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 8855148807692109463576) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 52232104534031) (lf 88520619032596) (lf 52232104534031) (lf 52232104534031)) (node (lf 140203907735783) (lf 115458653700116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722763) (lf 981874339165716504) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 6862972507520915324956) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 135250735710312) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 11140481062) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 16778756283) (lf 7379535385880762466334) (lf 16778756283) (lf 16778756283)) (node (lf 6241869907) (lf 137448081276936) (lf 6241869907) (lf 6241869907)) (node (lf 140204578693311) (lf 137453047332946) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1302559) (lf 1144030864524427348) (lf 1302559) (lf 1302559)) (node (lf 9445588753034933305504) (lf 8855365006862502707272) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 9002677718788222386190) (lf 778333) (lf 778333)) (lf 3227943))) (node (node (node (lf 1006706695) (lf 3277179) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 6862972505321892069400) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 891803996489564198) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372022478413690945710) (lf 9224317874148572020756) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95118293082253) (lf 981874339434151964) (lf 95118293082253) (lf 95118293082253)) (node (lf 7986421815) (lf 9150422815860589019164) (lf 7986421815) (lf 7986421815)) (node (lf 16443482325) (lf 9224002615577585745928) (lf 16443482325) (lf 16443482325)) (node (lf 69827377979451) (lf 891803992932794406) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 117110136316053) (lf 954862087988478004) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091067) (lf 9298059819944828796958) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855819) (lf 639588119879991308) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 909835981346619442) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 7600743184681767469072) (lf 1319057) (lf 1319057)) (node (lf 118210990497927) (lf 1071945231127920648) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 111060204470286) (lf 1810593) (lf 1810593)) (lf 3326259))) (node (node (node (lf 891803995215036551) (lf 3539327) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 3288719405) (lf 7527109335172172431384) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 2105448) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 115459727441956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81605370723245044522893318) (lf 1116982328389730334) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1515577) (lf 6715371534432717832222) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 666607518621007880) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004481663163) (lf 1071947978162143270) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1253401) (lf 1135007172595253302) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 7379535391378320605224) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 7748371178268217606156) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 9076707920249398837318) (lf 3383707) (lf 3383707))) (node (node (lf 1324083581899038726) (lf 6715371526736136437776) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 972891882211819656) (lf 1157540562351046668) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 958573) (lf 909805197302775822) (lf 958573) (lf 958573)) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 1116982327450206224) (lf 92919001391241) (lf 92919001391241)) (node (lf 16174686381) (lf 6862900449926877265948) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 945864784204152902) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 9076689887159191650340) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 1134999476013858856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 7600842271570151194654) (lf 12416622745) (lf 12416622745)) (node (lf 8120901717) (lf 9224110701968642834440) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975676) (lf 115462009143366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1270046982769180682) (lf 1117002669690388552) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 1056829) (lf 7600959373956556062766) (lf 1056829) (lf 1056829)) (node (lf 6376087583) (lf 134149814779916) (lf 6376087583) (lf 6376087583)) (lf 3211543)) (node (node (lf 22542605918217) (lf 6862891440528599253016) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398212746) (lf 88520216346638) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846282987) (lf 7305649324896429572116) (lf 16846282987) (lf 16846282987)) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 6420223625954293252120) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 1125988427461771284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 134150351650836) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155085) (lf 1144003925751349272) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 6862999529118679597084) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544308438262509879316) (lf 1126030759531855982) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 113643749955258445145505848) (lf 11140923430) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 46732801155093) (lf 927837191689322542) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 7896044219945569435678) (lf 4094124077) (lf 4094124077)) (node (lf 6376087627) (lf 1098953083654127624) (lf 6376087627) (lf 6376087627)) (node (lf 9445881521099734106334) (lf 16509747304) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 104464343359630) (lf 1135024764781297750) (lf 104464343359630) (lf 104464343359630)) (node (lf 1736904) (lf 725156514947497992) (lf 1736904) (lf 1736904)) (node (lf 778273) (lf 738668411193950222) (lf 778273) (lf 778273)) (lf 3424553))) (node (node (node (lf 122887) (lf 3391869) (lf 122887) (lf 122887)) (node (lf 91277957943850287122137102) (lf 8043564126041450856472) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491791) (lf 1071947981584711718) (lf 131406606491791) (lf 131406606491791)) (node (lf 111225898279994892218925104) (lf 1098959680724369428) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 774704907479523466) (lf 774708756708950046) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 65424633258023) (lf 8043699236229295472668) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 78074452492296) (lf 1761367) (lf 1761367)) (node (lf 1702429936633724986) (lf 909818391442309158) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 954862087250813074) (lf 1116991674574110772) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12684992669) (lf 7896134291938117009438) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051466) (lf 6124985642184786214924) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3227907) (lf 1071967769371164722) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 6862891436130552741904) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575462789254) (lf 725157614727577612) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1712289) (lf 130851414065166) (lf 1712289) (lf 1712289)) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 756694357259911184) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703017) (lf 8043699234030272217112) (lf 3288703017) (lf 3288703017)) (node (lf 5436416017) (lf 15973228654) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 134151425392676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 113811198828687) (lf 783718705078321192) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 7822176178857304195102) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 9076464691784659927048) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034554964132026) (lf 9003083055948826001446) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 972865490711117960) (lf 927843788759089210) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819325087) (lf 6862999537914772619308) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 91268860657676) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 9076870049835984470086) (lf 3244301) (lf 3244301))) (node (node (lf 96218610196615) (lf 7379481334988652527632) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500821782538) (lf 1098966829160628236) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911047) (lf 1071934784022577166) (lf 16040911047) (lf 16040911047)) (lf 3244363))) (node (node (node (lf 756688309946753158) (lf 734173610880778264) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 32439284441139) (lf 7822131141761518780444) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823237144659) (lf 1098987171535028294) (lf 185823237144659) (lf 185823237144659)) (node (lf 69826975031351) (lf 945846088681275428) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 97316511015053) (lf 819749701120606252) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622809) (lf 6715425577628246376478) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 7748380183268449107976) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 137452242026566) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 963882481382768716) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9371783759039157452854) (lf 1564857) (lf 1564857)) (node (lf 8523604047) (lf 76973062111244) (lf 8523604047) (lf 8523604047)) (lf 3424537)) (node (node (lf 57727112224777) (lf 6198817661073102192664) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285802504204) (lf 1107974028549603342) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7584194637) (lf 738671709997269012) (lf 7584194637) (lf 7584194637)) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3309943) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 7600815246673852039192) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 909817295487451172) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 81370840186900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42333143965709) (lf 783715955829489692) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 7896026204447548293148) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 119311307530389) (lf 6124949611188743929864) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 137450094542886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981059645553156100) (lf 1116988376039227438) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4094074909) (lf 9297996769550045495326) (lf 4094074909) (lf 4094074909)) (node (lf 8255135827) (lf 1071931485487693832) (lf 8255135827) (lf 8255135827)) (node (lf 2105473) (lf 16509747308) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 1144034163059310682) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 738678858701897736) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 7453232281387094294542) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3440941))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 131403384938639) (lf 7896017195049270280216) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 1056818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140753663295664) (lf 747687701452734500) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 918828892453732493) (lf 837759151492251678) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802102669479) (lf 9298122869240100470812) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839151175) (lf 8781289765007005958152) (lf 5839151175) (lf 5839151175)) (node (lf 139105067229371) (lf 945847188461338662) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 3691241497) (lf 900819991971561526) (lf 3691241497) (lf 3691241497)) (node (lf 4228341815) (lf 8855401012569777553438) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 666609717912698892) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 137447141605426) (lf 3318163) (lf 3318163))) (node (node (lf 3557072901) (lf 6420178585559972954128) (lf 3557072901) (lf 3557072901)) (node (lf 12101460473106039095304) (lf 738678858970333196) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892515) (lf 909805195020877838) (lf 1892515) (lf 1892515)) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 819744752043212816) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 8043744270026546003992) (lf 7583703081) (lf 7583703081)) (node (lf 16174948559) (lf 108862456250418) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 909817289648783396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842271574581174410) (lf 900812295390167080) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825541145) (lf 9297915704756752678942) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 738665109035188232) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084845) (lf 13288128562) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959676957) (lf 1080966176089964602) (lf 3959676957) (lf 3959676957)) (node (lf 17114325175) (lf 7600878309163263246382) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 9076545758776975998988) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 115455969525842) (lf 3375377) (lf 3375377))) (node (node (lf 100617059360903) (lf 7896026197850478526480) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 738678859104550926) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 1071934784022609934) (lf 15503777959) (lf 15503777959)) (lf 3391821))) (node (node (node (lf 900812294652559497) (lf 810737553325326360) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1482805) (lf 9150296715071022415900) (lf 1482805) (lf 1482805)) (node (lf 133605361361107) (lf 111061479784522) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775308983) (lf 1071946878650482724) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697043081) (lf 927836092177694764) (lf 114908697043081) (lf 114908697043081)) (node (lf 8254890043) (lf 8043591150937750011934) (lf 8254890043) (lf 8254890043)) (node (lf 14564384921) (lf 9002758780282980319240) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634616894) (lf 130855440597066) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6241361933) (lf 1144026466477916236) (lf 6241361933) (lf 6241361933)) (node (lf 1548473) (lf 9371909859828724056118) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 1125976880844701708) (lf 17114587355) (lf 17114587355)) (lf 3244315)) (node (node (lf 97318121824421) (lf 6715326495137909162008) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758980237) (lf 10805739540) (lf 13758980237) (lf 13758980237)) (node (lf 68726792233005) (lf 91269397528596) (lf 68726792233005) (lf 68726792233005)) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3506553) (lf 2483101701) (lf 2483101701)) (node (lf 96768634421388) (lf 9297915701458217795608) (lf 96768634421388) (lf 96768634421388)) (node (lf 131405532717255) (lf 1098968479837356068) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017710) (lf 1107966880112853012) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81000834017446539126980612) (lf 918823944650850332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 7822257242551085383708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416787) (lf 630578721870413832) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315055288) (lf 1071947978161668134) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670547) (lf 837768497676632116) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 7822320294045380313118) (lf 8389107741) (lf 8389107741)) (node (lf 138003542139083) (lf 9224470989938833129480) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056881) (lf 137454926381166) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 1135043456478969976) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 891801246032773128) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 9002758783581515202574) (lf 2105567) (lf 2105567)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 1071953480082833550) (lf 8855256894083166552088) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465229) (lf 17248632906) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 9076545771971115532324) (lf 16846348531) (lf 16846348531))) (node (node (lf 43433863553039) (lf 954852741804097566) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252682408119) (lf 9298140883638609985564) (lf 135252682408119) (lf 135252682408119)) (node (lf 7986667591) (lf 6124985639985762959368) (lf 7986667591) (lf 7986667591)) (node (lf 140204578857179) (lf 1071947978162110502) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 1252030385236410374) (lf 963870386754863158) (lf 1252030385236410374) (lf 1252030385236410374)) (node (lf 4228309039) (lf 9298140884738121613342) (lf 4228309039) (lf 4228309039)) (node (lf 6241820749) (lf 9224038646573628030988) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 1108016358136594482) (lf 3449251) (lf 3449251))) (node (node (lf 98967322140834) (lf 7526983229984559317008) (lf 98967322140834) (lf 98967322140834)) (node (lf 13490512009) (lf 17248124940) (lf 13490512009) (lf 13490512009)) (node (lf 133056612319394) (lf 7748524301755060109326) (lf 133056612319394) (lf 133056612319394)) (lf 3162439))) (node (node (node (lf 79790579942186610048679940) (lf 927831143100301328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702673) (lf 6346391615862070296604) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 130852689133618) (lf 14027432081) (lf 14027432081)) (node (lf 1135043461982863572) (lf 1098968476816916516) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 9346855575561) (lf 963862690173468712) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 7895981169550786134046) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 738665112659066888) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 15972810802) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959676939) (lf 927851485340483656) (lf 3959676939) (lf 3959676939)) (node (lf 9371806279240076607646) (lf 9371765740242601426990) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1826911) (lf 115458116829196) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 1108016358136594540) (lf 3490065) (lf 3490065))) (node (node (lf 8486322021408760414342) (lf 7600977371862391160848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398221003) (lf 88520215904270) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642313) (lf 9003083042754686468110) (lf 66528037642313) (lf 66528037642313)) (lf 3457359))) (node (node (node (lf 5033271307) (lf 918823944382414872) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 8043537106642709839900) (lf 64324987412501) (lf 64324987412501)) (node (lf 981902380739747986) (lf 1107996569813041226) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140204310192311) (lf 9003083054849314373668) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7674638256168252850312) (lf 1080958479508570156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12752224443) (lf 8043600158137004769310) (lf 12752224443) (lf 12752224443)) (node (lf 16711885001) (lf 9127690248) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889951) (lf 14093713490) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 990879889489035404) (lf 1117005968225271886) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1515697) (lf 8855419042361449857082) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 6051198666989325418510) (lf 14967038111) (lf 14967038111)) (lf 3440925)) (node (node (lf 101716168319113) (lf 7600770210677578252312) (lf 101716168319113) (lf 101716168319113)) (node (lf 990906280989769868) (lf 891801246838079508) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856700463) (lf 9076545763175022510100) (lf 62129856700463) (lf 62129856700463)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 828759099802173576) (lf 9150296712871999160344) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 61028197556239) (lf 1071945231933227028) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735759) (lf 9932963860) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13624254603) (lf 1080953530968047640) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 7527055294175667142684) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 137449758998632) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 108862791794726) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 837765199141748782) (lf 15944596496389) (lf 15944596496389)) (node (lf 16778772667) (lf 7527109338470707314718) (lf 16778772667) (lf 16778772667)) (node (lf 6241869899) (lf 74773770420232) (lf 6241869899) (lf 6241869899)) (node (lf 140204310388959) (lf 884840) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 253967) (lf 981902377450422358) (lf 253967) (lf 253967)) (node (lf 14295867593) (lf 88520216551438) (lf 14295867593) (lf 14295867593)) (node (lf 778329) (lf 6125057700878335901710) (lf 778329) (lf 778329)) (lf 3260711))) (node (node (node (lf 73735) (lf 3309947) (lf 73735) (lf 73735)) (node (lf 61026184060967) (lf 7379481339386699038744) (lf 61026184060967) (lf 61026184060967)) (node (lf 131406606491847) (lf 909818394999078950) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856946281) (lf 81371109064724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479126669) (lf 1134996726765027356) (lf 112710479126669) (lf 112710479126669)) (node (lf 34638307680295) (lf 9297996768450533867548) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803989) (lf 5460875831733246869512) (lf 14832803989) (lf 14832803989)) (node (lf 68727731871803) (lf 9076689888258703278118) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117110136348821) (lf 963869287243235380) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058221) (lf 7600977379558972555294) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 8781289767206029213708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 108858631045170) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 7895891089861657165840) (lf 1351843) (lf 1351843)) (node (lf 1035945575865450695) (lf 1098966828892192776) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1777873) (lf 115458251046926) (lf 1777873) (lf 1777873)) (lf 3391797))) (node (node (node (lf 1122313) (lf 734170311808974864) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 7600896311467144855576) (lf 3288719401) (lf 3288719401)) (node (lf 7583965261) (lf 884769) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867061) (lf 11006705700) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 96217938927759) (lf 1134996726899245086) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 6862945487022662680606) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 666607518889443336) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372081034555501134042) (lf 1098969576329019430) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1677893641) (lf 1144014371850010678) (lf 1677893641) (lf 1677893641)) (node (lf 8523341855) (lf 8043618178033072422952) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 738667311950757900) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 9224281872839343685702) (lf 3178761) (lf 3178761))) (node (node (lf 1324087979945549830) (lf 6420241635954756255760) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1663051) (lf 88520082128908) (lf 1663051) (lf 1663051)) (node (lf 892965) (lf 8781559984283183562766) (lf 892965) (lf 892965)) (lf 3424585))) (node (node (node (lf 110511187435657) (lf 1134996725959720976) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879653521) (lf 7379409283991684235292) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 108862456528966) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 7748542328248197529636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82209907429036952849072136) (lf 1144006675268616232) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 7895990176750040891422) (lf 16711622837) (lf 16711622837)) (node (lf 5973385241) (lf 91268592222216) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 13288407110) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1270064574955225098) (lf 1135017068199903304) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 466993) (lf 7896026217641687826484) (lf 466993) (lf 466993)) (node (lf 6376054863) (lf 135249326424076) (lf 6376054863) (lf 6376054863)) (lf 3277079)) (node (node (lf 57727112241189) (lf 7600761203478323494936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 88520216379406) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 7453223277486374420500) (lf 16040943819) (lf 16040943819)) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 6715371531134182948888) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300615) (lf 747687708901818404) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485231) (lf 135249863294996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15944059559941) (lf 734173611149213724) (lf 15944059559941) (lf 15944059559941)) (node (lf 134702859460757) (lf 8043591149838238384156) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262711230484) (lf 1108019659557224564) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 113643749955257345633878072) (lf 11140956198) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 8043618172535514284062) (lf 4094124061) (lf 4094124061)) (node (lf 8255168603) (lf 7453376393276635529224) (lf 8255168603) (lf 8255168603)) (node (lf 9445881521099733975230) (lf 16778215528) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122056529404046) (lf 1144031964036055126) (lf 122056529404046) (lf 122056529404046)) (node (lf 1736908) (lf 630578723279699976) (lf 1736908) (lf 1736908)) (node (lf 761945) (lf 8781388847497343172622) (lf 761945) (lf 761945)) (lf 3457321))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 9371729699350954491928) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297862) (lf 1107976778603741222) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 9224470996535902896148) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918820095555379338) (lf 783715955963707422) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7986405427) (lf 8043708243428550230044) (lf 7986405427) (lf 7986405427)) (node (lf 5973401683) (lf 639585917232857096) (lf 5973401683) (lf 5973401683)) (node (lf 140204713140459) (lf 8781559997477323096102) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 954862087519248530) (lf 1135006073083625524) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091053) (lf 8043708244528061857822) (lf 16980091053) (lf 16980091053)) (node (lf 1126020867820241098) (lf 81373255860236) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260675) (lf 7248609330) (lf 3260675) (lf 3260675))) (node (node (lf 3020234789) (lf 7600761199080276983824) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575865442438) (lf 725160913262510092) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9445732885817342951584) (lf 134149948997646) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375425))) (node (node (node (lf 40133315338245) (lf 774708755769425936) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288702993) (lf 7896134288639582126104) (lf 3288702993) (lf 3288702993)) (node (lf 7583965201) (lf 16375881844) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 135250937036836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6420178585566483398790) (lf 810740302842593320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825639465) (lf 7895963155152276619294) (lf 3825639465) (lf 3825639465)) (node (lf 999917878962176198) (lf 9224038644374604775432) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9298289549712696230074) (lf 9076870032243798425638) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 972878685320454292) (lf 954865386523361338) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 17114325179) (lf 8855256905078282829868) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 747674510937079820) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1071967769371410506) (lf 3211535) (lf 3211535))) (node (node (lf 100616656707719) (lf 7527055287578597376016) (lf 100616656707719) (lf 100616656707719)) (node (lf 1486230763086635018) (lf 1157559254048997388) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040911015) (lf 1098956382189453326) (lf 16040911015) (lf 16040911015)) (lf 3260747))) (node (node (node (lf 900803498022609030) (lf 756694357796782104) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 168228903354419) (lf 7895918118056491204636) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505580115) (lf 1107994370789785670) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684412239320891446) (lf 945846088949710884) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 114908697059469) (lf 837764099630121004) (lf 114908697059469) (lf 114908697059469)) (node (lf 9150418326558640242840) (lf 6862999530218191224862) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384981) (lf 747672311913824264) (lf 14564384981) (lf 14564384981)) (node (lf 69827243729007) (lf 115462277578826) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1946329101) (lf 1080976071694614604) (lf 1946329101) (lf 1946329101)) (node (lf 1564849) (lf 7896134305132256542774) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 1107962482066341900) (lf 8523603999) (lf 8523603999)) (lf 3473689)) (node (node (lf 57727649128457) (lf 6346391613663047041048) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432139) (lf 738678859507204116) (lf 14027432139) (lf 14027432139)) (node (lf 68727060930637) (lf 8781388850795878055956) (lf 68727060930637) (lf 68727060930637)) (lf 3539285)))) (node (node (node (node (lf 89070240874630) (lf 3408249) (lf 89070240874630) (lf 89070240874630)) (node (lf 103915460010125) (lf 7822176175558769311768) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 90170758856740) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 81371108622356) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 42334217707533) (lf 810737553593761820) (lf 42334217707533) (lf 42334217707533)) (node (lf 1098981675520925844) (lf 8043600157037493141532) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14832804051) (lf 76974940848136) (lf 14832804051) (lf 14832804051)) (node (lf 136905641107641) (lf 891803990382493734) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516071190675) (lf 1135002774548742190) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107765) (lf 9371783745845017919518) (lf 8389107765) (lf 8389107765)) (node (lf 8255135819) (lf 1098953083654569992) (lf 8255135819) (lf 8255135819)) (node (lf 1056895) (lf 16778215532) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 1117024659922944112) (lf 270367) (lf 270367)) (node (lf 1468216364308684806) (lf 747686057956655112) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827037) (lf 747675610448707598) (lf 1827037) (lf 1827037)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 131404458745999) (lf 7379517368183718068248) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 2105394) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 747687705076613156) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 900809546275553310) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 9371909845535072895004) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667603) (lf 9002650693891923230728) (lf 7986667603) (lf 7986667603)) (node (lf 139105067163867) (lf 9076743931454231822374) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 5838725145) (lf 918834390481076278) (lf 5838725145) (lf 5838725145)) (node (lf 4228341807) (lf 9371909846634584522782) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 8781316788803793485836) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 130849266565170) (lf 3326211) (lf 3326211))) (node (node (lf 99517413531813) (lf 6715326490739862650896) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485877768) (lf 1157515273583230988) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990891) (lf 78072305303566) (lf 1990891) (lf 1990891)) (lf 3506497))) (node (node (node (lf 40133852274697) (lf 837759150552727568) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 8855401009271242670104) (lf 7583703057) (lf 7583703057)) (node (lf 14027448465) (lf 111061479538738) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 90166933209124) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7600842271574581174406) (lf 918826693899681832) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639529) (lf 6420241643651337650206) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 7305649318299359805448) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084797) (lf 13556596786) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107160605) (lf 1116994973108994106) (lf 6107160605) (lf 6107160605)) (node (lf 12819226783) (lf 7896026214343152943150) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 9395650572) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 1098993765584797778) (lf 3408145) (lf 3408145))) (node (node (lf 127005875364007) (lf 9150404794865009737744) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 738668412871671822) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720617126) (lf 1098956382189486094) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3457357))) (node (node (node (lf 1138699) (lf 819744752580083736) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 9297870667660967264284) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410819158163) (lf 111061479817290) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204310421719) (lf 1107975676206317604) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 114910844559497) (lf 954857689941966892) (lf 114910844559497) (lf 114910844559497)) (node (lf 8254906427) (lf 6863008537417445982238) (lf 8254906427) (lf 8254906427)) (node (lf 14564368585) (lf 9076545756577952743432) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186097745982) (lf 134153975529546) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663781805736230924) (lf 963883580894396494) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 8043699252721969889338) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 1107962482066817036) (lf 14967070879) (lf 14967070879)) (lf 3277083)) (node (node (lf 101716168335525) (lf 6862900447727854010392) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793849485) (lf 9933168660) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 747678905359712276) (lf 1957999) (lf 1957999)) (lf 3440993)))) (node (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 103365905588364) (lf 8855211858086892765208) (lf 103365905588364) (lf 103365905588364)) (node (lf 113813078204559) (lf 1107975679092113444) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 7453376399873705295892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293049483) (lf 927831143905607708) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 7896044218846057807900) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 8781280757807751200776) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410180837560) (lf 1098969576328544294) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136283283) (lf 900818892459933748) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107381) (lf 7896107270340352737310) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 5460875833932270125068) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 135256305746036) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 1144050655733727352) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 909815644542287880) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 9076545759876487626766) (lf 1826977) (lf 1826977)) (lf 3195187))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410574) (lf 9150404799263056248856) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465225) (lf 14094180434) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 9224119724561060380708) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863667727) (lf 963859941058854942) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252279746726) (lf 9371927859933582409756) (lf 135252279746726) (lf 135252279746726)) (node (lf 119311441748167) (lf 81372987424776) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578791643) (lf 1098969576328986662) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1252047977422454790) (lf 981884785264377910) (lf 1252047977422454790) (lf 1252047977422454790)) (node (lf 4228309023) (lf 9371927861033094037534) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 6125057699778824273932) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 1108019656671526962) (lf 3482023) (lf 3482023))) (node (node (lf 98967590576290) (lf 7600770206279531741200) (lf 98967590576290) (lf 98967590576290)) (node (lf 114912455614601) (lf 88520081686540) (lf 114912455614601) (lf 114912455614601)) (node (lf 893033) (lf 8781541969884674048014) (lf 893033) (lf 893033)) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 963859940119330832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686383) (lf 6420178592157042720796) (lf 16174686383) (lf 16174686383)) (node (lf 16174948553) (lf 134151224066098) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982863540) (lf 1107975676205875236) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 26939175854089) (lf 981877088682983464) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 8043555122140730982430) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 8781388844198808289288) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 16375513138) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107160587) (lf 963880282359513160) (lf 6107160587) (lf 6107160587)) (node (lf 516153) (lf 8043618181331607306286) (lf 516153) (lf 516153)) (node (lf 6376087639) (lf 9396092940) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 9076897093423981297774) (lf 3522833) (lf 3522833))) (node (node (lf 8486322024707295297670) (lf 5829873772398985314328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300426) (lf 891801246435426318) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 66528037642281) (lf 6125057704176870785044) (lf 66528037642281) (lf 66528037642281)) (lf 3162451))) (node (node (node (lf 122891) (lf 927831143637172248) (lf 122891) (lf 122891)) (node (lf 64324987297813) (lf 6862963500321660567580) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 1071972170840522834) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9372063017957968363734) (lf 9224443983734231646244) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7674638256168252833928) (lf 1116987276527599660) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 8855256897381701435422) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564270233) (lf 130851011411976) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889919) (lf 14093746258) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 990895282853224596) (lf 1144027565989544014) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1515681) (lf 9150566947541339553850) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 81373390077966) (lf 17114587343) (lf 17114587343)) (lf 3473693)) (node (node (lf 6789194545579406164104) (lf 7822131139562495524888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 909815645347594260) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 9932521492) (lf 69826438094895) (lf 69826438094895)) (lf 3539297))))) (node (node (node (node (node (lf 141837671120900) (lf 3457393) (lf 141837671120900) (lf 141837671120900)) (node (lf 828759099802157192) (lf 9297870665461944008728) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 61028197523471) (lf 1098966829697499156) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 9932996628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13624270987) (lf 1116982327987077144) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 7600842270470639566876) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544200349672429731860) (lf 137449758998636) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 66528440393833) (lf 111061815083046) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004497941) (lf 900815593925050414) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 7600896314765679738910) (lf 1548349) (lf 1548349)) (node (lf 8255152219) (lf 74774038855688) (lf 8255152219) (lf 8255152219)) (node (lf 140204310388927) (lf 15972810856) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 516127) (lf 1080981569252753494) (lf 516127) (lf 516127)) (node (lf 14228750536) (lf 88520619204628) (lf 14228750536) (lf 14228750536)) (node (lf 778321) (lf 90169483231246) (lf 778321) (lf 778321)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3342715) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 7600842268271616311320) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439662223) (lf 945847192018108454) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 1098959680724336660) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 112711552868493) (lf 1144003926019784732) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309043) (lf 9371783744745506291740) (lf 4228309043) (lf 4228309043)) (node (lf 16443416725) (lf 6051171642093026263048) (lf 16443416725) (lf 16443416725)) (node (lf 69827243499579) (lf 7748542329347709157414) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 810733705035423890) (lf 981883685752750132) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12685058205) (lf 7896125284738862252062) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867210) (lf 9002650696090946486284) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195139) (lf 1071965570347876402) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 5829873768000938803216) (lf 1368227) (lf 1368227)) (node (lf 963883583378350214) (lf 1107974028146950152) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2105561) (lf 9530310670) (lf 2105561) (lf 2105561)) (lf 3424565))) (node (node (node (lf 13745036271623) (lf 734172510832263184) (lf 13745036271623) (lf 13745036271623)) (node (lf 3288719377) (lf 8043618169236979400728) (lf 3288719377) (lf 3288719377)) (node (lf 5436448785) (lf 1319020) (lf 5436448785) (lf 5436448785)) (node (lf 66528305913909) (lf 11006738468) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124972175) (lf 1144003926154002462) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655849) (lf 7379454321087469649950) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164807) (lf 8781316786604770230280) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134010) (lf 1107976775717978150) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 84628054252200188107194376) (lf 900822190994817082) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325111) (lf 9298059825442386935848) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 9002749775282748817420) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 9224317901636362715206) (lf 3211529) (lf 3211529))) (node (node (lf 1324087980348203014) (lf 7600833256674315042832) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 50033081294923) (lf 88520082161676) (lf 50033081294923) (lf 50033081294923)) (node (lf 958501) (lf 8781596013080202592270) (lf 958501) (lf 958501)) (lf 3539273))) (node (node (node (lf 110512261177481) (lf 1144003925214478352) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 108862456561734) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 9002920925262728740900) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907429036952849055752) (lf 783720904101576748) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 8043564129339985739806) (lf 12416524441) (lf 12416524441)) (node (lf 8120901705) (lf 747672308289945608) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606779068) (lf 13288439878) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1270064576834273290) (lf 1144024267454660680) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 96718788214909369626001440) (lf 8043618184630142189620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604055) (lf 137448349712396) (lf 8523604055) (lf 8523604055)) (lf 3326231)) (node (node (lf 57727112241161) (lf 7895909108658213191704) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1071945231530573838) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 7748371182666264117268) (lf 16846250187) (lf 16846250187)) (lf 3342675)))) (node (node (node (node (lf 1204363) (lf 3211639) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672459788) (lf 6862945483724127797272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 131405666967755) (lf 11007172644) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407411798191) (lf 137448886583316) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 42332338626565) (lf 756694358065217564) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702322458773) (lf 8855247889082935050268) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368595) (lf 1126034058066739316) (lf 14564368595) (lf 14564368595)) (node (lf 136905775554777) (lf 130853024677926) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10182836931263069331460) (lf 981880387217866798) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8389107771) (lf 8855274911780210950174) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694859) (lf 891787499989942280) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099197104318) (lf 15972810860) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 122058542678175) (lf 1080983768276009050) (lf 122058542678175) (lf 122058542678175)) (node (lf 1630279) (lf 725157614459142152) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 9002749776382260445198) (lf 1056861) (lf 1056861)) (lf 3522857))) (node (node (node (lf 4764852231) (lf 3441021) (lf 4764852231) (lf 4764852231)) (node (lf 105015105872015) (lf 6715425574329711493144) (lf 105015105872015) (lf 105015105872015)) (node (lf 8191291231262545068174) (lf 1125991177113255974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541456) (lf 9224480003735157653524) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 918828891648401546) (lf 810737553727979550) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7986470967) (lf 8043735265026314502172) (lf 7986470967) (lf 7986470967)) (node (lf 6376054867) (lf 7305550239107557474312) (lf 6376054867) (lf 6376054867)) (node (lf 140204713140443) (lf 9224281855247157641254) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 954862087519273109) (lf 1144013272338382900) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16980091037) (lf 8043735266125826129950) (lf 16980091037) (lf 16980091037)) (node (lf 1126021967331868874) (lf 666609714020384780) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3285391) (lf 130849266532402) (lf 3285391) (lf 3285391))) (node (node (lf 3557105701) (lf 8043483056850111528976) (lf 3557105701) (lf 3557105701)) (node (lf 1646665) (lf 666609719321985036) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 137448483930126) (lf 1925351) (lf 1925351)) (lf 3408193))) (node (node (node (lf 22541666164741) (lf 783715955024183312) (lf 22541666164741) (lf 22541666164741)) (node (lf 7583703085) (lf 8043708241229526974488) (lf 7583703085) (lf 7583703085)) (node (lf 14027448525) (lf 16510099574) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576181) (lf 137449960325156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7600770206283894702214) (lf 819747502097350696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639449) (lf 8043537107742221467678) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101266) (lf 6125057697579801018376) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372076526007534436538) (lf 9224443984833743274022) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 972878685320454280) (lf 963872585778118714) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819292335) (lf 8043618180232095678508) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 747674511205515276) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 1071967769371443274) (lf 3244303) (lf 3244303))) (node (node (lf 127005875314855) (lf 8855220860888101011472) (lf 127005875314855) (lf 127005875314855)) (node (lf 1486237360156401674) (lf 1107974028415385612) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781959) (lf 1107963581578412046) (lf 16577781959) (lf 16577781959)) (lf 3293515))) (node (node (node (lf 900812294115631238) (lf 774708756306296856) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 168229171789875) (lf 8043492070646436053020) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505596499) (lf 1126008769299300422) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672215) (lf 9224317882944665042980) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059465) (lf 900814494413422636) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 7379508364282998194206) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 747672312182259720) (lf 14564384969) (lf 14564384969)) (node (lf 115457138711704186634747998) (lf 13556842570) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4093878293) (lf 1117004868713644108) (lf 4093878293) (lf 4093878293)) (node (lf 1564833) (lf 8855401025763917086774) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 76973062553612) (lf 14967070935) (lf 14967070935)) (lf 3490073)) (node (node (lf 89464347826477860678582280) (lf 6420178589958019465240) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912724082829) (lf 1157515274120101908) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 9076536755975767752724) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 846773498580074636) (lf 7895963151853741735960) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 90170758889508) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 1071938082557018132) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 42333143932933) (lf 819744752848519196) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098979476296204436) (lf 7379535384781250838556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134705007206611) (lf 630578717978099720) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284696) (lf 91266444836902) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117108257235091) (lf 1144009973803499566) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094009373) (lf 7527172388865490616350) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 1107960283043528712) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056893) (lf 134156391448686) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 1135039058432458864) (lf 270365) (lf 270365)) (node (lf 1468220762355195910) (lf 10805641224) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1827033) (lf 747675610717143054) (lf 1827033) (lf 1827033)) (lf 3506477))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 855780697969049742) (lf 7600878297068635340824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8781650092016033906830) (lf 13288874054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 8781397866791225835556) (lf 16846332147) (lf 16846332147))) (node (node (lf 25840603766799) (lf 918823944785068062) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168998) (lf 8855419025868775440412) (lf 104465954168998) (lf 104465954168998)) (node (lf 6376054855) (lf 9076437670186895654920) (lf 6376054855) (lf 6376054855)) (node (lf 139105067163835) (lf 9224317884044176670758) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 5838921753) (lf 927841589735833654) (lf 5838921753) (lf 5838921753)) (node (lf 4228341791) (lf 8855419026968287068190) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 9002677717688710758412) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 134148204101682) (lf 3350935) (lf 3350935))) (node (node (lf 810742502202319010) (lf 6862900443329807499280) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027399367) (lf 747686058225090572) (lf 14027399367) (lf 14027399367)) (node (lf 1925283) (lf 78072573739022) (lf 1925283) (lf 1925283)) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 900809545336029200) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 9371909843336049639448) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 115459526115378) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 90167201644580) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7600842271574514024582) (lf 927833893154439208) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639513) (lf 6862963501421172195358) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 7453223270889304653832) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 852018) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660555) (lf 1135009371618508858) (lf 3959660555) (lf 3959660555)) (node (lf 17114325167) (lf 8855256906177794457646) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 108861046964236) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 1099009158747635816) (lf 3440913) (lf 3440913))) (node (node (lf 6715398561535624495238) (lf 8043618164838932889616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 747686058359308302) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 1107963581578444814) (lf 8121098345) (lf 8121098345)) (lf 3490125))) (node (node (node (lf 1006739467) (lf 837759151089598488) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 9371657643955939688476) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953375891) (lf 1071967772794011722) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204310323415) (lf 1098968476817391652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7674566190327676371080) (lf 963864889196724268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8254873651) (lf 7600878300367170224158) (lf 8254873651) (lf 8254873651)) (node (lf 16711885013) (lf 111059801817096) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711701987074490430) (lf 135253487173706) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 103914386137229) (lf 981897979403911246) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548449) (lf 8043735281518988918842) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 9224470992137856385036) (lf 14967038159) (lf 14967038159)) (lf 3293467)) (node (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027432077) (lf 17248190484) (lf 14027432077) (lf 14027432077)) (node (lf 69826572574799) (lf 747678908983590932) (lf 69826572574799) (lf 69826572574799)) (lf 3473761)))) (node (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 103365704188044) (lf 6641611576436974796824) (lf 103365704188044) (lf 103365704188044)) (node (lf 131406606491851) (lf 11141390374) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762365821102) (lf 9002902902068126203924) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 112710479093899) (lf 954852741669879836) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655859) (lf 8043618171436002656284) (lf 3825655859) (lf 3825655859)) (node (lf 16443449557) (lf 9002641686692668473352) (lf 16443449557) (lf 16443449557)) (node (lf 2056315) (lf 7748524314949199642662) (lf 2056315) (lf 2056315))) (node (node (lf 99516339658901) (lf 918833290969448500) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685107373) (lf 8043681222930297585694) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 6051171644292049518604) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 137455329034356) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 5829855753602429288464) (lf 1319069) (lf 1319069)) (node (lf 113812943986823) (lf 945844441561317384) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 9529868302) (lf 1810649) (lf 1810649)) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664227982) (lf 9371765728147973521432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965263) (lf 852001) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 11006263332) (lf 16846315731) (lf 16846315731))) (node (node (lf 81605370651179753903570950) (lf 981874339568369694) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1107989974287311014) (lf 6346436652957855711262) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415315) (lf 666607514997129224) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578791611) (lf 1107976775717945382) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1252047979033067526) (lf 1080963977066709046) (lf 1252047979033067526) (lf 1252047979033067526)) (node (lf 8523341879) (lf 7379517376979811090472) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 90169349013516) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 7748542346939895201862) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 7895918111459421437968) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 891801246301208588) (lf 14027399305) (lf 14027399305)) (node (lf 958569) (lf 9076689875064563744782) (lf 958569) (lf 958569)) (lf 3260743))) (node (node (node (lf 79791760605869319544422404) (lf 981874338628845584) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686313) (lf 6641539521041959993372) (lf 11879686313) (lf 11879686313)) (node (lf 14027399313) (lf 135250735710258) (lf 14027399313) (lf 14027399313)) (node (lf 1117027414004367540) (lf 1125990074983792676) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 44531361898505) (lf 1080956280485314600) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622839) (lf 6715398556030482104350) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 9002749773083725561864) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 16509747250) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389983) (lf 981894680869027912) (lf 6107389983) (lf 6107389983)) (node (lf 516145) (lf 9297996778346138517550) (lf 516145) (lf 516145)) (node (lf 6376087631) (lf 9396125708) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 9224480053213180903534) (lf 3178773) (lf 3178773))) (node (node (lf 1384489) (lf 6420169582758764707864) (lf 1384489) (lf 1384489)) (node (lf 1053955576194228362) (lf 909815644944941070) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129453998121) (lf 90169885884436) (lf 62129453998121) (lf 62129453998121)) (lf 3195219))) (node (node (node (lf 5033287691) (lf 954852741401444376) (lf 5033287691) (lf 5033287691)) (node (lf 93089501971846011145191444) (lf 8043555121041219354652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1089990970819895442) (lf 1108000967859552338) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9372063017957968363702) (lf 9076897052742051069988) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14161191059) (lf 1135001675037114412) (lf 14161191059) (lf 14161191059)) (node (lf 137451705696443) (lf 9150404802561591132190) (lf 137451705696443) (lf 137451705696443)) (node (lf 16711884953) (lf 134149546344456) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824415) (lf 130855977467986) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 990895282853224588) (lf 963886879429279828) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 9298140900131284402234) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 666610813532012558) (lf 14966972575) (lf 14966972575)) (lf 3490077)) (node (node (lf 828759099802173604) (lf 7895918115857467949080) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 61028197556295) (lf 945844442366623764) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 108861583835156) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211631))))) (node (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9371657641756916432920) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1107974028952256532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 130851816718356) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 111060205011083) (lf 1134996726496591896) (lf 111060205011083) (lf 111060205011083)) (node (lf 103915996881045) (lf 8043564128240474112028) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 1108016361022341230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 115459861659686) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46731190542357) (lf 918829992434565166) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 7822257243650597011486) (lf 4094124085) (lf 4094124085)) (node (lf 6376087635) (lf 1071931485487251464) (lf 6376087635) (lf 6376087635)) (node (lf 140204310257855) (lf 16375513192) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 778271) (lf 1117010366271782998) (lf 778271) (lf 778271)) (node (lf 1671368) (lf 137449759055994) (lf 1671368) (lf 1671368)) (node (lf 1056863) (lf 738668407570071566) (lf 1056863) (lf 1056863)) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567662002214) (lf 7895990173451506008088) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 131405532684431) (lf 91270270484518) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991730552880) (lf 1125981278891212820) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 112711552966797) (lf 756694358199435294) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405351) (lf 8043681221830785957916) (lf 3691405351) (lf 3691405351)) (node (lf 9003002018649834406036) (lf 6124958618387998687240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1702428837122097210) (lf 909818391173873702) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 954848893111279762) (lf 1080962877555081268) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16980091061) (lf 8043699237328807100446) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967399051474) (lf 6051198665889813790732) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3219847) (lf 1098987168514752562) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 6420169578360718196752) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 1125988426656464904) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1777825) (lf 9530343438) (lf 1777825) (lf 1777825)) (lf 3391803))) (node (node (node (lf 13745036271621) (lf 734173610343907344) (lf 13745036271621) (lf 13745036271621)) (node (lf 7583703087) (lf 7600959361861928157208) (lf 7583703087) (lf 7583703087)) (node (lf 7583965257) (lf 2105452) (lf 7583965257) (lf 7583965257)) (node (lf 8389566517) (lf 130852890460196) (lf 8389566517) (lf 8389566517))) (node (node (lf 113811198713999) (lf 774711505823563816) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 7527028273677414498334) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 9002677715489687502856) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501002938) (lf 1125991174495895590) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 828750302635262088) (lf 918836589504331834) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819325103) (lf 7527055302971760164908) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 9076536751577721241612) (lf 14832853197) (lf 14832853197)) (node (lf 3260681) (lf 1071965570348187718) (lf 3260681) (lf 3260681))) (node (node (lf 100617059377319) (lf 6715398548333900709904) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486237360290627659) (lf 1071945231396356108) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577847527) (lf 78072574181390) (lf 16577847527) (lf 16577847527)) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 734172511369134104) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 1522266157846528083) (lf 1071965573770756166) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528440148023) (lf 9224281854147646013476) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 8855220868584682405918) (lf 16711622825) (lf 16711622825)) (node (lf 5973286937) (lf 7305658325498614562824) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609204125884) (lf 130855172161606) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1270064576834289674) (lf 927853684363739212) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1564861) (lf 8043618185729653817398) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 76972793675788) (lf 6376054815) (lf 6376054815)) (lf 3408153)) (node (node (lf 26940786647049) (lf 8043483061248158040088) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249052440094493458444) (lf 1098966829294845966) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8389533805) (lf 738671709728833556) (lf 8389533805) (lf 8389533805)) (lf 3391829)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307602444) (lf 7379454317788934766616) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300559) (lf 90170758414372) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 891794094777843732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 24740957921293) (lf 774708756574732316) (lf 24740957921293) (lf 24740957921293)) (node (lf 846777897163456660) (lf 6863008536317934354460) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704738771155) (lf 5239505895649074839560) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554745) (lf 135251071254566) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981059645284720644) (lf 1080959579020197934) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4094074925) (lf 9150422816960100646942) (lf 4094074925) (lf 4094074925)) (node (lf 6107586635) (lf 74774039298056) (lf 6107586635) (lf 6107586635)) (node (lf 9445881518900173848766) (lf 16375513196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 999903581619609742) (lf 1135026963804553306) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47834058006599) (lf 725160912994074632) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 7305658328797149446158) (lf 1056857) (lf 1056857)) (lf 3375405))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 131404458746023) (lf 7600869289869380583448) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781587041621250719886) (lf 1318962) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153054011731607728) (lf 91270471270436) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 918828892453707914) (lf 819744752982736926) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7986405415) (lf 8043744272225569259548) (lf 7986405415) (lf 7986405415)) (node (lf 65426781003847) (lf 639585920856735752) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204713140411) (lf 945847188192903206) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 2080579591) (lf 837769597188259894) (lf 2080579591) (lf 2080579591)) (node (lf 1564735) (lf 8043744273325080887326) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 666609717644263436) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 135247849914418) (lf 3293443) (lf 3293443))) (node (node (lf 2751766533) (lf 6346391609265000529936) (lf 2751766533) (lf 2751766533)) (node (lf 57729259986953) (lf 1157506477490077708) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 891790796242960398) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 40133852209157) (lf 810737552788455440) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670225) (lf 9371873814539030609944) (lf 3288670225) (lf 3288670225)) (node (lf 14027448521) (lf 16778215457) (lf 14027448521) (lf 14027448521)) (node (lf 134706483601589) (lf 891802890870865956) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7600842263877932630150) (lf 837761900606865448) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 9150341752166807830558) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 90169080578056) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2072701) (lf 9076897053841562697766) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161560200) (lf 981886984287633466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819292319) (lf 8855401020266358947884) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 9002758782482003574796) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 9076870052035007725642) (lf 3293455) (lf 3293455))) (node (node (lf 127004935774343) (lf 7379517363785671557136) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486237360290619402) (lf 725160913396727822) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577781927) (lf 1125977980356329486) (lf 16577781927) (lf 16577781927)) (lf 3342667))) (node (node (node (lf 900812294652502150) (lf 783715955561054232) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 168229171806259) (lf 8855148809891132719132) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953392339) (lf 945866983227408458) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 90167202086948) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316510998665) (lf 918828892922937388) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094124083) (lf 7896017198347805163550) (lf 4094124083) (lf 4094124083)) (node (lf 16711885015) (lf 8781397851398063046664) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711704186634747966) (lf 13556875338) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4093878285) (lf 1135019267223158860) (lf 4093878285) (lf 4093878285)) (node (lf 2105535) (lf 9150548930943806783542) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 1107962482066784268) (lf 14967070927) (lf 14967070927)) (lf 3195163)) (node (node (lf 89464347826477860678565896) (lf 6641539518842936737816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14832738507) (lf 747686058761961492) (lf 14832738507) (lf 14832738507)) (node (lf 62129722466349) (lf 9224110708565712601108) (lf 62129722466349) (lf 62129722466349)) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 103365905588388) (lf 8043537104443686584344) (lf 103365905588388) (lf 103365905588388)) (node (lf 122609439695047) (lf 1071946882073083940) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017742) (lf 1098959680723894292) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 42334217805837) (lf 837759151358033948) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319459988) (lf 7600896313666168111132) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 121510330785941) (lf 630578721601978376) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445854497302812229816) (lf 91266713272358) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339626131) (lf 819754099167117364) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107757) (lf 7600959365160463040542) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 1125974681821446152) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056889) (lf 135255903092846) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 1144046257687216240) (lf 270361) (lf 270361)) (node (lf 1468220762757849094) (lf 88519813251080) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1827025) (lf 8781397854696597929998) (lf 1827025) (lf 1827025)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176731410598) (lf 7896026202248525037592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1712209) (lf 13557309514) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547))) (node (node (lf 43432789811215) (lf 927831144039825438) (lf 43432789811215) (lf 43432789811215)) (node (lf 1107989974287311014) (lf 9150566931048665137180) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7986733143) (lf 6051198663690790535176) (lf 7986733143) (lf 7986733143)) (node (lf 139105067032763) (lf 91266713714726) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5838921759) (lf 954863187500105782) (lf 5838921759) (lf 5838921759)) (node (lf 8523341883) (lf 9150566932148176764958) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 9076464693983683182604) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 135247849947186) (lf 3416479) (lf 3416479))) (node (node (lf 94569275629730) (lf 7379409277394614468624) (lf 94569275629730) (lf 94569275629730)) (node (lf 14564270279) (lf 10805673996) (lf 14564270279) (lf 14564270279)) (node (lf 1990819) (lf 1071934784022134798) (lf 1990819) (lf 1990819)) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 918823943845543952) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 10805379122) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 1071946878650040356) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1187857) (lf 954855490918711336) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 7379472335485979164702) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 7748371176069194350600) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 884786) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389981) (lf 1144016570873266234) (lf 6107389981) (lf 6107389981)) (node (lf 17114325151) (lf 9150404811357684154414) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 111060070252556) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 1108016358136594536) (lf 3457297) (lf 3457297))) (node (node (lf 8486285992611741450374) (lf 7600959357463881646096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416439435) (lf 10805690382) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584161833) (lf 1125977980356362254) (lf 7584161833) (lf 7584161833)) (lf 3359055))) (node (node (node (lf 106507) (lf 900809545872900120) (lf 106507) (lf 106507)) (node (lf 64324987412517) (lf 6862945485923151052828) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 1098989370558283850) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310323383) (lf 1125990074984267812) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7674638256168252850316) (lf 981879287706239020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751533025091634) (lf 7896026205547059920926) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564368537) (lf 9127657480) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889967) (lf 137452510462026) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 121506572181645) (lf 1080977171206242382) (lf 121506572181645) (lf 121506572181645)) (node (lf 2105533) (lf 8043744288718243676218) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 9224479999337111142412) (lf 17114587351) (lf 17114587351)) (lf 3391773)) (node (node (lf 97318121808009) (lf 7526983234382605828120) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738445) (lf 88520618557460) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 9002758786880050085908) (lf 69826572574767) (lf 69826572574767)) (lf 3490145)))) (node (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580074636) (lf 6715398552731947221016) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 17248337958) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762097385646) (lf 8781559987581718446100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112711552835723) (lf 963859940924637212) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655847) (lf 8855274910680699322396) (lf 3825655847) (lf 3825655847)) (node (lf 14564368533) (lf 9076428662987640897544) (lf 14564368533) (lf 14564368533)) (node (lf 69827377979483) (lf 891803992664358950) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 117108525703317) (lf 927840490224205876) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685107357) (lf 9150485867354883948574) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356811) (lf 78074720927756) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 137455463252086) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 6715299469142098378768) (lf 1319065) (lf 1319065)) (node (lf 127008023060679) (lf 88519813693448) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810641) (lf 108861181181966) (lf 1810641) (lf 1810641)) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 5436465169) (lf 1319016) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 108862657576996) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 1080953531370700830) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135252682399910) (lf 6641584558137745408030) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804250415303) (lf 7748299118475156291592) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578660539) (lf 1125991174495862822) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1252047979033116678) (lf 1116992774085738550) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 4228243487) (lf 7896026211044618059816) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 738667308058443788) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 909835983628353606) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 8043492064049366286352) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 945844441829752844) (lf 14564270217) (lf 14564270217)) (node (lf 860197) (lf 909805197034340366) (lf 860197) (lf 860197)) (lf 3293511))) (node (node (node (lf 110512261111943) (lf 1080953530431176720) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879686289) (lf 6715326497336932417564) (lf 11879686289) (lf 11879686289)) (node (lf 16174948497) (lf 909835987185123398) (lf 16174948497) (lf 16174948497)) (node (lf 1135041812513849524) (lf 9002902910864219226148) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82208726765350394861289480) (lf 1116985077504344104) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 7379481342685233922078) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 9076536749378697986056) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245757) (lf 16778215474) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389963) (lf 1080973872671359048) (lf 6107389963) (lf 6107389963)) (node (lf 1056831) (lf 9371783754641110941742) (lf 1056831) (lf 1056831)) (node (lf 8523604059) (lf 130851279847436) (lf 8523604059) (lf 8523604059)) (lf 3277077)) (node (node (lf 31338833174565) (lf 6715317487938654404632) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173263995018) (lf 945844441963970574) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 66527500509225) (lf 738671706104954900) (lf 66527500509225) (lf 66527500509225)) (lf 3227987))) (node (node (node (lf 614411) (lf 963859940656201752) (lf 614411) (lf 614411)) (node (lf 93091568025198314593337364) (lf 9297933718055750565916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089990970954113170) (lf 130852689133672) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150697582724241866934) (lf 9224471005331995918372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14094074003) (lf 810743601377476654) (lf 14094074003) (lf 14094074003)) (node (lf 137451705696443) (lf 9371765731446508404766) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 135249057988616) (lf 1794139) (lf 1794139)) (node (lf 140204578824383) (lf 135254024044626) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8117414157133615890572) (lf 981901277938794580) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450145) (lf 9371927876426256826426) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 666610817155891214) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 792726454291169416) (lf 8043492068447412797464) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 43435743043599) (lf 88520618999828) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 111060607123476) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdac1b68dfd1f6b049c0928e01894a0a426fecfe30b2a13ec0c58205158930e65248a4113d209741024a41833e3f8c2d284f709f604ac562832304ba0e02396ca490ec60c7439641cf9f7205a40c1804b008e012406d80b3002e005400c80430346073c520836914923fd46f881f3036a0b844f44a4182d2035c0548083000e02c40d18183033202cc5208b4106ee0d9c1b5836f14860c2c0ab8a2913ea06ec149863f08aa0e0c31889fb140214f438c8bf382e61de43be87390e7a1fa4418848b0dae138450286531405290e1b58b41030602cc50689e913ea27cc22a8345068e39dc05c89f90406076c2e885cb085d0dde5a081a31492290c1858df113d627a44fa81f108aa2fd41bb81bb064e28142a181730ef61cec3c9820f0bda18c45004b41833e051a521ca4903463fcc1ba814713e60c6c0dd4a4182d2060c0598fe71486055c5208a29147e29360908fe309e211ec2ca859d09f6149458e4a2986da02cc0c583530b2a15cc2be8fe3145202e45264a41948229260cd818894873f9c143818301661d8c5068a419fce288451fc127070627d2510c12114333f8c50bc4fb071128361b680b303160d241a985950afa3f8c52180b914411d8e17c8b4103121cb64f9814d1601073e7dc81830096011c02480b3002e010c50c81cf06d20dec0c48df103e627a456284fb02910a7656182e513e5073e50c82110426060c02380490166010c0e781b31f863fbc0a389e903160d242b98a0d02ae285a0e7c1a30372005c61c8a190422084c0d18fb90306012c02380db033202cc00a8043039e0c2c0ab8bf5065e0db40a38df1147e29042a081730eee1cdc3d6829c8d8316b4366429d800600046fd8e0d17e60d9414e81390ec21d8c393872d0f8e1ef41e786c1080617447e78e06948327dc7da8a48947f000c1f1809f079a3fac3e387270f761b060008dfd07fe0e4a0e7c213008e036c0cc80b3002e00540218ff3065e0db40a381cf0d8227cc4fb89ef068a0d2c2a0831113e2281c0b982c30e261df41b2873d0f651b061b6818b069215cc2be8a41148a0f1452141cf808602cc02382131fe60db40a382110346027c7fb804b008e02cc00b804307ea004c01f81cf0b7228fc4f989f506021b041c189ff08fa380251fc36d03160d242ca83c1147d3fde02182029fe70be45a08189028e27ca5a0c19b033e27ca50ccc390786084c0d181690306012c02380490166010c50c809f1fe605a45a081571fce06cc1c584a30242126c50b89e90ae6149250cc16914323fd60d18ff38506049417281b89433035c0b480ab008602cc02480470096060c1098b41061608440cc8017002a3f9c14681b31fde0dbc5a28a190e2a150c0b9877d0e7a20c436c85c10dad2d162a986e6943328640a68b449fe33b5c2e08eda9fdf3f0c0c4838113d216947f14fc38336067c4f44c33986630bc1c04fb58ae6062a60fcc1d183e0e0261cc16901ae005c61c8fb71bfd30e610882131f7205a40c1804b008e01240218fb5000e020c7428fe91fde068c7f38c39036607541a98ff09f6b3ed47e14fef9fde3f9c61c81b3069e3fc27dac0d702d23ed27e1cfb91d0a3fa4021816901ae02ac7f3828d1f8617047794c39986e30e41c04b419fe62d041b4837b0506062409282e515853fce17c8fe106d23f9c0d98ff1958a05344f44fef85060b6c0924fed868a0be27f5c03f00252d067f381b3141a05345a04fe983460a0c0f981b89fcf04947f3812a9f2f17847ed4e7795be05344f64e2d9cfe170473b4e21800238b471084b3027611b47cb87609c03143c7004fe789ee3f8a5facbf117ea0e027f2c5e10b9616e20a6c19f09f605327f1c19f02993f860cd834903113f7e40f87c690471b444114fdd8f921f7a411c00302ce1a9c3ba87ed10453f6e2e485b89fb303043c0c781101e1d32256c5e507c112ae25684ab0b213f5e2e385b89fab1eec39387c707953f4e37b85c70d013f46262847e9f9f17842dc4fbf81fa3efa7e6c8070ef51bd638985690de93f2e38986f49f931c542a1836502e61eb441587769f8f1c643138fc586ca201440387b09f73060c023804900023f041538fb89f870fc47774fc19f763b5a7dfc49b08f93ef600181670ee61cb43e583ce9f7716ec76a4fb982721d8c396878303851f5e41b87d69f6f020c7dac3f101553ece14681ba9f63173433f458d8f461e9439b87390f5a1de41b2858d02e53ebe3ff87628f7f1fb43df4fad80363eae0b280051ef21dc2398c0050e5f1cc43974fa99eda0e4a39ac7350f0d3e9e3c383971f4b1cd43e0474b903e1d2a3bfc77f03893e8e240838a9f430e4c1d683869f3f3e641cb4f9d89720e5a7cdc46d1f331eec7cbc81f0fb91f2640787c89f2b0aa41374f9387e20e2a3aec81d0eb905960b581648fc71fb43f14f918ffe1f827c7c03303853e3617c86c49f1711b41378f898fc61fb43cf4f87805608940e24f85903e1e6a088c16b003604423bfc77f0e4e1e6c1374f839eca1e6a7c0c02f03853dfe07e849b02551e763ff879c9efb0f347bdc0050f923de640787289eef039c01a8081019d3dce0408f728f9b1fb43e64f7580fe0f3a7b9c03d00253dc61e78f6f872e3db67b387c69ed70abc01781c49ed302040094f67903e1eea7b2c81f0efd3d8e1ca83ad07113d860d282349ebf111c12885dd0c4d) (q (ReplayFast.packedGroup 6 0x203c3b841b5975e1cb417a8d528227010c02384710306012c00c8015002e012404f8a2113d23ee406d811306d606d410280d70332060c2388a2113d227d40b481b3016227ac1c1831513f614f469e41b58086005400b80d703320374023804913d2012c4fa81b5008e27bc1b78367008e0c4402589f50d3a066400b8015039e0e2c7c98dfd07ee118c288852b13fd073e06b8169008e012c4fa869d01ba066400b8015070602ac4fb80830a8205cc3bd873b0fa60fa41f3851313fe1514372852b140a12643688e08836b0dbc1b58367036a073c102437786de0dac1b384a3094a3f7c37183191409073e0b481b3015227ac00683151fbe049a0dac1690369044e021804708e2012c4fa804902d2036c0cc80d70166005c00a80190226073c6ee8377063627cc255c2f51c790dde34e81690956049c7c9838b01fa0fdc1bb44ab82d20e0c24d84a30156020c1bbc2ff0a5627cc0ab89fe839f27d44f48169036602c4054800d06ee0e0c0934113808e012c4fa804913d21a7406b80170032010c08981b5039e0dcc10241cf97d62fb41c0825d04ca02c44f58a0107ee37a43728fee836b0494096800d070602aa089c8690d3a06ec12e821305fe27cc17a8c32813f3ee40b481830096011c02480dd033202cc00b80150032010c04f811306d20dc41bc837d14921de40da89e913ea0b7c4f78311039e07cc7f58d26839f27bc18881691fd634a20dac01100120de41b882e105ca0b6c56084ab036a34ec69f81cf03b11de60b4877913d20b7c0928d2703e634a23bcc37d06f60de41b8816905c20b9417488a7158a2b3c55f84fb029204ac25581b5094612946a286430dce2b42255c1b90429073e15585cf1a8d044e04f8fb90306012c023804901b603740cc8017002a00640218471039e0d9c1b5836f1766044c4f489f5095627ac5e58315023634c44fd838b0a7a05cc3bc877b0e721cec3f48793041e3fcc31f84891feb118c07f4d3186ce34c4149411b862a046c4fd853d02e61dec39d8793041e0814146838b1fe711545a2863114023fbe2f68a049fd704b47efc4a3070612944fb854102e61dec39d87d307d21b9c50285eb1f9b28045f9c45b0c612ece0218019002a005c0cc80dd01b60124023804b1f72027c23881cf06de0d9c0b48183144221a44fa8fcd13d62ecc18a8fdf175a0a4c31f8d3113f614f45f94d3193d60e0c32b89f7140a17c46984fdf82d221a45d981271c0227ac146831509460e0c4fb854102e61dec39d8793041e17c43738a049f9b010c02384710032005400b819901ba0124025809f01b63ee425581ce97eb3f7c3b044ab86d60d9c10d41cf8306073c08989e9095627ac18a8bb906e63f345e5c205175f00440dd44ab822627d40b48a4313de0c442558baf0656281438a854302e61df439e88310dae18fc324864313f6280c279869a975f290c25589ef04ba0e042d085a7175604b425286e717921a6c5028643140512ae4f7871d0e3e2ebc5028a03025a190c2528bca8227067c08941cf82d2073c43489e9095627ac18a8bb317ea2ebc6938bab1a5207c41c08fcd864e28142a18d3d841a05cc7e6879297eb2ee41438d3c97732ee46a48bb7070207c469e4bb3824a06ec6934a4384ba0c8c0d9864f97662ec41c044ab8956049469544ab84ba0c8c0d98214839f05a47f1864f09aa13dc27d84fd09e22b5c58d8b19163e0c5429e871702e61ddc3bc87370e721fc43f484ab0909027e0c1804b008e012406d81990166005c00a80190086027c0e78a428b1b0c442c64a4381ae05a400680ab01520664059847117ea0db408989e913ea0dbc1b38a4301fe118c7e781b31bfa27ba7e7c36b1f6b0d9c10b4dfd86220e0c4fd853d02e61de439c87e9091218fc3248b451409290e1b581691bf9044e0a38fe31486044c27d831115d92fd60b4872d0616290c4f489f517ea09746fecdfd1c4306cc1024dfd870604b2521c19f028e3f8c089811509f613f45768b19163e0b3c29e8645148305cc14087791453205c3d246b18c7216e2327c19f1482051a238c0b3033628a40c4409f8306011c02480db033202cc00b80150032027c0e7c2c106d20dc452482f9053a0c2c51f89e905be0b644f7858d13e1027e0e785b71f7205a40c1804b008e012406d819901ae02cc00b80150032010c6fe8367144228a44f489f50c9e377404f80b1015206ec00380830526290c31986350c6e055c710409f82d206cc4f786b113e6055c6f889ff013e02ac041838b09e611c42a2852b0c6a129a04fc5b7013e11542a38013007e072c0e483c106b20e0c7c985950d7214a2358c31106ce0cbc18083450d6227c450282c31f9128a65068157145137f60b48a49144227a44fa864f17ea02c41bb8ddf1bde18e415c8ded055627c25fac25d17ea084c6ee464f824e04943278a4d18730e0c0584a4d83660c8c1484a219fc6285e27b8a16839f05a40c180470092036c0cc80b3002e005400c81cf14420da41b88a4905f20a7451f89e905be0b6409289ef13e209a46ef4a3f86160b0417082e505b62afc560858d84d20cc42c6827c9443073c00b80191bba073c0b481830096011c02480d70166010c61c80b10152020c51f83671f6a05a47f184f7144204aa51fc169149228fc52481691fc613dc27d812b149a055c3b1831b160130e60598c3906ce) (ReplayFast.packedGroup 6 0x1040de81cb039239dc1f382ed06b208342bd878f08661d042f98797044d0f9e1b389db033a15540be8017000600044f9816106961dbc50387270e261d841f3813a8b1b0dac05c8e770392080a244c0430032005400b819901ba036c02480470096060c04f8113028e276c14e811710d206d41b3819d0aaa05f404e801313d20dac71089eb024627ec4fa80b3000600041b0830913e605841a583470ede281c73b872701721d844fc813b073a0f9e2b283e70ade27fc298879087cf11541f8842c814f06742aa80a702f90a760da83670306011c0218019002a005c0cc80dd01b60124025809f0226051c4ed819d13de0a740bd852f0a9615442aa855713fe0f9c4fd429d8086006400a80170332037406d8049008e012c0c1809f0226051c0da89ef06d627a443485a5036a0d9c0c180470086006400a80170332037406d80490096027c089814713b6067414e89fb0b1a05f4297854b0aaa155c4ff83e793ee281438887150c921d8c35186d7105a20bc39c873b0fd21f4c244850f07cd16360c18047028e010c00c8015002e066406e80db0092012c04f8113053a27ec4fa81b50b1a39dc05c89f9089e0dbc4ed819d000600040bb80a713ee14e4388876305da1dc450383590e260a6c09c87610e4e1dbc0b1855f0f2227f427685750b551e4626b84650b2212143f8877990561f9a3b8c44f06de0cbc1a8857b13e216ac0b484f90e2e280a3b1c32f000600044f98161068a0d2c3b789f1140e1c9c16187130ec20d9409d87b309ae159439ec73d0fee16422c6c3470b1a27ca388c539036a0cbc0a380430032005400b819901ba036c02480470096060c04f8113000600041b0830713e605841a2834b068e1dbc4f88a071cee1c9c05c87610276135c2b286690b221fbc3f887410e6e20d43e886f107ce144c7de429d836a0dbc1b38183008e010c00c8015002e066406e80db0092012c04f8113028e276c0ce89f513d221a4059855109e604640be809b00260a74176858d1cee02e44fc844f008216ac0e5857b06b11636197834d06aa27c4503871302d10a760218019002a005c0cc80dd01b60124023804b0306027c089814713ea13cc0da89f3068e39dc107c0b913f2113c1ce83c0836b060c02380430032005400b819901ba036c024804b013e044c0a389db033a27a40da8325041e05ec2a885550aae0a744fb8a0513d60c5c2c6420f8306011c0218019002a005c0cc80dd01b60124025809f0226051c4ed81b5064a06744fa89e910d202cc08b812313f60a744f5820f0702099412b8a011cee02e44fc871109aa27dc2aa876302f9135629c85ef09a91d8e227809d00260e741e083f10e5b16542164041873a0102388c043008e012c02489e913b60c9400c801502460a744f583090ec5083e38e871f0e4228145018a010a760c5c32084e10bda122c10787e9102e1e4214eca43014e0e2a0dac0430032005400b819901ba036c02480470096060c04f8113028e27a443489db13de06d414e8711033a05ec1c085550aae09744fb8a0513d60c4c2c6429d8306011c0218019002a005c0cc80dd01b60124025809f0226051c4f4886913b60a74388c373065216960dd82048b1b14fc2f884d5841e0fa43ca87f90fa90a760cc80db008e060c04f80430032005400b80dd0092012c089814713de06d44ed819d13ea27a406b838104ba099412b89eb140239dc1878719017227e426a829d02fa14bc2a885550aae27ec4fb8a050c9217c410786db0f26201c417429d833a05dc14e44d58e320c3c00a8019000600042ac856f0af615d44ff8a0713fa0d042fb84d502721d84393876f02c21a9410686f306ee1e3a26ac2c30cd20d947e584b78f560dde41b8834853b113c4f785ab09aa13b427c84f313fa280c09489fb059e003407e8645023602b429889ff050f0f4429241b5802e006400180010e221c6c38e871f140e281450183130c860b3c14087a30e6e1eb41b28337067a058409c876f0313207c3b041478086006400a80170332037406d8049008e012c0c1809f022602cc0cd818903160d3c1a98357141a0cbc1b385930b2a165c2be814702f605f414e83770e2605a40da84b7050e282405c8a10896f288c05c8a46850f0dac0218287040911c6736850f1ccd0a1e091811700860a1c13ec09d071505a618382c304d20d940b4827c86ef28ac05c8a4e853b287c05c8a34850f068c0098203007e0f020daca1d017228ba0a3c9dd0172278a089c0b3033e051c7f184d50b2a16742d284f709f613f4278818b158a2c6c58c8b1f14c61c5c08e8aed0c8a0b3c089811b0a7214ec58a8b21065a0e040be832f014e2b5c187828106ca05a63d1882b0f59046e38b848b0fce1cdc3f888130b2212dc343411384ba2b5c18782810f4a1ce43c8820c813f060c023804901b606640598017002a006404f869d02260b041b483711492046c4f482df05b227bc4f8858d05fa0a7208dc37106d20b9451f82fd1585044e04f8fb90306012c023804901b603740cc80b3002e00540218471144227a40898d2b13ea005c00a8019008606d41b58205050e0dbc1b583670d3a05a40d989eb02360ddc09342878d3a05a41bb812c836b005400c81b517720c6c14389f305ea34fa0dac169002a00640218003024a04b407e8481036a34fc6a082f50a2211ac0b381cf8fbe))) (q (q (ReplayFast.packedGroup 6 0x1c22372c71d0dc91b8e38e86e28dc31c7437047ad833e1eb2053c329014d1e2640b878882330d942c881190f691eae3d583648f6f0d943db87b4963f17242138b1b807a0eaa58cc3e31f452c5e07380cc962b16ec7354b13879e10d67ee846c885f0894741423d886a165c217423984720dac11e474d80f61d32576c3f1043d1e1e019878695cf18ec2dc4adf8c7a16e256bc02d1ee11cae395800495a31444235474f8fda1d3a567caf7016e2742394c72900092b261f883dc958f00dc0094ac38d0a19aa560c18315c120863ff8820957f3dec1e7416580ee0592397c0050e5e1e120e2c03303892af65b785d516d92aee0a18a0e954b12c42364a7f872e1eee00287bb103e1c922d2c81f0b4929ee37585fe94eb16c40094a4f89720aac5b547fd903e1ff20e2cfa7038927362fa89cd016e2b9a523c3f9070d290e040821a93b30f041c349cb9396276405d89b8948302dc05c8ae4947f311c2dd8c4093af08344eb474d830600a406080051ef21d32517c195020e0b440a24a2b80a6092c047882c8c97192c2dc4a2384be03da510c57709910dbe226836e943f11542a385aa8c4f1c643134a1d88ba03da0bfc19d02fd284612f821a941b0c6436c47ad85b627da324c5930b2e0fe219cc4ed0aea113c2d5424186261c5412085f106721eb432443b189be0ec2504c199012215040b94a05832a0c5404781728c931c5429d86490db5280e13b827b1c1d27ee04183da93ef13c40a547878f0e070a4f8c2d303dd1dde083853d0eed1fe640487598ff21d624f4c25308960382414c543105227a436d49eb87720e1a4f4c8310efb1fe43be49e38c6616e24eec3b900dd1eb63d287ac906f20dc55d8aa502ba29d241bc8371626054c5bf46298bb60b4c7e28628906f055c0a88b3a906b172430b478b900e1e2a3bbc1970eed1da640b87688f5f1ebc1b2482d832e05140728769102e1d523b6c7f90ed91f9e04287e690530c640b9481d81fa11ea3efc6430fbd1d5e2c880e10fea1cee39d87568eef05143bb8172902b1e6c406c81f1019187e0fa81b884ff187c13f481383861e0e3c1879d04d520162d986588373068c0dc4803824619623adc4a507151cfe39f875a8fef065452047778eee20ac3b347e98e7620123e1c7c3102e200a3f3c03b00251e3639f878c8fc3094c22586288fbf0c4c36d47d590261e9641588288c3f1e9440b882c8c3b187c2d6861c8fa301f41e547a388da1e5e00287e10ffe1caa3cac5c70c2d1e4e2e483aa8f23001402e87230e8720743a147878f0e3e941ca478f8e3615ec2d547718a9605f219cc33905860d923b7c76f061a0c2453f476f94f60c5c551476386ca1a2406d87ae813f027c0b9476189d60e223a0c31f02f706740bd4739844e149239bc37906d23d82393c0b9016e27b2388c6350b7118c612a821a8b4b1eec1ca459989e6129a0a4c44f0ade0e740a485ab07a213cc1c5458d978a17045e444d58e422fca25bc5990b360e02244cc010b8230121f3c7210c610e762a2854707150df65f68beb07010dbe1e8842c86c327e405a8a24855b1eb41b2429d8c4617f20a4c44f029216aa113c47908f618f4294420f87a20fe2106c20d017202dc56f420d962e02d45b041c989ee0e220dac4b706c9062e0d181a503f505a60cd818a82930edc2164147854e37e208dc6390cf5046639f87fa8227071c15a40dd9f0a1d8206dc7391029027e2c8877710561fc2020c04b008e012406d80dd033202cc00b8019000600040c1809f00820da41b8837b1492051c4ed89e905be0b6417389ef13e2280c38b811b02c21dbc39387610276044c0bd852f0a9615444ff89fb0ab61e42089c19901ba036c02480470096060c04f804101660da4524814713d20b9c50180010006006400b82df13de0b644f88717023605843b787270ec204ec26d89db06fa0dc41608119022618fc322864313f628142a886e682370cc40b441198332037406d8049008e012c0c1809f008202cc1b48a49028e27a41738a0305be27bc4fa89db06f60dc416080170086000c000830f06260c1c4f58a0502c2029c2ab876f13ee05f4393809b0ec204ec26d811913f6191429c811a823321a41bc8369016613cc08c80130292083c4f64149839208d20a3c37b06e20b0400b80190086000c00082e105ca0b6c1748a57158a2b0455f8acf09f6052408f8ac90c8a1384089830f060e2af40b080a70ede2b1c39385390ec2046c09d41138e2e0a043d187370f5a204c1b282ad0d0d010604f81830096011c02480db01ba066400b80150032010c089814713b606740da8367008205ec0e5c551022f15541c54041853a06d41b7836b06ce060c02380430032005400b819901ba036c024804b013e044c0a389db033a27d44f4812313f638844f5804113ee072c18b8117140a155c0be41cb89aa3f3208bc0d70082010c00c8015008e012c00b819901ba036c0248183013e044c0a389db13d206d41b5829d1c4202b40418177024627ec4fb853913d6000c000836106120c5c4f98161140a0d2c1a3876f140e39dc39380b90ec227e409d85650f2227fc2b786b70a5101060c180470086006400a80170332037406d80490096027c089814713b627a40da836706d60a7471089eb024627ec08b832f033a27d443480b30aaa11540be809d002612242c689f9073a) (ReplayFast.packedGroup 6 0x15e40b44397827e0e5c3b2c7650f81423e2d68039077227ac1c483a9074e0fdc226908d89d6422e2ba8302a11314841ef5087854e1cbc0e15085865205ea841c4ef0d314206275846f099941fe173869aa0fb0b3c3218686a0f7093431250758aee41d283cc57920ef0d3c0c6507586a219e438550738346004a838c32b0dc941be27e814aa0db1c44373506b89fa1a6a326c64d064e16e42f086e49faf18e47eb50098a8e153423e4fdf815e02ac12f80f882ef16740bb84971f4b04ac09382e11fc50306014874b031203045bf813e947f28fc8044f99947e3e627c2ca3f1f492f2e51f8bca9c1f28fc7074a1f947e3f7a2d5ca3f1f090e0651f8a1e867328fc19c4149947e0522181ca3f0b550c0651f8380852f0c041b38302852b0a5c1b882948eff08943bf4b5fa0b22ce25aec15315451f9e0d287e696b72d745af869f16b541a60ee81b8a0cf106c1f0506586861bca831cf69043504e67b78faf027141862b5834302312dce535813113c9277e52f813313bd2c9e1bb86f295532aa4593815116e52b6e1fc847307152b5652c8adb02ae2b5282fc46f0a493e362da85b71f191dee39d877a8f0f12e41578786a0bb0a9c135505b89360e2a82ccb7d02a22ae282bc0db0fdd415601f81d8a0a71d3c060505196122bcc09a89f29593020c564504f80a620b2826c2170151412e1d6904987fe00b47d487d09703188c1fe8b80a08f00fc1d45045806e07d403750438366085a820c1f5036d3fee0ee8ffaa07f060c060503d83c63e0281dc2250056070281cc039075140de46e88e30bee232281ac9150bea243a819c7a50f652bee1c18226947328e40998afa813301d404c503183ea00dc0eb502f8c2a1c3a816c00701ee03d4131806ea05705e40be8325025140a62a28528a04f021400950258652086a811c03f03b5408611c823b007e095c0ec501f86a6063a80ec3b70711406e16d82b6a0330354066901784b203ea5d7c221175d40561fe83caa027068c2dc5011855609ba807c31b05f140361b582f882c71cac3b98162a017063406a5009864609541c050078b920e9a5e0c6cd0d8a15247dc4bbf97822efc1c05005855209aa801cff304ca0e1c800c45707cd3ffe1dc82029ffb13dc0a54ffb84e206e27fcc2af038528760168a1c9a7734ec3de4e67895e399a0dac1b50de53d4e2e085bb1ea53fde2e085bb1b953fce26a826504c206da4fbc45913ed3fbe01f803d1b053fae3ce872a9fbf18f423e847b09763e127e6c4110d913f2636686c31f8b0c843734fb9864e1b9a50ec3ff14393e9631e80111f493e9e23b84a907120eb47334fa587120e2c23e847b09da3e9215fc93905770afc1b482ba943b28741c94fa58a3a287a7d1c49907113e7607e849708f93e6631e80fd0936207423e838509760ed47c2c5170a3a16aa7bdc0110b713de624c838a9ee318f423f4f6f8046005c3954f619fba11aa589c50f16253d7e3cb84689d870ee41c446c9876a0e9a363c6c90b661b1a73bc44d070d39b61fe83909cd7062409f4e6780660e52707c389070e13ac2a685aa9bfb13bc34b47a78f4e0ab26a3c27704d535061d68481071134f633585df038534ee7c8881e9a6313fc1e64c47875e0e52620c02d07fe3dbc1e54bf3870e0e2c1d68481072a3e642344bed8e621e7c1354beb8bc2172c0d28710979718d42f086cd0d961bfc36f838097930a140f981b8977309ac08484688457172c11581f103ad2ece1fb838a975f0a6c0ed4b7f89520fec1d54b618462075a5a2c32b0dcd1d2631a86dd0d95026601080d9002a1ca43a48098967700c41ca4b218bc217244e64a4d8b7a3b0a517c31d043528ae39e883e944709c40dd4a1d879628361d683e3070d16962d28724900f00b440349cd83461c4206ec26b01ba04f2415c3b9007201aa414c7a10f9d207e287846c901f170c2df8eb6900f0ffc1cb47ff80c603e2314c5470a4d06561288628813f065404f47fb889228aa3fbc5fb13991fd60ca88288fe70c443fb47ed832a3f223bbc0311f391c9e271877686c31c9c1b0444189c628ba1d8c44107611f7e38a8a0c8f531c5c3ef411385b2044a345c7170d151a2638b868882e706540b946f18e261bc2379c7130de51bb638986ec8ddf1c4c37740df8332037a343c7170d0d03960cc80e481c306640704145832e051236bc7150dad1b6e38a86da8db31c5436c46258e321892399c7a90e651e863d487a08ecb1ea43b247758fda1dd23ecc8070fb11f4e40387d28f4f20ac3d347738ffe1dca3afc7ff0ebd1d2640787488e8b207c3a245918ff616423f8c7f50b211fbe3f985908f671fc42c847b18fde16421b2c7b306c91c8e3d88364800b1c8c00247338e660012392c7250009038e0cc80e286df15bc1b749f78342288a4f4c1a11439205e0cf89f68fc30c7431847b5833227a23b8c7190fc11c860ce87708e3b1c745a2471f85be293207dc1a101f503d60d080f481f3068407c40f7834203da0bcc19d02f105f60ce817c831b066c0c6462f8e4218ba316c7210c591c6e38c8f5e829f067c0a7414b833e052a0eac1a503a9075e0d281d68dcf1c74373469b8e3e1a6a0ecc1a503b1076e0d281da8e1f1c6c38746998e3e1a6234bc71f0d2d1a5638f8694836f068c0db41bb834606ea0c7c19b031d1c3638d870c8e171c6c38547098e36)) (q (ReplayFast.packedGroup 6 0x195455642f38d9e169c2cd837b06da0bcc387870b0d2e178431a86ca85e7066c0ce8a6d13fe19bc0988a9285e3166c0ce836d0d3a135c38582f10cde19b4179850b13fe1b4c0a88aaf026e2a4a369c19b15f204d4597450b8336067c2d083750d3a1b940d08191033a16a41bf8b0b13aa2df454e8a4516ee2d9c38a8543063213742b382c706760f9c5bc825308960462179c69d0b420dd4372819b033e0bcc1af850b02a64142285c19b033a2984282c131151d0bce0cd819d0a090bc626b85a106ea1a74372819b033a0bc4179850582ba055c3518a7285e71a742cd836d0e16198438681a1033a2a84179850513c2054c4d4844b087e2a7c3018a968a0b0d7c27482d50b420dd434e86e513e61c542858505034206440ce85a906fe1cf440c83e70d0e1b4c08c89e702a626a41298a9e93cf06840cd89b504a62c32179c5a106ea1a7437289f306be166c1b6870d0be61c2c33089e705e52a860cd819d161e054c55049f3833606745ae49e7834206744f08153067e26a4540844b0c0a2a7a4f0c1a1033626d4225843f161a180c582435f833606740cf89e102a627ca179c35d06b60d7c2858505033606440ce85a906fe13a439e881910120f9c34386d10c4a2c340a98a9e85e31a742cd836d09ae1c342f9870b0cc216841ba86e50342066c0c885a906fe067c1f389e705e22c2c4ea8b7d148a2dec5bc871506320b54274825308962d6c0c287b685e306840cd819105e20bcc4ff8151166e2ce44df912b1669279e0d08191033a067c54e8ab9156e26b44f38ab505e20bcc895c71505aa13a4129844b0f6e2d6e40d880b0d0e1b443124a2b82a2150c59c49ff833606740cf89ff02a2279a352c71705aa13a482b868889af16841ba869d0dca06840cd819d0b520dfc41b86a5225627545ad84d704a644c226bc19d153a16841ba869d0dca2df42a1831903362c2c2b583430e2606442d4837f09ae1edc4208fcb0cc228ac898c3e716f128ae0c8819f148a06844ea85a706f6112c08c84e90d322dea26bc19b161615ac1a1819f148a06844ea87130b4e0dec0c882c705aa0b345b38b7b16ca44bc5bc844b0d32446c330867116ea3f2c5bb84d7145544be2d4837f07cd2d6e2d083750d3a1b940cd819d106e1a948958a9d16fa0c6458583430342275438985a906fe17cc3178b790bee094c2258b5b033e29140d089d503362c2c0c8837f06da08dc11d80b302622d9c0e38b4300a20b44896c0e316bf1cec39146a58336067435286a116bd44ae0cd819d0d3e2d765ae8b10822b04540a551298dee19f48568fd29fab0fc456483df21b605241c34e6d87fa0e241c583ad07c63f547365127a1be0c0a826c37f06ea06740d0904c8e93151c3a4454b8a9605ea892c54b2109448e170812109ee053a890c4e10c821a1a88fc5790319447603780f8a2370b8c32a869aa233097c07d511780f61cca88ac49d09420c0a889c793213e401a888c0330e65443e1d4844f075544361ef844d07c1442e2a383f8a0730ee481c5109843223ba883c57f0e15441632c82e30cbd440e1f883da9f9317947e4510187aa0f441eb90c4a11b113431e90090c7a3dc4846847ca1ff12341c450fd8bc60f825e2c54f1753154c1c54b7180f601dc5d44b6d8dee1e52599c5bb17892cc60d0819b06fe0db406880cd007608da529c19b033e2db4598813114a529560cd819f16e22ccc0988a5493f3066c0cf89f9026a2ca287dc1a1033e01a287cc1a1033643de01e841b019943ce87990eea1eb06840ce80a8a1e701dc5db81a1033a3eda878cc3700fa2f5a877c07f186d31ce63985bb18e12b9e00585c715cd43b63b487ae9fd70c6436b4b3d83ca304a562c5a70b36173c2e884d094673fac1374a0f8336067c5628131141d273e0d0819f167a28cc02889cea1d70b6c0ec505f85be0b5c0ec40d38a8a15b482f40d181a2001c06949a3937a04c44d1421d855e308a10cc21906e60872874c02d07fe29fa873c06f00d213b422e830289a7094c2258626899f134c2ca84cea1cb13b426450e385aa1a1a870c3f1070d437e27984eb0751084e2e8803f0a5614a42b784c1075508461088213060143761a885770cf21c3a86dc08508360f725b0c03b0b962d8286cd0bb0c5e117c03650d78b9e1ac2829c4b108d108be12f81b68457172c01b81f5208240c411581b9045e3c9451f4f29a0a62002792c0371e4a0b840dc4f2580d227a48224daf9b5e3c9420184051e413c9679483ff1e4943561ab857f031d15262a486e49b631b9432f4daf9b6e36bc1fe8db0a1a715c435f870aa1a313e4867c4f5071140be1aa902ea19b1b1c36686350dcd432e30b86212193096c1f350c789da1d82862c38b07be0e1c279856f0a8a113c181509f8ada427a861c2db056940ce81986d6a183172430d50bf8aaa05fa85ec1bb05be06da0fcc1f90371425601f9094a177116c31750b983ea42de0db8323037142d601f83aaa167113421850b180c2053a857c67d0d0242b6277869aa15715ec386502f8af640ba811c5d1204542a60a1805ca14f15bc2ba847e962712bc58950a58a423dc2851c45f2143099c317509f89da0e0284ec3ef076e0c0a84cc1a1033e00dc84c509b82d62fba84cc1f500d1425e0d0819b030626f2525c1a10336067c52589a3016e27f284ac5d1074d424e22d862ca123) (ReplayFast.packedGroup 6 0x2a8408c853515461aac0b786750cee2a6c09b8a8e823301141af84e905aa06840ce81531352112c1298719030a15840c883750b420dfc35281190e7a176c40c8a770d0e18fc37389f30ede0c4c8218a8882e306740a9817106bd02660d0819d02a626a42b0835f0be6182c3088615152e02dc0b78099030f2a840b8c50b0a090266274809882df067444b83750b4214d42988aa31532192c3734099834206744d4844b04a61c642d381910b521cf43d8859110121f5c39f86270812038c2ec838d00860f0454a4045808a16a41bf8099226105b62b590648133067c0228a4501322dec27482d5034e067454e81a113aa066c585837b03220dfc129844b030e05c4188831502da05bc5b28b4d105a010c0288e211685061e0cd8185161505c60c3844b04a604641b281710eb2060c3da4099834e01140cf8a45033a06844ea819b16160bc42d3828101320b4416382cd16862d9c5b2912f0a162de441b844b0ad641fc0cf8a45033a2a740cd8b0b032218fc32a865316ea416429e84e32065069e022894f03362c2c178819d06ea16a42d0837f0e321c4c38a8b8716f220dc82c86ab0c5e18048364099808a0bbc1408099033e29140ce8a9d034227540cd8b0b05e2169c1bd819106ca0ab43b687a5036a2d0c028844116ea069c34d41b5808a0bbc140809903422754178912f036a112c5bc42ef83362c2c0ce8343067620dc2858b66850306740228a9d03362c2c1ba85a106220c645b285e720b106d60cf8a45033a2a740cd8b0b0b4e064415687a520fe069c5ba853d09c6061c08c41a78c7e194482c85430dad02660d089d504a644bc5bc404585e206840cd8191033a27fc0da8151061626fc02285830b1e162c27184dd09d22cb45978b37034e087c41b828105de02643db42ef8b4e066c16882cd159a2bc432a907e8503169c1bd819b108220cc37886610d2e18fc32884d6843f169c1bd866d0d31069e0cd819d06620cdc57c850b106d01160cd81b502a206844df830b13fe0bc41bd8191033a0dd40228acd00a2093c1688281106e0d6c59a871908960bbc1988af90a162cdc2ed821f105a039408081050eaa2bc406d87890d1627c431f81a70531087e168824f00a2066c0ce837506fe0224047816b15aa051410f876b034e1e2c4f842ef85a2093c028836506121d64177435b8342066c4df81910b520dfc3178603090a2cac0688ae5087e29041998b8322590a064ff82d10342066c0a889bf049e014418581910b520dfc389833706121edc1b2816b10821d64072858508961bcc59a85f30c5d01160cd81b502a206844df89ff05e206440ce83750b420a04022835b058e0b541668af9166e2bc48978b350896142c41b853b0cc219c459785650de220fc39e8a2b0bcf194c373453b8b4e0dec34c450b8b4e0dec3378698808b06d40a8819b05e20674022833306620cdc5728af9106e071c2428b350a162ce429d85e706f60db415b45e78dee179c642453b86fe0db411b450b838e166c1bd83750b420dfc1b686e50dce1aac29d81fd0e1e19dc4e644858b520dfc302862e808b06d40a881a1033626fc022809984a60262022c1b502a20a040cd830b05e2169c0c887b7106601145788485166e41fc31f86531456135e36b8b38890b06d40a8819b03220a04185912f166a1edc419881b06ea168424286e70c7e135a022c191036a0544140830b0f5e1da44ff8105008a0512242c1b506160544178819b033a28ac59c87df0dae190c2f6863f15e21c7c56a42ef82d60392140c19b0e3202668978b34808b066c0da81510b520dfc022871907ce2cd2022c1b5033605444ff81a1137e01140aa80470e661f940298b1d020a09c41858191033a1edc1b287eb0efa2824554809907062cb204cca090342066c0ce85a90b42067c240853d025a28140b9808901320fe45e7808521ee12145528bf8836b27fc1bd81a1033606440ce83750b420dfc0cf8a6d135a0cd40da8ab90dce18fc17786530ca22a2c0968aad060e0b3408484e3170a0c2453c912f156a094c3d78769145205141408043034e0812184c051049e43b40a242ef8b420dd40ce81b515721b9c0cd8a6d066a27fc2d4837f156e0f9c55a850b06120c1c1778a7d1516181c53c85db18ad181e1ba837f2085142e0ce81a1135a094c27482d50e2e18fc0c8850a8a770dec1bf8611038e27340fe450b8f6e206c26bc5d50d150bce6248c3f0c4631120dac19b033a29b419a89ff061a0bcc55b86cf05aa13a40da86c70e2a06740d089ad0b3606442d4837f06da0f9c55a825308961edc40d84d70d123f1c33085f30e1d135e0ce837f0b520f9c2ea8ab4836b1c540ce81a1135a066c53682f10b3606442d4837f06da321426b870b106e15ac28583e7156a094c31181b48a17066c0ce8a6d0ad61c540d089ad0322142c55a825308961edc08c881b0daa1a2a285c19b033a29b42b58715034226b40c885a906fe18bc2f986f3107620fc42080db0f6e1a2c12286d5150e1cf4303843f1555135e33082f1190a1c540ce81a1135a066c0c885a906fe0f9c6418ab504a617642f587b7154e2aa440d912107062ab2179c30d0e2a1b3c0cd819d14da0cd40d089ad13fe0bc42d3837b032216a41bf82f30d8e20dc64283e70d321a6c6418ab50cc218fc31182530dde20e442087a50f6e1b5c166853b1516)))) (q (q (ReplayFast.packedGroup 6 0x1b5684f83e08da713c41d146ab84b608d2235c79708d51a9603e8a1c8cef1c4c83042ad89c60ab204cc197013119d603e90e88ce700bc843439780620e5a0cac717032919360418fd48c9707d4792461180fe2c4a115d0990455182e1da909c8c0f43141ee460180fa31022f3c0451795163e27387fa86330c643fa435f889a0d7a19ec25306790bc612382f08b17068c88445618bc23f5a166c4e9059905c622581708a87150c7f5411589ee0452100c4a5071107fe100837903fd156e2f08b6c8a7713a487145378106440a29ac56d210114b62f290888a5718e47e9450b80722772089c34d0225142627a911a8a0f021487c45058ba242d2281c357220d14062e8904689af13e483f448b85d241aa243c2e920dd12161a590d28883154c838443583463eca1ccc2e502950e46195854f0dc90d7e2278386838b101411281c486b70dac1bc82b4867b112c07087f902e10cce29685930a550c2625c839485e7095411a42f18bf2189a177c5ad05a30fac1c3844f07b90b3616a8688855b041c0a2848b0ef21d9a140cba7174a1bac5d0400582221d74002422981060f7a10fc4af17e506d62e785b8834f171c4f141918c763f420c3c42121f906160d0819b001e002c066417184a618920b7c77b01c9046621a83cc81330b54274876280bf00f406540458b4e0dec0d0819b032206741ba85a1033e0bc4022809902ba055c4ed89a5225e29bc38c844b00be04642f98171106e05bc19b86e50de629cc41c83770a6a0c343d287b10dae13a431f869b14e105c608c85f300be0674022809902ba06840cd8157134a44bc537844b0e32222c0c883750b4205c40c2818709a6202439e85350a6229cc53486e50dce1aac3254187808a02640ae815702e2046402f819d0342066c4d2912f14de112c38c82f10b4e0dec0c883750b42061c33086f70dca32145398535061a17b43d987ef15aa1e9406d86d70c7e1a6c53885db20fa295c38f8a5c830f06740cd85a706f61a642ea8a70830b06740d0819b134a169c1bd85c90b96171c308860f0d32296c0688a6714e202e45f48bdb17c22f542ec85db0f0d05c60ce819b033e276c26e84e914d6087c5384119833a011404c815d0336055c89782f314dd017e022809902ba06740cd81571116166c1b6855b0abe1424283855d14d620dc53381a7033a011404c815702ba066c2ae8a670abe20dc44583750b42183c02f830d060e29cc52e864d0dcd017e04c804502ba055c0cd819d0abe20dc2ae8a670c2a296c199860f0be6067c4ed855b14d6087c53882d50b0606844d2912f14de112c129871902be0bc42d381910b523f1c1b285d90bb61d643b68a6314ae0e641e082290086017c83a8c6d01ca05140ed8391003630b488887c0813306840cd85a906fe02644da8185225e01141af8119154213a40c8819b033a0264530853702e2061c41b855f0e7a202440c82d5034226d458681b50d1617043b841b5833602640228119154217545864187808a0d7c08c8aa10336067404c8a610a6e166c0c885a906fe0db40c381b50c5e1c3c58686610baa1a920dac5a906fe0f9c0cd80990be605c4022835f02322a84274819d14c214dc0c881870e7a202458689e70baa189a0c3c04502322a840cd80991162166c1b6855b0a12141c2ae8b09160a061c58681b50c12183c14082290e1619cc2dc42298dee08a2140c19b0732106458085d918e108a62d3859b09a106d60cd88b10b360db40d3c70f0e1a19d433981a70bca16e20d3c59b0b5210ac2628c6e830f16a41bf86030c5d04660b8819b013201140ce8187034e04642ad855f1612087c41b4171833602642d4837f0e3205c20d3c19b01320674530804506be169c1bd84e309ba139c5838b091602087c41b912f13ce069c34c869b223619c43288aeb15e627cc1898105059a0cf43f641a7833606844da819d14c202441c18b02830f066c0d089b50b520dfc0c2c44b02e10466022819b033a0264530853703221cf43d988310ef204620b8c3e716190466022819b033a0264530853706be0bc42d3837b023218fc34d41198336067453083750b423fac58886e70ca22c1c083848a813301141af81a1033606440ce83750b42067c0a985611352026441b8713225e2a7c22581190dca1b9c866863f0bca05c455086510ca62a64544812d0a62138c08487b317f61de4287848682e306740228153225e2a7c2b0819b013220dc38981a11352112c2d0837502321b9c31f86e5219a17941af82d509d217540c88c710d16140c82b4119823206740228153225e2a7c04c82f10d8e32146448623190504660d0819d008a054c4d4912f153e112c0cd8099106e1c4c0c2856106be0bc42d3837b03220dd42d085f30de620fc0b786e513e614d439e84e91542046434d416f86ea16842f090cc823318fc41c87a5107e06440ce85350dae1cf418984e31512195454c4099833a01140a985a906fe02641f38a9e813306140ce804502a60d7c04c8119030e17cc0d0819d02a626a454080b50896094c38c815b0ac20d7c0c884e902de1cf42c8879910121cfc114862701c6176c098812f1f02011c397416f833a06840cd83750b4214d4298850115462a6437286e70d5605bc30780d109322f7a08cc04502a606742cd836d0231026602281530b3606741b6809902331c3c386866102e2) (q (ReplayFast.packedGroup 6 0x3dd622c80a30aaa0fe27b0c459070d3d0e15a82b90b9e075a704c45f1c113cd60fb81b69c430c947104f29894a04a2792c25d20493b362e88af093e3414c6a089f0892b125464449b585b626d275ac2db1fc534f60f283af0f0d20de16b8836901b20347b28f67006612bc1548d3d1ccd204e0dd81b704e2077440947ed824a04a42a8817c8fbf1f7c3f64e638a8a15c418141218242052a238c4710a2614447314eaba24e10ca752cecd0a263aaa587cb0f1d6a144c7524b0f8a222c3a616c78918593ba62a383d10a5129ee3e387fd14f53ab61ce85269d170f9c30e4e6b8b3a134253ec0cb14fa033a717c3071c5d397e2aa817c9c5f0b2c3d54e21823a05ea062c57d018a05a2704c26701ed36de31b800916fa11ea644c63708f93216135879b1ece0c2212dc34d04b60c02641c4f90d2931b631a865f0cb213e41718698821f050c00b810e988318dc24c847a985b13ac3fa4bcb8a8a13ac2b6830296fb2df41c44ba78b763a2a5d0d10d0f1e0f825c3c4fd05d21a6240fc1a50346203e4078e2e8f2f207c7ee8796970b427c1f7833907c12e0e2bb86cc96fb0e2c84f847c96f7246c48f838f12452de648788e50bda244a563c1a5158d2dde1128ed896eb0a340dc4b6d84e219ce83486729607113c581405d802e0172544c07d15110ab629e82ac836b06940da4af1806e2bc236ac0850da92bae00b8aea8edb17943b6464b86f2192a0bbc0fd02ed0c6638a8318969b173c5a64425807a1092178c43d05e12d9e01e902688db00f4042846c8da713ec3694b6585c20a425b1c07b1b4929d60d290d694af0c7417c479383ca19ca236ca751611057e2e685e508321bdc3c5862106da0dfc11a415b88321e4a0acc03109620a9c236815902be056c52b446d854e00c4258872b0f4611b43774ab5805e2ad2584c085083600f45844b1b88362c6a5b0c28503f118461fe861096bb1ef43e0879d0e6a40145ae8f94902b0f8435c861688db3ebc0ae813e82b300c4258815908d919ae32f865904e21a0c13588150cd52106257884108d21f743f28f650f422d74802426f854e09ac1378b5d84e209a40dc81dd1f1d210625788411f292d6e0dc81bb03e608425a6c2b3045a076a55cc2650c5d208639586a78f3a20841368ab90d4d06d631981b49687143c77b4b3b8a223d0a59cc50f1ee9209613180f88d5320943544b3785b20ada59ac06f00d62cb613181fc965712cc155872b0f463ebc3ce813f02ba404258ec34b05f11cbe015807b039f1cbc7c34165839e0592060c18301812c4e011814302792c4617a8ad11f123e52519c50f1ec21e5a377c02f054e28ca17ec36d0b420dd417e86ee961f143c7564adf8bc22b7a586c2a705563aca583c07b0052060c583872a96130e9c36a83aa952f2a5c33d4b079f5e04fa582c5511fbd2c0e2cf859708aa149c1ed4b0185fa0112578d09915e11ac62f286b08dab141c20d86d521b52be628983cc872319741c8865a95e342e481881f5208207640dc8255069a417c1804a3fa0be28fa577c51305ea060c7de4aeb804642a2572c65f0cb22b5e171908295ab420c32e478b8bc61e2a55cc6cf15712b3617a8e4c957309c432f4ab784f2397a30ac3550c2a42aa55ac2a717d92abe18d8292954b01fc017818308062a92556c22505392aae13c826a9547100c5514aa980fe3bba553c4c50755109626384250755059e0b3826e954b0894551cf2905392a860149116953f12cc1558ac308d21f8c4084a9d869a08d254dc2a71f0d2a6617a8ee8952f19fc1a890aa952b12fc1d4405d80620ebc0a181e500b91e5e03f8796952714943664a8f85ba1a6a545c34903192a261ff8ad694af295c1374a878dce1b123ddc0310f7627c2540cfa9079529be0c18a6e94f3050453c4a7d8afa063253cc3ad00dd29de13d8f34800b01dc13d800494e709841f34a618906414a3bcc27704ea38223bac7791f0629820b3c1670eea1e7a538c4b905560e5a537c4b9027d29b6052806894d309d47024a61854e40f252ec1db05b2075a52bce6b0f35291601691169483039c0544a3183ea2d82516c4b11f3627c2515c4af072928a60eb81db05b2081250ece5303ca38c23aac4a90ea905663ee8f8b0312056409f48258f422092235c50f00fe11aa1ccc39900d927be4f7806893ff002400689fe94133e7c82949ff81ce3ddc06689f386a60632233c50f0ee21f9423349f189622cea4f7cb41029613ec03649e7815202b42aa817a896f0c0425b85a70995278e2b7902893c3078c0f08cae93bb098413380ac8c530f841ee856d0c510c8e191821693b70a44192812693ab0b8c34d49bf85c226d62788fe290730c94191883906e60c9419180f9015126b6018873093530c6c1484677832619da420cf8908d11d8e0188762907f0c8417c4839815e11640544837868a0c0238fc3ed0e3d206684280ac8ff70d141a390228feb0f84886908a8fdf0d4c31047ed96c62ba40998a2c8fd715cc0b447df8fbe2bbc0988a308fbf04dc09a89ee8f63067c3d847b59b6e09dc6ec47b1833a04923d7c3550e191e6637b867c8f2f143c1e6478b88320f8488983dc8f1315142a683de8ef713d434a477984ee41723b8c07f0e651dbe27881288edb1484296908d07c11d9e287807f1ef91d8e03f85a48eab1ba4340471f87e60c0a377c5270089) (ReplayFast.packedGroup 6 0x1f7a541cd3d1855016e026805a94b3426c5da4a4f97a2007c5e74a4797f205ac5de49cb9396302c6134a438fee31224e5c1e11679148e0d0819b0a4508360d0819b033a08344e58a43168e023c5414a43816a02e45914a0f810243d24e2c7b11c02049a4e1c37506da319235ec6bd184526be13b8c04935706740cf849b024d269e2d485a1148d1ff65ff85bb18011ac617e86b1139918367db89cc88eb0ff454042fd8b360bf210ec69b0cfd08360d0819b041a087423a8097135e02ec4e144758342066c0ce89a70176269210ec19b033a024c05b809114b10836106809116a108360d0819d138a025c4d540498092283c23a4049841a3f5402490990b5208742cd842b0c1a1ff2106c37f06da166c2d4821d0856183411d8fd5009242645ca8c35041a30fa3fec5a906fe18bc2d383c10b3610ac5ee8b8d17c22f945f18bdb075e2e02306c0490342066c1ba837f0076290c066421d86ea0db417c80450c1a11d410e8fd506ea16844eb85e116421bdc543460d8b3616a40248475139a1314282843107f613fc63990f3079e1f1c3fe803f1faa06840cd8a4f001a032c1108c49188a0a7461f421d8c7618e410e447593ae18341ba837f1486273431e80490c1a00ec7ea837b03360dd41b6819f1fa20be42e88a4f008a3f5c15c847501fa11cc35981d91f1606cc3ef8c2f189609e45f84a4f8076068c1ba837f20c528f625884b918f928965cd814317f5184e2cd85a9085a066c4d08a4b16d604c4594460d93ae01241bd837f06da0ae430685d1204608ec2f086128c1b0db41bd82b90b4e166c2d4842d09a230d48788fd500924264018860d18a62e5c5ec8c5d07fe12e484b804114fd18368788fd50092313401890990342066c0cf82ab0972293c3068a3713a22b3c39280471719183684c8f670c1a2e340138395075e2f82306d099005a201c1ca8b9b075e31c2106c5a70b3616a41c683af085a0f041064103947628dc3318a3c80bf005c026c7450e49012660e837b06da0ad402f85a70b36013450784d11faa017c3068103001a001c1bd81a103360dfc0cf804903720774101806b075a1f7c4e68c41144a30d43c38c8b04f2301a512cc510f0e3172507cfd5139f068c2b089d693830a9c1578c5c8093040c00381a1033e09c40d98069009227023c9c0170f2527062d385a90782067c6288b9718ae2fdc1d781e51575040e00680070b4e06842d4819f0f6209c40d9806900920f046288b9718ae0ebc0f28a0f139d01361bd836d056a18340068fd5185e040c3d8827103660126153819f000e06840348073156a2e540d0819f009227040238a0a809306840cf804d0092267a35ec3ff17a9040e306805f00e61af401481029343268462f8feb18cd26861ff840518e9040e1bf836d046e166c2d4842b033606740cf8c37189230d45f883ff0fee2a145128ae1020604cc53f46bd8342066c2cd85a908560dfc1b6823701a22f5a309cf651399183660e805f186a18347e389a1006a1af42cd85a113ae14942f0863d1fae171c3094d3d854e3172309cb95187e34f4626460d93421af40d0819b06ea0db406580cd0c2618347d4859b0b42275c2928f658c7a3f5a4f6c135026e27b25a8c19b033a2a1405a8a669343017c2cd85a9085a0db4179837b0342066c0ce837506fe067c61b8c1f186a2f5c1ff8f65137626845a880ab07c604cc3004f6583360dd41bf819f06c2086c1ff8033034206740cf80ab07c6412430087d1075a014c3e38b951eca01c40ee813503852d461ba837f04351af62cd85a900be10ac598837f034206741ba821b01560f8c1bf836d046e166c2d4842b1f6630da02fc9d7139a18f402f85c90bc23f5a02fc05f1891148e5a889c7016e2b7210ec59b06ea16841b682fb0a46011202fc21d06fe0db42f982370342066c1ba821b17ae020402f421d93ae08741bd836d056a1af426289cc9faf404c7ea49cd8b3616847eb46bd8c7217347ea85a706f61a0433f869b139a1af435d8044843b16a42f9837f0c5e0db42cd85f30e1e1fdc2d480b308620dfc11b837b0336067c15e821c8fef0dec1ba837f06da401210ec21d144a2b840988b50843b0dec1b682bd0342066c20187f718f208745ac50258b4e16a41e05005844a307a57ac18313f3066c4fc8af49fd70ff42018bda9fbb275c2cd85a10c7a3f5e2928fc693af166c2d0852913ad3f561ba837f042d2bb61ba837f15d93f4e1bd837f03fa43ea605c1e903ca302a5d8cbb10b7e2f0a106c1a103360832632c5211f51275e022837506da0bfa4e4cc650b76318a106c20d13ae272405d89b693af06840cd89d69fa3166c0d0819b0b5200ec06580cd046210aa176c4ff05da01127e3c37506da3ea27d9cc3506f6066c1ba837f06da067c6248c1f17ae100c1128601144a04cc5704fa985f201127cfc49f09460c0a4ead0d109ae27540dc4f9b806a409a7cac54d094d08be868869883ef07dc11780709b2f1d941ca420583b600dc10246e18dc2152424a86e49b2313c427b847a824313dc0904d8f9b22365c1fe8d8e9f1706cc32f4f8989d6153c18146e3864e1b8a7a2c2e1023a052a79ec11f102d2cee7a28b3b1e793d1628785131e890ece1c783b288130e3c2044f878106004a0f6c1ed0f1a206a7c0c1a505693df643a80129cbf22c400947d58146397a345c7d50d15))) (q (q (ReplayFast.packedGroup 6 0x12e0d285cf0d6218ec2dc81a1033a0dd41bf836d05f201140258fb707a6178c1ea821b166208ec5db820d17ad012e1ba836d05f2011487984ff034a173c358863b0b7226ac023859b06f6066c2d4819f0092275c2b0804b009e02c487a8b2301020f8c00381db1e8610c45a381dd0e661c943e78745079a2f745cd8a2506c20162027c5cf034a1ac41ba836d05f2011431d85b913ae16a488586bb0b4e0dec1c58f7901a61a6c08d404b834a173c358804906ea0db417c80450b52012c006847321ea442c1c5404b8b3606944eb85610b52067c0d0882b085600dc03580690b9e1ac431d85b906ea0db417c804503362b1c025910b010e0e2c7bc80d101a6135c0e38aba809700dc0cf81a10b3620ac03589d7009243cc2d080b11646283c1c181db044e0a6c254804b17b62f747368be480972c1c023c59b06f606840ce85a106da067c0008003008e3edc05883e3009602540d283cb05360ae42e7804f00e20734415803700d60e0c31c800d01021ac43098a4f1f8e060c113856109fe12a44d083c917ea04fa31cc04700964132309c19d0342011c7db89d68c1b14a458043cb8096011c1e5800d20990e5e4d0859b0b5210c40cf89f90c2604dc1cb43cb812a011c0ce81a11f6e02c42d3859b0b42067c1e58071105600dc035838313ae3f1c39c84d1158a29d459181da8797012c1bd819d06ea067c4e24397826628d20e6c04b033a06840238fb71822007c5fd40958096011c8268007012a01c4027c9ab009d02560258fd2811b0f8c3cb4071809601c45c8801f171d01c6025837b06ea0dfc1b68019002e0df2025c047033a06847db80b107c6000c000819f009206dc87a81dd000e02047ee804f135601c45e78bdd002e2e34415909900d62f6c5ea83ad0f0e2a045f483fd00962f92038c0710116011c0d0819d1f6e3f744eb81a31fca011c0d0819d1f6e012487a8081036e166c2d48431011a073456285d113422bd2046c047033a06847db804921ea001c040800d009e01c4046836d06fe08ec0ed837b057102364d581a1033a3edc7ee89d7159e0dec1ba837f06da012c11d808b0b9e29d40ed8fc705261acc24c8c410ce21962045c37b06ea0dfc1b68c1e80e3013c02381a1033a3edc02490f51fba020400381b70b36066c2d4837f06da06f411a8071009610c4521808b13422b02045c37b06fe17342628fff075101c61bf836d008e06740d08fb7009243d404081bd046a06dc0ee80b107c6000c000859b06f616a415e80710862290c0e085230f0a0abc3e68c79190e100c1e54071809e011c0d0819d1f6e012487a800d1fba275c00381b7034602c42d3859b06f616841bf819f0bc216e42e4820309a22bec035404f8c1a011e03880950036013c023808d0ec9013e1cb809500e2022c0274397812a006c4d587fc812b2ccc5e140719762007460985bb1829013e00d8015171e42640cf81a110562fe42d3859b06f60db45fe84cb0962013c15a80708117169c2cd837b0342066c0ce836d033e26ac04a82b9099a022a04ac9ab0346169c2cd837b0342066c0ce836d033e1ac42e785cd056a132c045c04f00e204cc4ef808b133d01c60d0819d1522022c4e8404f8342066c0ce819f026e2dcc04589a28097068c2e385b90bc6273a023c047071212040d1804b009e2e7c5c789ab094a2e745cb8ba3153e2e940388b990b9a1ac2038c5a70b360e3425884cb14d5013e04a8389070e06840cf882b2132297c0358007006a013c4d58bf917de2f3c0388a6b08de0e5c1fd83ff080a2fec87e8c02872f2fe41cb82a717ed01c64d58bf9095212e41c78c0700e218ec1b7847e812b06840cd819d136e022c53140718342066c0ce8a67011626ea027c19f034220ac2d3859b099629ac4dc819f034220ac0388a5f21321dcc3d8404b8342067c5d58b89135620ac04a40478336067c0278047009627d204ac36d06f60dd41bf8bbf0b4e166c2658bbd09622bda046c5a70342066c0ce85a9003600540468383012a18e41e09099134a26ac5fb89b317dd26964d289b997f212c45fe49a5a13206740cf8127025a002487d8773836600044d284b1184a1dcc62a49a5800230843b98c508c7312a42d3837b034206740cf882b171e26ac0968b9d051a12cc17e869b174a18e47d8409583460dec1b682b5057242642e78b8f13561ac2046c1a10336067404a89a5011a299204ac1a10336025404589b88ecb29ac00a801b0346169c2cd81a1033e1d94415839f171e26ac35884cc8ecb0eb400085a70b3616a426583c1135642645fb8bf917de0a9c1ca8765027d2bde1bd81a103360db40cf89bd13fa011c5c4909917760ad45da82a715ed29ae0d0819b033a26f40458a6a95c73dbc3af810c94bf06840cf800900d5289e0d0819b006a032a4d9c2a714be022c4d94773854e204a176c04921e9058e5718131144d0586014872b0ee60582058c1a1033a01240584161830605841768162968f008c0148b8c966302145984b3d805e00c461041638052060c0b14b29806e01aa591c04906fe0db42f08a0f04752b8624c8c88935703f44d54acf833a06847db8049037518360d0819d0c1928ee51d813316dd2aee31c867e950b1b9c361499d8342066c4e08af50306148c05c89b2809f06840cd819f136e013c4ce429986f6066c1ba819f0532316c6078bf704f6) (ReplayFast.packedGroup 6 0xdb40388a3d0062021c53f878507f60344066822100763dac60f4071809e30d2024c04b0b4e166c02784d1000a06740d08fb702be02c402480710052011c04589ab022101c60c18029033a06847db83c3008e066c0cf8a45097205843f28a7f0b4a2c1c4fe83fb054201c4097816b020e11a404a412f833606844de819f13fa0dd41bf858f04362b62024c0b1030606740d080051f6e057c02585a70b36013c2688047033631ac5e68161009226ac51e8b07137a024406c808f164a2e9456c8aed21322a0a088cc6116563142058c19d034200147db815f0096169c2cd804f09a2011c5ed8be9006212e4392872b14fe3d9c7c883fb00e22f7c234848109720562038c5e5214a148400683e0800b012c0278047000a02c41f18071025e2f6c5ee8be917c600c425c87710ec61d9c3e083ad17be3e8c2e08110825f013c025804715421f3c0978c7918d60ffc3e8412f808e00a4027807b0e4a0624398879f02c22a843e787c10b3616a4216804b0b4e13440978c5f079a055c8088c50825f00a402381a10336067c53784b906121ddc15789a30cea292c1d686bd00a62ca45cd407181020bb2024c047179a2fa4603816b02c1001609789ab008e057c0b180310e561d7c3928f67009601c424c84810092001418483ad134d00165e680051915044625c8c77100e2f9a002c047180e00140888a231835058e038812f0932013c634804f0b7a318a097c15f00e21204027804b0b4e166c2688047033616840cf852502c631ac6308c5f0966119c2878a51025e2cba0b1c04b147a00c4023872b1f2211a461d40718096169c2cd804f09a201c40818c3521de012c0238031147a1c947b3815980623d8a081c63d08ed022e0278047148e05845ed4071809e012c2d3859b09a2168439c85a915b61492027c37506da3ea42cd85a1009e01c429485250c7a040c7ed859b0b4201c429485250c7a013c025808b0a6a040c2dc839f0711040e2cd85a100e214944d5836d00960dec15c819f034220ac1bf81a3001e06940ac818b009243d41068a5913822332045c36d00960dec15c819f034220ac1bf808b0b72068c0d2818b041a0734466408b86fe012c1bd819f034220ac2e88203030901c6027808b0b36169c0258521099a08742cd85a7009614842668507033a06847db836d06f60ae40cf882b06ea16a41bf862f038e08ec10d9023040601c40b18102843b16a41bf85c90832056c003800b07ce20542dc408b809e0db4025859b0b520dfc385808b0b9210641f386168117166c1b6804b0e16141c0ce81a11f6e0dec15c819f10560dfc11d902317ae307452189c1138e2d645db80d90501013e1b6804b06f60ae42d6804f0a0e0f542f183d320420e2c811853517ae267460e404f86da012c1bd82b90b36066c1ba85a90b42067c29485250bc226ac024808b22160e2c7bc8535052606ec3ef8299009e09d44d7408b809217841b6804b06f60ae42cd85a921ea020459184312046022c5eb89c11486148a106c9cb173e2e440f18b92839b073409b81351f8507360cd819f142a04c4565418586f60db415e859b06fe1c3c11b8185038e040c10681cd0bee058a081c5a706f61a641b6859b0e1e040c52a8b5316de2cfc2fb85db18fd040e2d3837b0d320db42cd870f0336040c56e8aff15fa17dc3318c868207169c1bd8699033e04cc51d81031416176c64041c78336067c0e38a3914a506162d4837f0c5d058e0cd819f030a058a0e6c1cd185108360cd819f14aa04dc09a8a0680e30db42cd804b0e1e0dec15e85a7099a01c43fb85f717d22f7c2598a5480e32f1c0388be4839b0abc64341c78336067c5298137026a28020c2c19b033e27b20afc077176d04fe3b38b1908d502561bd81a1033a0dd41bf836d18de3edc5df4087808e1cc2027c37f0b520f9c1bd819d06ea0db460a8c13182e30641be864f0c4609e40b58a8c80970dec0d0819d06da012c15a804f1f6e021c4d5863b012a171c2f185b915ce056409f8a47098a056a09fc37f06da057c11a813e82bf10840c2413f808e00c41ba836d05f2011487987330f82003c2f181a1033616a41bf80cb027e0f9c30d4159833606740cf889510ce04c4445413f871a0fec1b78fa0812b021c027837b06da012c15a837506fe056404a82f9046e04fc02241598c76166c1b685cd098a1a044e1870c812b06740d08fb716e226ac0238bd7176e05840b58bf0810f013c1bd836d00960ad402385a70b360dd42d4837f05fa0be40228095046e021c1c684cb027e2f5c2198af5080a31ec614815918b104fe0d0819b01a2021451383d1204a0e1a04ac37b06ea0dfc1b685610a56003c00584b70a0e057a043c04f010e141c61a408780962f5c0ce81a1009e3edc5db837506fe086c038c37f06da08dc0d0819b033a060c52189b114b6023c569404f939a0dec1b6804b056a166c1ba85a10c760be44eb8045009e0e241d680870b9a1314340873900e21aec0088710810f43bc0238b3d0e661f0404384a9072a30d2043c9d706f60db415a859b0342066c2d4837f0a5608dc21580d1072e2f5a027c37506da0be402289d70c760dec02582b50b3606840cd85a906fe1264069852b046e01c421580d1009d01c62d3837b0b9a0872027c9ab008e2cf487987310f3e0dec1b682b50932034c1cb8bd5179e2f645f382a71555)) (q (ReplayFast.packedGroup 6 0xa2a2abc5b5001e045c3c4854f0a8a09ec2db81a30d96167c255c94f0956169a08bcba9022d0c5e0d1847083bf09e472a41cb9a8a058c13d81a31a4e09e469f41178b6e077c32f816304f600440d18e3d1c9209e408b8ddc82c7072c5e2831703be24ac13d85b70022068c2ab865f124204ac7248ddd0da2120c72681631c81155e5e281df0a8a155a2d3c1a3159a39722abc5a703be24ac0ef85511126153448e827b001e068c18e88e7015e17c404b8d42863b003c0d18219063a155a2cfc5b70b6a068c36584708b17082c1f2858a84f7170c13d45578156097c10b427b8b3e164c2ab83090aae0c5c2cf859304f608443bc427b8aae0c5c2cf85931bf609ec1088eda8aaf0c5c2ab8a691dad155e18b81df0b6e004409585570cbe3b5c13b8f0e862f077c00883170b52045e08b812a8b53077c18b85b70b523c3c5d4865e8b530c5c2db8011000a077c18b89211df6120c702431783be003c2a6854f0aa2151448e88930b4e0c5c47380af012e35722d3c9251126055c48c45a185ca07f22cdc4e5059e1ea4321868a8abf0dcc297c37103f914ae19581a304c2085a232c46504ea29da232ce1304ee38a218bc5b70b6a0a2e18e8297163a1b0a104c1a504aa08da0efc5b70b6a169c2d4859b0a8e18e432081a305160c5c0ef82f51c7a082c76b41df8c16166c2a3829703be08242c98897129e0044005800f02a6397c1f9c35703190c5e320828b034639341058f12841322944c8815712ad077e1f9859b0a8e0a5c0ef86a10d3e253a0efc64107e60c5c38a828b001e0044305859b0a8e0a5c2db90090b4e14ac2d4865905c618fc297800b0dae209c419837703be253c44b808f02a6214c72f800f0b6a3c0428780c507c23bda0efc1a503460cdc40f8c4f1dbe3934780820908ca1edc45081df011e236c596885c88cb0cdc2db855f02ae1bc444e82a908ca19aa1f9c60b0b36151c14b85a707e50a2e305859b0a8e0a5c2d3828b07e7228c4aa8157131d0a2e2cd8547052e14ac1f9828b1296055c4bf43f38022182c2cd8547052e16dc804889711421a8c6b283f306332d0c780428b8b36151c2d0828b06320a2c2cd8547052e16ae2d5894e86331a8c306428b8b42003c2cd85470c8216dc2d3852b0b521964171863f0b3e164c005864d02020a2c18c85ed0cea1a8c350898d0c9e264233ac00f0b36151c14b85b70b4e14ac2d4865905c6167c2c9800b129e254434f89570c9f43541ab80b10e1a43241338603019d19362db85a70a5616a432c82e30b26068c14783670319168632083170c16166c2a382970b6e169c29585a90cb20b8c31f85a10b3a164c29781a30a8620c43be81730202041c14783670c9a253c4408151029e22f40c78d65001e2902326c0110016003c0ab84871ef919062cd85470c16168444788f70c820a5c0ab88ea8c83169c2cd85470b6e16a42da86398e921b0c18d8b1c8c273b5c17a8f1287630e3c1d8460b8a56045a2d4c52b022e182c2d481a30a560a54008812705c20a4418d8367073a253c2c9818d0c1b054445e460b8b520e7445045a98022068c2958295024e0b84148831b06ce164c30582e103460a4418d801106ce164c2d4460b912e05740c6888a8c0f25544a98641129516ae0a988b08b53002c007815302ae063472f45a78a562ea2048c08f012223ba2d0c52b03462ecc10c459b8a560e2a2c7c1a30431163617c8f7c8a57167c2c981a304220c2414a452383460dcc1bc828e8a0f228c2f8889889af0d2480744b799d634541548d0289130b4c2ed868888d7094c071446785c22d021e8c0fd093600121e7c00f1f2d0f2e0158f6b03063f621e4c79b0fba2ee21cdc40314f60f3a1cbc557065a05ea1cac39519a2337413c8cb6872b0e54684827b19790e5613b8275198d0e066898cd904ee340a1bfc575070e11340b0437d88f6278c23f437b8c6e1264002437587ea05821b7c5e516110016002847a86db0e2c1c483e320950d86227845b0ab500160028b7c8673001451f4309800a3e7a181c0051f11096e002825a8603001461642ff800a2e8217ec0050fe90bb60028db6857b001473142a1800a2f2a14cc005106d0a4e0028b8485030014755423b800a2d6a113c0050ed90876002871e843700143c54211800a4452106c00522250736002864c838f001410841a1800a439a0cfc00522010676002909e83370014846418b800a423a0c4c0050c15061e0028606830b00147cc4163800a3e120b0c0051c1d057e0028a1e82b300142d54149800a0e02097c005067104660028148822300143c740d1800a0c0a058c00506010256002808b07ba0f841c18bcb0745022e1da808787d60e1a038c005007a02141d28bcb07c1013e2868118809702140c34049814a4462023c5cd0cf501161cd8386800b166c1ba85a106da0014306804b189a013c4e4819d03423edc002859b008e0dd42d0836d006212e487985a5075a0bfc02284ff0a4e26ac7d1858d00920dec2d3804b0b36013c26885a1000a0db41ba82ff008a149c7d189ab008e1cc4408819b033a067c6048c8d02d617144f28b73152230340a18ac3057a426468b4049800a16841ba86e50912166c1b6804b000a1c2c2d3804f09a2011c0ce816b1f562acc3508ab0800b012c626804b000a01244e18085033a06847db815f008e0dec0cd837506fe) (ReplayFast.packedGroup 6 0x45c00585b108aa03441e083830756235c0ce85790aee138c46d88a711c614c433b471f85ce1c5402482dd119a1c440638693022e002c2d8871f11a6115406883c107561d262bc87278262229a38fc00f03460dc41bc83e30e911c5638a87110092031c349800f03460b8c16e837106f20da402888510e3e1c9c3a4c21701591c9e4288117001616c422a80d107820eac2bc8131108d1c7e42781a50346085442581a9143a09a417c88528e2b1c4400882e305d23ca4345c0c70d1e1a4c17382e305ba0dc41b4868b0ca21c5446688cb11ae1b6c0848cbc8e2b068c18587150db61c7c49b81091982078c65b47158616069448b8715055633ca345c5b70cbe12640d1868b119a232c25b86db0b7e334236dc1a30e3e0aa436d8cde8e3f06940d18ccd04ea32e2345c1a503460c2c34583c10e3e165c6798ce7199a32e467484c904ea12bc491468b8616045c2db800b0b6a16c41d586c9054203442bc85770d860bec345892f026222c2185c1a306151c4602480c70d1e002c0d185b105ce0b8c16e83a7071212947d18727126223441568711096e1c7c0f18cd08e4f1c9c02b805310911c9e2d8800b074e1c4438f83e90b7e340a38fc1a30e2a1c7c36d8275119a078c660471f996e334c66f8cd919ae0aa4257880d07911c560d18917119612dc15481e319bd1c460d281a3199a16fc67546db84ea0aa466444b7834a12da358c1e319710c2e1858cd08d430be44a2468b85ea3402156c05100ae2152024c01105c60ba479480c70d2601241568fa28b1b09a42c646478aee1b0a185c1a506150fa60d18cd11c9e0ebc729431799be0aa4666430b99ca078c68142ad822e11741e0849701a1030e46481a911c90126063868f0d26045c2db800b001e16d42d882e705c60b7417482c106e20de41b483e908b2012406880fb01f202240518317055a0eac1e086a10ae615fc06183e105f21b34323830b0d160414358890b1212241448686d1871e2cea358c81f0d621af40df86748d7b233402b89308d631c9c65e8cc9197e2c44665468b922e232c34588fe8d43031c34983e908b20da41bc82e905ba1a3c07c82ad06e20b8c173804909ba0c5a156c11701a2002c0d2800f0b6a16c41564317822e03442db800f0b6a21c4435886d03521a842bb856d07c2220417c86cd062d1a8643d88730016068c2d883ab10fe0f0443b838f1cc20aac72743e987d20e1a33ac8cd026a236226ec4dd127204c445d44dd826604d445744398212041444e43e9818e1a4c08b800b034a003c2da85b106f20da422e80d101f20f041d582ad8af215dc06a90cb046d031e34786930c7e045c00582e705c60b74174837106f201a4037845d01a2156415686510cea142c1c18499094a133c06384dd07d2262409a888687d3002c037837106f20c4c350813510f221ec29f84390d461ac436d83e90fa620ba358c1a30bd617c426a821714351a8e08b81a3011208540bf886d012e219a350c11703460dc41bc897312d214fc21c86a10db620bc3e983e9011208540bf88f5012e227a350c1a306e20de42f585f109aa085c5a744dd834621cc4998941127224d40cb853f08721c5418984dd0f661e9436d85eb0be2135410b8b4a818f045c2db800f0b6a0dc41b4856f0afa15ec36183df05f605ec06386a1112a24ec0a988ae8d431a8435140c7818e1cda351c891121a054c45546a18b6a16dc361868b0d3f236c453815d119d1a2e0d281bf161e2204344c135130519d6005806f10e2245c1dc8499099e19ae09a8922855b1a4c17482e70d1e0b8c16e82ad0715193e43581bf10dd193647480a11129191e4478893111a22840d48316855b00440948117001601bc034845d01a212ac021863f03460b041b883790c9a085485f83b90c8e133c327866b055a225409a889e8cd7068c438886d10fe042c0d48ded09663792326c117001601bc034845d01a218fc1608089014a028c326430b86160c541888b488c9b12ac005806f00860ee432384cf0c9a193e49b887d026a25f2326c64d112a227c09a88668c9b14f4156887110da042c0d487f28c8f235c43582ad1119168613281a503461682320c1a5166d18e62b3856b13150b3e32282cf0d0d15462db80110aa10c2618483888c1716dc008849108f516a60d18e4b0b7e3c222d3c939071e24c22abc2570469154627984ed08f5151608b800b0b620ea480385750a0f104406844ab8b6e004423d856d08f9125e2db8011001616c426083ab0ade11fa145c1a50346010c028828a888b111429f80e10db21e943a94495823e1ce2145c1ff1195042e085810910cd09ee0d181a503fd072e46e88df0bb223420b1c00b00d616dc00881a503460c8c10b812506e20cac0fd886312c6196c49588e100aa0e5208bc1170a9a153c24a828b02c6125c4b788fd012e072a0b1c1170a9e153424a828b0aa2058c13d81a3111e141c72a84a1094639d413c8de8892f058c13d81a3092e191c72444978942045a0e5c00f022e15342a88495051602bc13d81a30942128c0e54495822e153c2a2827b0b6e16d40d186cb0aae169c24a85130955125600881170a8a125424b85b5001e1e240b1827b034639446f182791cc9169e00881170a8a155c24a84970b6e16d42a786cb02c609ec0d18e5d1bde09e473f459f92ae17ec481428b8b6a045c2a785450b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x68c20041ef84a2092447c41738346245c49e890104a20bc4404880b0efa1e340f781a911d2085405280890c9a24cc18881050a8205ca2c2c90912ee17dc4bd428b926a06fc4844055854a027c0248117001616c4174804321a2034414585851086015421f88768b0b0a9408b90d101a20a2c021809f0092002c2d882ad087f1a541e082fb898e0eaa145c379054a010c07c828b013e01240d281a30b620b9c16e82e906e20da40f382fb087e015c35e82690d4110fe008800b001e0dc41b4858d10e50a2e02182a5013e012408b85b105c60ba41bc88710516015c427891b01f213e406882fb89f21a5421283c0854b027c17182e9054a0bec438828b00ae213c22e891a854b193c7b082e905c60b9c242843f0c9e246c48f82dd122e168c21b809f009206941bc8369109e16141278737046e02cc2f980e30d2a0c2c3a887590cc20ddc404871b054a249c37a86051259193e17482e305ce121421f887105ba245c2d1809f009206942da85b106f20da422e845b0b0a08dc30b86950cda19aa2c2c84f123e002c0d2800f11fe033c0df80b9194d1216005806908ba01ba17dc4850c9e117417482dd05ce027c2c285a30092004400581a5001e068c1b883690d2a079c1b0826905f6214c0288f7c8c9f121417482dd05ce027c2c285a3009206940d1837106d21a540f382690c9e015c156894508be156c17d464f8022002c00788771efa015417d884308be156a242c2e905ba0b9c04f8585034a0de41b48237090a207a2c4cd830b8a36622c3ceb903d238d22c2c8730d7a014422e8850890b193c0df805700a2241422e884c880310041c040c7818e339221fc0490346027c0d283810616031c200c1e3199d031e67882771999027e024809f0d2a0b9c16e82e909de10fa04fc40105c60b9c46582e910d6012400581a305ba0b041b883790d22121404f8453089e1144226843700d2212446888dd018e0e542738253042a0404044882c890b1a44173811700160ba41b88369090a1614037845d01a2161c37c85710afe0bec34f45878d22045c24282e900160b9c2c2806f08ba034443582dd119a16dc2d887490d011616242869108020b8c17388cb0092045c00881a305ba0ba41bc8395087e04942c180d101f6131c05189d88b0711642aec45d070d1216173869105c6232c024811705ba0ba41bc8369087e19b42ae84850af21606068856988ae138e22d8386890b21ac39388cc887f19d4435440185ce0ba443582e311960b74024837906d210fc200848509c6117422d855d0cda19d22aec8dd1092235400581a5001e16d40d188e30f2a17d411b88c9019e02e43da8d8a89c721ac46880531ec22122242d0d100921a5221fd0d100921a5417482dd05ce434404f811701a2010c43588cd0e92235408b80d10b6e0044005800f0b6a16c41d5868111b20f0437c857111a20f8446d847f0da1027e04f886a8803114c227884907d3014c46840c791a62374424800f015a231c04985ef19310126024869305ba0ba41af80c686630aac1538cf2818f045c068857d0aea027c4398869026e21fa04fc11701a215d42be84dc80931a3c34981170b6e002c2d882e705c60da4024855901a2027c46a85690ac6157447188d911b61c2c356865f08de1b24264409f8d26045c024855901a216242c385810d1e18fc2db800b0b620b8c16e82c106d2027c48b891f0ad2158c2ae892d1246249438584850d5a1a7448c865f12560cc4186846f0dae132441983a70f6e1174127884e813f0da416082e905ba0b8c173863f0d1e031c024809f0d26045c2ac80d106e210fc200856907d11006185893504d20be44a443e9818e0b74173868f00921a4c08b855901a20da416082e905c618fc04f843f061616142c1800f0b6a068c1b883790aba138c22e845507d21a2c1ee824f020220b40a280890ed6085439d80e30166100405c873701863352271c0490aba158c16e82e70d1e1a4c08b855901a20da416082e905c618fc063809f087e004400585b1074e138c794867689c716dc49d894312721c2c26486ad08de197a21fc1a50346015c02881e7062e15a42ae83e908ba1af44b2895d04d212144a243e990a2219442e8269090a214a18bc95908ba21620f3ca1d03c207a474a409f8b12161c2c085590022002c0d2800f034621cc438886b10f615a42ae888911021c2c24286ad0d3a3df4443826906620c1c18586d7143a20cc0f387b68093068c174837106f2027c02484e282ff015443b404985d2027c0248843087e21e4173886b05c621c416e8873018e1a3c2db800b034a068c2d881a902fe197c1c183a710ee015418b83e882ff0b9c174809f10d60b8c43881a9040e01244218011001e0dc4328812910fa279c0bf46778db60c2a29ccddb03ca379a0bfc117034605fc433810b011e349a21fc2e905ce21ac1718871022e004400781a306e20de41f1843f0ca204a443e86a30a6221b405681a902fe042c69345318346085a21fc84303460dc41bc8887087e138e10b886c887f0f8c00781a3040e06a404985f1015a350a04fc049018e1a3c34981a503460b9c17182dd05d20b041b883790e221c5446688cb11aa212421f871f042a231c187824b0a62234c049809f0ca223842f88d4d1ad20aa46b9409f9196045c008812911ae05fc27181090a7222345d6809e8a63) (q (ReplayFast.packedGroup 6 0x1a7435b89af065e0d9c1b5834d01aa037c72f88bb118a22dc45688ab0aca17ec12488a70486141c19b4249809206b60d281a303f9037e02481a5034607f431c81930b6a16c431081a30ca609244c5895712f624b44718915060e0b2c12180bb035a1edc1b287c50eb2054409988a511120e5c39082e9023e0224021898101be2194031866b12ca0ec44b841ad834606b45e9424983261c4c3788377136226cc47f88c913560944124890f0a5623924d9c0bb0bf636a24d8c949123e235448482431c5d26be2d8811b009216dc7c086809357240c71788c89353012434d45f18b62046c02485b70d0216d436283451f0111962f785f11329077e0d184651bd2077c73a45858b0a40d42fd85f9132d269e0d189a88c1b105406845ab863e0be20abc5ab02ae18324d2c7190e2e264a4d1c355068e1b1247ac345056d1ac60b58c968a731ac447a8538934302d46e4499f830212a426e813710e526762a3856d01a1263e25982af12710a1e2a3856f050d26362e684c5074525fe1df838909ee01aa368c6d108f50f2e11283ca8d531aa4808497d807a173455349738bca14841ec496980121d8c1d440c180f603024b1c4c5082e102c2e680d1051613d41d4800905d9257631d847e82cb14440b28ad082430b840904955807a401a450c5970bc62282492c01702862b8a0e1c2a903851b7636e83f8924303344f980ce91ef00341bd48f583c207a46fa48b1871e02dc6de4205840a07f2451c52707b1194e19386529143107486542ad834a068c15686b0913b04140838920911709940fe48638b6a16c4865862c8d6333043588cb690bb137c2738a128ef719443bd483783c2078c67b4587906a161c677483583c2078c68843378e260cdc5938e2e9067154c372465385c6194c14846f186861bc238fc8330e3e3c0a419c5c30b76390a0a4c1490a3e19221bac19d0ada0dd2415c5970b46132a402c6b31009209e261855b102b115c0684811825e0e1a3d2c7a519f920362f283d890170f8c7d048098036324a403c3eb01a11a5664190ff0d290f7e2f28ac921c23e4c22783de8ffb15bc2b980d48ff3021411347f788fe11f43fac4c1092603420b7c24b02dd1fce03b8fac8fbf02ac89280ac8fbb18dc24c838b0712196427c81488fa716bc32e42fb8b9a0bea3dac44f08ba03323d9c40f07b91ec631e83d0854b020c1524507987a16ec62144238846141a1bfc50106fe42523d4c45913d511a625784688f4b16f467b479583b206e40eb81d1036d1e3e67c85bb19ed1e3601d8b4c8f1715b42944787807e41ca3bec5bb19f11de628885131dd51dde7a98efa8e5b168c39647738f7e1f3435242dd87561b2416e476d84aa085a3b5c573203d1d9e042906685330c6c14c47658ade113406847638aea05823a9c23b1ab91d262de8f0e8e4f0ebc575471f8b7e391238dc48107c628ca1efc5e504220e0c28f83de8e2b0d9c1b9823485db18ec23e847b0a2a12f406842b3802616c486f838883a70b5c15b8367052107460e881d305d90ac615882b3038d0ce60dd90bd04ae0ce2381c2e50405155622a83c0813b029c2aa90730376027438147118aaa049a381c32502f91ae628c86b901a2116c41a46f593b604a236dc37306f20a4236bd02b024d1b464df812686030c0423e46a389e2049a350c0ed01991a7e1d5910f02211a5e290847c8c9b0d5c326416f940a023c0b746938dee178430c43d782fa02b41eb8081086110ee22484e0881310ec20441ed8bb607b4244469186aa1c2a347c49307151a2e1548bec8cef10642f1808b0b92124c246809501a2001c260815a879f17242dc83cf0016086a269c4d30ff211aa33ac265217519ae19687d48c9f194434d44e1816a091407142cf89c20b3a174c2e909fa3f8a326c57f0319158e22a80d08a8313f417486968887110c31244098ac61022238c66d1bf911ae225846a887f38fc772820b1aa9083e226820e880308946d6433986360cc61a380b0861700fc2e881d720aa06e40db82ed869a0ce2173c48d01a10b767c982a10a6d0a962f1817387e2061a02ac49905d9012616e85b10b6e012402a81730b2a15ec2ba86810d290a2e27c817f889e03420b9c055022e43440a3c35f01a104d6156817f1085031e1558146813f0694198830a80ab027c08b81a5054a01540b981350616031c06886910661031e02a809f026a0c2c0b982a50092002c0d281a30b620b8c1748595087e0e9c15380c719ce21c45bd81310af222b209ac173054a027c024811700160b9c17182dd05d20de403784f9190603441f3837106f20da41458871026204d4456857912450a2e0d28541046e068c200828b08e216360df881e88e3068c10b80c2851706940d1828b1c6616f471b428b8b6e004400785b5034606fc145890f0bea245437c85770ae20f84486847f08e110061888e35054e395a188c31103c63d5413b8f2c86230c44764417380aa0a940248117001606940d182e705c60b74174837906d2245c49a8173018e01bc27c8c8301a2100449e8541046e24042fc8ec91c6a0c4613b8e9882e70ba416e8873126a0b8c02a82a5013e012408b800b034a068c17382c106e20de41b4831100d201bc27c8c8301a2100449e8541046e24040b981e30bf2391a2a0c5b50b621c0c30b440186f20f9a188c2dd05c6245c02a809f0092) (ReplayFast.packedGroup 6 0x22dc2fc838f017236ea071c719048a066421b80110016069400785b50d3a113411e88b5221a1ab435f88c31cbe14fc2f5830d0db220bc418873b0fd21cf40718443096a10ba121c437001e16d40c98567026e240449e893110a21c6426c80b508761d4439d87d70fe2090c49a844d047a24cc886853f0d5a2502121c5f9081107b613f8043086e002c35b81e903da04dc480893d048601b4498845309b2177449a83b30f860bc2121c1a5001e16d40d1845d089e1154428893507ba02d42fc84d31b1e078c6c541ed915e163445541e98016117c22d806c81e716c400581c9221e026406f85b7034a16a407986fb0dee19fc11c8f8105b20b6c401848503d204cc45387a708a2117c22d88b7026a211c459838f017232b20f4c48510d615a43d340f38b52150c2d8800b0392443c2d1809901be069415d836501e60b947f1806700c207a409b893110a207b422888b1126907b6498893f127a176478441e9834a22bc46088b303d222fc2ec83051d7907a60d281a3111503ce0d282bb0d6e07a402180f3115e230416484db091222ac0df824303da3af445f85df08b622ca244c2c9034a0d5411c82350c0a08fc45f85db03da0c161538f2e81e7010c0d28137127e136c29880f312020d5411c8235205e17cc3028259126a24f442885db016e134a079c0430b2e002c1108489060a03cc387836b21b224f42ed8f0881e7002c2da85b10dfe02c431580f30c36113c036448984860cfc1698717032610dc39187b70e76206c270848910a2117c49e453183460de41b882e10a6107a60d282bb0d6e168c0d18fe306f20dc4170873703d204dc298c9170a6223a40d48e4a83d306940d188af1156027c0df8e3903d23af22d4c00b0392165c06f800f0f6a152c1aa85a88d6f233409b88a68b5316a420a86b68b5316dc0d285b10e1e08dc1ad867e8a97002c00780cb08a60352168c00f0b6a0b422a1c6610b62002c0e4910f0132037c2db8011034a0aec2d48f7108f61afc1b284b90a961be42a186f08df30aac378c8af125e054444a454b823e152c1b88ffc8b5319840d282bb0b62002c0e4910f013216a4259464384b208d22d4c5b1001607248878099131e12e477041c9906e1bc40e485a8896712cc75184b11d6516a600585b10de20ea4008809901be045c2db81a501a21be42b8847f0c8616a4259c4b309723a72321c11701be034437c85a901be045c0888643055e22bc49a800f022e037c088800b01a21c0437e88c501aa16d42b882ff002216dc23f85b10de20ea432180991b5e0aa44988901071e02ec4c78db88de320dc00586430132037c08b81a5001e16d42d884fb0de21a7c06881110df215c438086fd05fe231406a88f5115e24d448080bb1b1e16a44c784b91b7123d60d28137116e36bc15382ab161a12c475148c58016069400782370472096406648bb801606940d18b34906f026432183648de300447b8855102b10d964cf83648c87026406f8117034a190c1bc804905b20b6c15d86f90dee0344005862f0de21e9c1df806e8f4f1e9c41b881e900722ac099886e8f4f068c401813311821e9c45f48038346221444187a78bb6390a378c8a7026621aa321c0df06a23e022a0ca1701a10cd60d281a3066a07940f48d82866b06940d18d8903c2364a17bc457070d0a7e17b881e84ff002c007829e844706942a08236813322ec06f81170b6e16c434e86f1129a026413f86f90df61bdc7c089390cfe04c443f84fd05d2034419b8223103d0a7e07680ca844722ec19a81930016003c14f822301e61504065890b05ef2ddc6ce42239db230c40d28c33046e0c1448582f704461e9a2a0c0f300160694007823904ae1ed4036427f8de2037c34e8643130e2314356894d034a0aec49c88bb0b6e04c443f854109fa121c47a827f0cbe3d1440148f5834a0aec44fc3371271190e04c86f101be190c35688c48c871a0c0d282bb127225342db8989113e248c32d82690c85227e45d8683129a0c1c401c151113d0c1e2db81a3064a0a3c4018290813323d443f809912460b5c26e409991ea21fc02489870e2e0de41b488bb0de2253419a80df034a0c1c49682bb05b2198437b88d9046e242c12180990bb6177c4c290bb12b524b647a84dd10fd23d602489870de2253406f85b7034a16c416d82e1127219fc4918269118a1ab44c4865b0c87190c74d82af1e7523164a688a5917605744c146f19176037c1a586bf1306054c17c831f113d18e631c827504ee387231ccab71bc10cbe2e18ed681bf1bc431c832f01be069415d86670cd22e1c4cf46678cc6199c4a14669933619a449f4543834a0abc749427f820218fc3288655023e2624491889f05860c4c13f85428de3262c31c80df0de2069415d89390cca43444c347c585be269a3acc34705f11bc606f86391316069415d89390cca261c02486988d6f3d84066466b88be185a31cc0df0b5117c60d283b1868e1c5417c436589ba21a2197c0df118a0cbc0d282bb115e0cde153881e865f22ec0d282bb115e19a476e411b834a23d206fc5b1023601242db868101be0b2e1b38f8081bf16c42db86811fda16c408d80df022e16dc2da86cd0ade0a2c1658765070d0b2e08b856f04930a2c86740df8b6217c42db86810b6a037c36683211fd9037e2d8800b0346046c2f886530b6e1a043308011001e))) (q (q (ReplayFast.packedGroup 6 0x81c0288579022e16dc15f808f0cba34ac27788150121023e15f8011024a041410380510af2045c04780d108ae0244695408f80a204140478287057e0044092800b00d613bc156800b00d606940d181ff00220494005806b085e232a111c76101a104d6005806b034a068c13d8539070104160d18219011e002c143806b018a01442bc8117002223a4476884b111e0cf416384e70892041413d88c7049e04d408086d7105a13ac04880d108ae14241eb4135918e23b40d18295026a041c479865511f6177c3584135834604d2082c0110346049408281359986170c65b408f850e03140d18873011e0864436408f90ee210c2248867001601ac242808f04f621ac09a82c51716069418a824b011e039464882231929104e49f85df12610f5e0d2800b00d6068c0ff821907ae234443588c71092072c4468053011e325a1ebc1a3001601ac09a84651a1e170c66c418f84be063a1b7c657024d0d4e0d18d430b7e35b215fc10b0876224a151c66d0e1d0a1e0288579022e04bc005800f124208568488050818b41e40284099801616c420983a680a301440628117054602642db85b502d21934545821508422a4a10ac5b50b6219343f7818c80a3014408b82a301a202642db80110b6a11ec247818d0c9a2a2c1b38a86841318e47938a031c9d05c600882f9063e0c6c092416f917609ea062c09900a2045c15180d1151616d42db864d0d8a06341b3836b069e1b34104801106de42941a980c5050e05bc2d8868102e2038c1eb4171801e068c05582150122358a0b7c5b10c9a16dc34081170022003c0d182bf02e213e427a8653025205ec3ef8215012205ba1a9c5b10c9a16dc0c6834f0d020d4c1b5811701a218bc2c28f1721a205c21b7c0990c9a16dc15185b515161b34028811701a20044292848d0e7108262da85b7013219341518a8b0d9a05a4028811701a2004400585b121be0dbc39c416f801601ac00780a9034a1184244816f0412042c0638d2c82df22544748931126e214422481070a7a014c0b7448988c2327c0a18d3688c3069443f887308c212ca242c199032e210a12fc00b001e097c12a80ce88c30abc1538d6a8887089440f443b8216227443842bf8cc213f415f8170854702642db85b50ae615fc15186c3069220fa21cc43907d304d442483e910d510e60d183951252232c48d85df19ed10be0d281a3021614e446f88d710922234322808f1a69101e13a8e788703002c03781a310d6232c46881cb1092014c1c043b39d7a16f476742a38b6e16d42b9857f0d99042e085843910f908260d28923122e0abc25940f383462d92028c56901e6026402880490b62168c2db86990d020d3c7c041e58b0e101c71a81e51ce1038e0d18fce81230a8c04888ee81930694064405181e616c42cb80990b6a014430c8617082a407a028c0f3013216c42db867b00a20afc0b881a5001e16d478b835f0b0a0d4c11b837306f2038c22a83dd077a0822164c9790bb625da104c0f30b46165c08b85b70b6a053c1e882f91525038e04c80f30b6216dc33d8051057e05c42c18f1706be16140718353034a08dc1b98209047216d423082f90d9a0ecc1648f090396110c4cd85f513250b2600780a9113621644ac897912ee23c404785d91add03260648238857f06941a7901a82e30afc334898680a3160c2d885b701e619ec2cb8099001616d40d1805102e209ec035844f0c2e038c164818f06d210261b58204857f199c4c58665127105c61a7864081c706941a980e280a316c42db80f30cf6002c8878437001e16d434e84850812113c22a861707ba10bc02888e31092237446c88d511a6159412986630bea1bb47a48f4f107a0ffc0b8405181e61214204844f085e16c42db867b034a068c21d8997130a217c441866300a20afc66f81e319e510ee07984850812113c21785b50b62185c1d685b70cf6176c24a82bf111210ec244887a857f014415f449590ca216c18b8663091317d47ab442f8b6a16c430b899b1326218444288df12f201442fa8406881312140798409085e119622189930bba2582221c5db0bbe257a217c0f3090a102409a842e887721fc4448663110910be2d885b701e619ec15fc1a51a2a12dc15f85b10016443c25c8d0c881316c42db867b11c6237c42488d910d6072c468866300a63452203c1a50346336c41a8cee8593002c0d2800f0346033c22782c8820b223c473810510d902461518091111d0fce16c88ba87cb0ef403642a387ca023c15143e5908a024c44c423d847a25dc49e8951124e09a46d743b38b2e045c008800b034a003c22680cf046e0dcc0be817b07da1252151c09110ad025e23282a28123024404b884a867b212c029886c861b06940d1826300c207ea182c0930bde0cf2178c00b034a068c17282c980d607fa151c8f90bd623f213fc1a310b6212c42c8855071e10fa122c5df1d79090e0d285b50b62114c321861a82e31cec3ec87e901c2101c1f2817084470a8c5af41c9882a002c00785b50b62033c22f861a81e7165c1f980998392168c079804901321a620f6c00b034a003c0d1825703f61a8411a40e384ae08da06fc0df115602e442340df817602dc426409981be03cc33786f70df601242d8800b0392443c04c81a503460d941748043044609fc0f6806700c2222c12188ab1166211c45f84d901c6) (ReplayFast.packedGroup 6 0x110c5bc80c31cdd024600780af001603540d18090853f003c00580d503460a7c0578e0901230a1c0488d250b8a347214fc1170022003c18f874105f205f41b480ad134e117c06884eb0edd098605580510b2e15dc11fc62d0b09026608b80991f8a0b1a04cc0ab011e014408b8099033b431c0684099834616c422c845508ae16141a582a305f20b241b980988157067400580ab001e023c06a805104c20a1c22c823f058e058211fc1171f89072e47f891f017622b20cec0ab070d034e008812b102e08fa055c0a1011e034c1b98321063e0ab405540d380a2023c05082f906d20dac1a589a7033a072c1c18051001e045c2db85b507ba034c54242618346093a0e5c00f011e002c06a80a1022e0044095812902fa072c056845d0ffd072e38e82ac833b13b4007800b01aa12a408b85b502f602ac1f18455033a0e0c06882fd0956072c14380f900c608fe15f8e068397370c3cb8dc48157003c00580d5015e27a414380911a45028602881170b6e16d42c780ab014a02840e584ed08ba03442b68577063a1b3210bc8af126a02ec48041cb8b1e02ac052838682c736bc14f890881c7235405d88a68157014486380aa81c3168c0b040df88ca072a055c0df0656068c055825d042d02ae071823f01be0384169858f0656023c0c7800b00da01a40558051022e16dc2da826101a215b452b86cc8157014408b85b70022003c2bb86ad01a21154055817b02c6047c23e42d380a2045c12fc12f0aea39dc068423f81c2037c195852b0b1e023c02881170b6e004400581a5001e16d42d880e3042a0bcc30d86190d2604bc356811100da15142268a21015611f40bd877b023e11941f48cf6842b0334214860c81c3037c195852b0b1e02240d188490eda23742258253011e229c34e88c9016a03843a88377042a1abc35688cf02ba236a10ad03702da238a06fc58f022e003c0d182c701a2037c22b89dd01560ca410b418f834a003c00580cd0472068c0f2825f066a063c65281e3194d037e08b82c701a2023c02885b70016069400785b50b62038c06f82ad089a0334179861b042a0a8c52b86c4842b11342d885b50c3606940d182f704ba0bc40fe40df8b1e0b1c071811701a210dc044808f00a2003c0d1869d01560ca410b823f06f2097412a8323031a0a8c18380de831b16dc2da85ab0d89037e188800b001e032c2db865b01be0634169830312da24742ed821485a7269445f899310be249c4ca8193067e0b4c070831316bd0c0e2db865b060624ac49485eb0bb6371a181c2150bb621841818998842b068c6d98d8904ee372a0c6c8ff121e244c4268303120d037e2db865b022e037c0c6825f088604bc47f890f1226241c488890508ca14fc2f5859a831b045c0c6812f04290c8e00781a30b1e0b1c0558329042e095408b80d100a216d42d8861b0d260c5620884d08623229c42488c911c2234c46e88cb016a0c0e18985eb08890ab602884ed05590bde164818c85d3113421982d1897e0342164c00b00da003c065825f0592232446e85f911a90b26232818e858f01442db85b50ada191a156c051022e16dc2da8455033a191c068428781be22dc42c80b51211098600583e484bf037c2218908849f37642e28d8a842b06940d1891f05920c4473841e5834a068c0f2418f866a32ba0c6c00b00da06940d1818d08ca161c738418d8016003c06588a7109223240e589a082c7168c1dd84ca818b0694321408f80a215e404785a309da058204cc3710409023e04780510af2045c2c180d0811f03140288579022e16dc2d88287011e13c40688163042a0264268864d0cf9058e0288579011e0a1c00581a503460124174806d031a0dac0fe41058cda1342047c08f020a058c1928117024605ea0b1c287071104160478105050e01442bc85b7002216d41cb818f02520c0c0b18357010e1b320b1d11f00a10416047828702c604120c7c117069205c43a0416380a215e408b84eb01a216dc2da8163010e1b0c365835702e1058e02881170b6e16d40bc87410d960dd41c34105801601ac02881170b6e00440d285b5034604a432f817b0e820dcc1b886c503f611c421c408f850e01442bc85b7001e023c05580a9020a058c0c7865f049e0984800424f857e0044092824e831f014408b84eb07ea03420b1c105001e023c05480ab01120a1c06280510af2068c295832b01c6085c11f825d02c60c0c226818e82c70044092800b00d606940d182bf0a7221ac46688dd11a2212442e82c7088e413a082c00f011e02a40558287022e00440d181050d9e194c0b18b4506de148a082c0510af2045c2db80110b6a068c26b86c50d96435408280d1054213bc0938659052904160d1844d04be0c8a047c28700a215e408b85b7002216d40d1808f09ae041414a86d709d6034415686cb010f021c06942ad822e023c7dc8105811e0a1c0828657071104160288579011e135c14385b7001e16d436286cb06ae435408282ad0cb20a8406982c588a2115c1ee42ad822e13bc15180d10c0a0722082c3d70cda2b5a047c1050022068c092808f057e34ac702820b1bb9093e09a824b809242b2047c08f050e0144275824b13520f5a125c0510af2045c27580d1011e0a1c2db85b507ae012432890830cda1b0c16880d2811f0a1c0288579022e023c27582f701a1023e0088125020a)) (q (ReplayFast.packedGroup 6 0x77c37f811b09de13b417c81350a5d077e0308051011e015c0a780a9034204940cd84ed09de04d40d281a303be079e1b481fc83bf015c028808f00c2053c092819b09da068405484ef026a06940d181fd06e20be20cdc1170016003c2da85b101a206ac13081a5033506ae20a866b04290686054814f00ae01840478051022e002c0d2800f0b6a16c427882e5023642c410a85a10c32066e1a38556824b01442da85b10aea066a054c057029e1f140288011033a0494054811b80ae0184085c08f00a2045c2bb86ff0dee042c06840a9801e028402b82e5061a02a408b806100a2068408d81ab054216841b0855b041e0e1a0d5c5b70b6a16c436183211fda42ba08dc00f0016045c0478061002201440ce805705ca0c3410a81a10b6e16d40d185b1023614d4361832105f217c420441a18022049c09582e1134d067627586a2829f053c0bec057034a068c2af817c82e31cdc445414f811e02ac02b806100a2045c37f86f70216067209ac1a3052a098c1328134821716d42d885a3013e03ce3158257062a186a04fc5a3022e025e00581a5001e16d40a7854509a1015e02881a3001600440478097052a042c02b85b70b6a0a4419389a70d96018436286f7013e13c41b380f30db6045c0d2800f029e092a04fc5350de9015e04b80f30346042c36d80610142023c02881170016069400785b506d20124170824f0342053c02b809f11d2233420988730d7a06ac66c409f813e04c4435409f834a068c04f813103ce221443b82ab054e091202bc8a700ae22ba0a7c12f09da030c06884d1019a116c11a90c080af0b8443488b300ae027a079c1a3052a018402885b50b6215d42bb80ab047a1884079834702e1025e0308051022e16d42d8814f025e025c2bb80ab033708f40cac7590c41025e028814f09da045c09780610be60284047800b034a003c2da85b101a2030c21b84550f6a116c1b086170c361bfc38a87370dce0adc6fe819b03f6025c45a88ef126625b44b5896f11a6064c19d830f0bda065204bc5b7012e0f440ef41fb915a239c4278927123e247405b83048337045c028814f09da03440308361001616c47e690e4829f045c0a7837303361b9c16381fb01a1088e2ba85770c2d07ee3b080508337053c1bc81fb0b2e168c125414f83f6018402881170b6e066c278854504460d9c1b8823d01a2122c12784c903d20f440a741e9801601b40f480ed0485098630c84510c41088e0fd8223033505f608b817c8447018402884f10a8a088c1b48049049e0474268424f8b6e16c43cc422380c201442da85b1049602c42ba857701560d1c310419b83f6018402880110b6a068c2d8822303361bd4275824b0aea15dc055823d066218820cdc19b0711092e03080510b6e16c42a2912909a108f6163832101550636196818c84470124175419b80c2014408b801109d6129c2a2838708de066c41384d1058e3f1405541fb80c201442db85b50b6207ec37f834d068a186431086cd08a20a841c441fb80a200440fd823d136a088c094423d80160694861806e8447014427581fb00223ad4092805100c2074c08b85b707a2088c33c818d065a1b9a111c0510b6a16c42648a210b2e15d486541fb80a2018408b8011034a0e2427584a7070e11bc0cd88270575074e0d28545097e0aea08ec2f90155018608e8371022e1b9c08e836900a201841b890dd1f190476028806121ba04741b5837305f2018402890dd023a045c1b9817d8b6e16d4543411d80c2045c2db85b5023a02c41a28a8682c709e4203411d85960182085c0510b6e06942da81a30db60b5c0e98299052219e419386c48133110c68f4061813201440308117102103c60d281a304ae07ec1b4823681bf082c78640b5915202d442540af81a204bc3b0409980a2045c030812f0aea11341114061811e045c2db85b500c223141b386e7134502460d18d8480c3023c030809121460a1a048c00f011e002c06a81a3010f36ac2e28d8480c30244007808f001603540d1806101be02bc12780870132242449a8269103e247c0df82df11a9037e007808f001603546ce40af81220184007808f001603540d18da9010e026445b893504d2247c0a88291064a226a04cc099066e24f204cc1a30bf222ac4808269026223fc4378295023a0544448408792a2240c2fc894880c301441258261022e1b9c04780510142024408b80ab050e030c130809904c616c40d281a303fa0b7c0e5800b002207fc03083a7001e035425485b70b6a1b2c27f80af02c21164078808707ba05f43f6823d02c6042c0ef86230c722a2470f40af8b62002c08b80c3074e058408b845901e205f405740998b62002c1d38217050e003c06a85b70346037c04c81cb01e60a5436d911d07a220aa130c5b10016045c02880910156023c14380c3074e003c06a80a10b6e16d40d1836706e60dc41308327064a1b2c36282a3040a037c0578459133a13c488e40af801e068c0578f05088623944848405087d098608b8051012202ac04782870186085c05081cb04960dc41b981a30b62081406f8098818713b422e80d0815701442db85b50ada2e0a04cc09908863c1204cc1a31206030c1348e528123003c047800b01aa028402881a30b6202ac04c8261053e16141a586af05460be41b9837106360c7c057809113d2081406f8da50396) (ReplayFast.packedGroup 6 0x2840478051022e069400785b5034616c434e805701a215b42bb82c704460bf411c88c911ca22ac484890f050e161448a81ef087a05b441e87e90c4a189c2f785db120e24447ba80490c9e194c0694057801616c41698597016a014402b855b014611547e68f7921c9028e1698597016a156c2d8805700a2002c051409980a2045c12f808f00a2002c0078099015a02d42bb80ab018603541a388c48187069411c85851b5102d603080430142023c08b800b034a003c06880b508aa116403680cd031e08e446440b58016003c05a87b5070d02d62da800f07ba002c0d285b1047223944848907121e17bc3648100815b045c2c080990b2e02ac11e900d0c5d02660288117013202b422b80d10aee049405540ad8132015c0288117001616d42d882230ab6034422a80a3874e3e8c2644099811e014408b800b001e16d42d88099042a028c11180c3070d028e007808f0016026406a8233022e085422f80d1015608f417c409980a2045c0d285b50b62026406880ab0446022404fc3470d55026605085b5001e0f742d884e30c2e186c37f80c5015a0262030c051022e16d42d8822105a6018404485810c350186169806100a2045c05180d10aee003c04782210016035411f809e8147003c047822100160b4c06a80610122010c05085b10b2e02d422b845508b20e9c036818f118e235446e8097014617e410e8d22816b003c2da83dd0132157405640a98b76365204cc1a31b0a36846d3858b1a3d0186110808f00a2045c2da85b100c2022406880f30b6a16c430d845f050d02262ba85770c41018604c8443008602840478117001e0184068808908a6113405680b501be357a044c81f0132110c07181e31e09018640f809908860884050808f00a215d405580e3037e078410b8cfb00c222a405d88f080c30a1c06f8d5f0352072c07782988087028404780510952045c005800f0b6a16c403080890442010c2cb85750ada15dc06a82fd1572161404f828704c603e403283a71de23c3477383ff12ee23c42f78600808702241108061011e014408b800f0b6a03442a5804305fa13fc05480910b86369a054c011001e089c02b80510952110c04c881f1dfa00ac03d87a3003a0f7c6af40998886068c7234043822e034402880f30085025e1058da68087025c04780890442045c068854b01420184028800f00860eb40618455050e02b404880a9013217e447883170126259a054cdd11b86162c6af404380c2023c044811701a2014402b80a1012e010c05440e586e605ea021c5b100160e9c12387190442045c068854b034a068c1c3820108b20a1c28381ff05e2028c021806b03fa22dc42c846b0f5a148c19f873b126a247c161830f0e4502a6110854b115223c405d85f9013f02442e18dd0812f023c044811701a201840288097013e02a433a8386815308842a58117117e204400581a5034616c44bb80bb01460e9c1dd81fe813f08842a5800b0b6242cc22b845508b202a44bb4097822e034402883eb022e003c2da881107b902260508051022e004400785b5012e022411382fd0a3e034404f82c5121d027e08b80d1001e16d417e88e5013e24243b28453120e213405685ef01260d4a04fc11701a2002c00785b50b620fec1ee8455074e132a044c08f012e22ac05088e500c2014434e809f0b2e15642ba8577121224541a18ab9121e1614126843d0de620f439d87e9011241ec2f78906811306940d181ff008608f4163859700ae1b7404480e5109a098c0fe83690239027e050809711ca01840478117001616c4068854b013e117422c845f08a6241c4878909074e17bc080c0a302023d1c2018f3e820310141ff8f4c813f152c00585b1013e42cc22a890901530a1c1d380a39b3e36a41fe8da0813f06940d18387077a07fa04bc061034a068c12b81e7046d01860478051022e002c0d2800f0b6a068c2d8810b00c215d406881ab08a2186412b873703f90186085808f0b6a16c486585b50b62185c31081170016069400781a3035605c202bc051022e16d42d8806100ae027c05180a90aee025c06882650c3603ce0978e768153028c04f805700c2023c02885b50b6205f431085750335028e04f805700c2023c12b809702fa04940cd4097813e01840478051022e15dc37f86f7012d027e0d1809f02020a5402b806100a2045c00581a509d613c427682bf01521bfc079806b04c6028c11a80e702f1028e050809f0346040414a805109d613c409a808f023603cc02180a2826b239c436810911e5046e0c9819710d103ce13d80568147018405486f700ae1bfc320805109e2068c04f8101052a023c05188ad122e04c443840a38016023c02884f100c202a437b80570dfe19040d1809f02020a5427582bf09da045c1ca806b02f20e5c05180f310e6221c43e8879048221ba079c109117204c449b40a98346027c080829500a213ac27882bf022e046c0bd409f8152027c08d805700c2023c02885b50b6203cc0be819b0aea065208dc367031903ce08b86e700a213c4275809f0152015c08b85b7002216d436287410f8a04a204fc0a900ae01840478051022e00442bb86ff0dee03cc1bc837105ca0b7c04f80d109d604a40bd40f380a2018437b80570aee03cc27884ed02dd03ce08b85b50b62034407981ac8153015c0308051034a068c0a780a90342)))) (q (q (ReplayFast.packedGroup 6 0x45c293857302120b92037c06f0086003c2da80e107c2045c29385730b6215c42cb83dd034a0d6c54e84d50c4216146d4828707e203da037c043001e16d4070862907c2045c293857305ca01bc07a881f07e6042626e82a706ca28da07ac27b00df010c00785b501c2002c1f081170a4e165c1ee806f02120fc407a410987d2002c0378043001e16d407083e1022e149c2da800f07c215cc2b88597034a16c4450862d047216141438cb081c316d400783e107ba146c12285b5001e0f8428d83dd0086045c008800b034a068c2d885a30aa205a4070860b033a124436b8129097a13bc0ba87d500d61b8418380df03fe18b439b82f681c316d400783e1008616dc00880e1091e11ec277865d0cb20c9c2a440e18b62002c2a883a70086041c16185a305ca16dc00881a503460a54070847b16f613d4134810905760d6c33d8351056a0b64037911d07d20e52084c5a7126903862da800f07c2146c2a880e0820f16c40058551074e16d400783e105ca010c14b8011034a068c4a28f7d1292041c14a820912320e3c4a6846f097a252c15d8109018e24ba083c5a305ca010c14b85b700220694247847b05da252c27782bb0cb224bc1cb80c7020e225a18ac00b001e1ff2189c21911d50c464c5838f12c9083e1c3800f0b6a113c107430f9212242c1c78904860316dc008800f0b6a0c0423f430d8086045c2b78528860b045c1c4838b09da158a181c0110016003c72f894d02663df2172c32f05c908260d1829500860a5c161820912310b960d18e3c84ab19ec5478680846f09547da823682df124c2e6863b0cf605bc17242fb893a3e4a176c63b05da146c23e42f981061f7a179c2f504d90bc6227811083bf103c0ef42eb9b420894742424185420902065c0cb0afa10aa173ce87044a368a172c5cd0c76257433d80090d3d0a8624683b707090906172808b0542105c12042e5855a16b42d9838b091a124c1c383b50596034423f841700120eaa171c47307110b8631d85cd089a064423b838312d10b7e2a682e685bb056408142d38b5e0afc34c837105c636c215fc5af0fa60afc32c42d180720e92166c6eb0d510b2e2468170858f2c6c16485ad0ae60b1a164c7670b5a2c6a163c06108d90b1622086e5064e06ea161ca991da10afe19386e4857b126c07e847884cf126431b8476847f4004133823e8573173431d8963152d0ade0dd90bd155d0ace572883306e20c9c56a42ad898212ec12282ad098212ec12287f507150a86045817107b1011604180450542004c1d090e0855b0ed41c342a384ba28ba150c3f1010616d408b83dd025e438214fc0451f0d0a6624d8ec2852318dc57285531ef10a0e24c8f7904c2158c1c4426587ea0e1a0c6c493031909862498bb284bf0ed41c442598bca022c01e80850ece106c36a80710ada2b2476180fa84af131c168424f877a03420bfc245092625cc0bf8386849b1e6c135424b91ee3de41498fa281f7248407d901706d6402a122c3ef100d090e04287b284831a3c068423d8b7a353a113cda7004233e210dc0751ab505c628d8170812b10642e485e3012a022c10d800721fa0f7428d85150312034425d83a2843719dc20c85c9074e056c113838a81bf086c86540958832172406f809521fa001c1d3815b044f17240c485771141086e348870b0c360dac800409581be151c04a85c90a4e15c445040df8832178c1ec809507ba001c0ad856d1d59025620c821b01be001c11384ad0a32147c2f183dd047a034404a901c847f4004539837313cd08f62e485a308ae11542ad84cd0745037e20c85c9074e178c06f823d07b2115486586fd031108f620c85c9074e056c27685e30a3e1ae210dc00d0012086a11dc7110dad08d60108790812f347c04b8d84812b172420c85e3000e0252115c00d016220e411d422383e207cc11d8289016107ae2e18f50828b13a406d8769059a07ac0a2420f8f1213cc06841fd80fa1cc20d4c22515361e040d441fb808615820f7c4f11339079e05289f6839b116407a4045801200341f88f9321c207344fd89eb008a437c1da841b082e2c1406841cd801207342d683d505b9078e0068f9321c22b240f0c78909e6077e20f80d08397123c25e8476837f00240d0800d074e0bec0c480d1073a0f6a09ec3c9027906b61db84bb075106ae0c1807b02863dbc7d7813a835301ec014903e831f00bc0c741a1876e2a520cdd09102d215f41d5419785ca43aa0cac1db14ba28a41b582b8831f00a40118ca6831b0fdc1c2412d814e04b20bed12308ce0a0c50c41798da204aa0b8c51501a105be27982bc82db151c3248528829f354c17a8d64826b095412c89e6824b00fc2e8811da0720ee408d8763074d046e1af86c8821700c4642410180f60f2a079c3b7056503be03e839a80e3106c03840e380fe2be206fc5e5079d034e518822a818700bc7fc40b58c7a1a5a056c027188d02ae2e48fcc8147109c4aa40a18a8e1d9204fc5cd0849026622e80651049023e7cd801300d6020c81640898a3a1acc3ee40618012003406a80cd00c23d8480b4061801200343da901880af116480b40518ade3ba2021c051218e010c02b84e300860b4c04c80b3011e014408b85b50b6203440558061011242841434061834a027a02bc04305a6014408b845701a215dc431404385a6026405980610086) (q (ReplayFast.packedGroup 6 0x2440058043052e003c00880b71efa01bc08b8097025e251427390911cbe15d402381a520ea09a415d867112ae240c3308953068215ac16a80b90be610347e580d1107613ac06d894b0d0e0b3c31f86070dc6246205cc1a5057601bc08b8097025e15d41748386816f025c254804700de0b940218117034a207c15380b7017208e41438225038a240416182bb0816095a05cc06f022e025c0978047081a1d8a05bc2e5008602e204bc04700de025c20e80b700de025c2be809100860a5c1814097808e01bc02185b70022025c180847b00a2083a04bc097012205a40218297022e149c18182c3017612c445240bb85ca010c17a8f00812f002c023806f022e16c40ad840b050240740684047903e025c037830d05ca045c1538047025e15d421680d1086212ec0e980ba808f010c0378091012e038417282a7061a16dc00881a506fa04a4440893b13060aec09980470afa22f2023c1170b6e002c2d8842d04ae011c14583a881c301bc008800b022e025c088872d001e03ca05dc129127502de40f806f07f60b9402182f5050e06a46d6409786be01ba048c2e500de010c14b8091012e0c34094894f05ea36b41af80b70afa038205bc117001616c4068842d09e213ec1d4409781220b940378117012e02dc05d82f50a82010c6d6806f034a15f420e8239050e110c12d88aa817701bc0488097016e207c0218297022e06944a78a1701a2107411c8903017614442008f18817706941738efc816f15bc06240978086045c00785b50b2e149c886409180de045c2db80111b22051c2db8011214d01be1728043022e068c0378091012e02ec07a8acd05ea02dc199827b095622dc0a8889b1c42047c48f82751c1903d6048804301ea0b0c04b82e500860bd477b83ff1b5903d605d8097001616c424b83ab0af203d205dc097012201bc1728043022e002c2d880bb05ea3bdc6d683ff08062a6414386d30156034205dc1170086025c29480b792ea025c048815d025207fc45b4097812201bc1728043001e16d40d183dd07c2025c05b80c507da08640a7861311e2082c56640b7812e16d400783e101220b94021800b0b62146c2b8856d07560b0c05b819d0c422424143844301730bd46d640978b6a003c1f083dd012201bc021800b0b62025c0f780c50756146c2b882c3016e067431082870b0a424c18885fb061d02de17285b70b621a0444f84b109723bfa04bc5b5001e0f841ee809100de010c00581a50b62168c1f6845708aa0e9c161809704721cdc3b5861706aa07b40f48fe2812f02dc0d18219012216d42d8861b11ca0a1c2028096816f068c10c80910b6a16c4110861b050e10142fc809711f102460378043052e003c2da81a3129202441ee83e1016e240c05d8109018a0fb405c83128213010c14b89490122003c2da83e1016e240c00585b1002215c42b986210b3e042472f40c58086045c2db80110a4e364406840b9840e002c2d883ab001e16d41ee81a307da116422a80b904fd02ee0d181ef07da116410c885311d602e605c8096816f16d4007809107c20f740218297129201bc0d281a30b6208e438a876d11d602dc30b80bb08ae07ba05bc011001e010c14b800b0ed6397c08b85b7034615c41aa8527018a3644429821d016e025a05dc043052e2534008800f001616d404883e10ed602ec72f409180860a5c08b80110016003c1838e5f029614a41048571129a024405dc19d026e24ba048c14b022e010c294857104120ccc008800f052e002c1838e5f129216d42d889030c42167c05d80910b8a31046ec414b8022003c021829700160c1c72f894900de045c0d185b1129e0c64278814b0aee41d40688153120602ec0bd87090e1a19b41b4836b05d60f144a3845708b2115410282f685d706941758dc282f7045c27880d10b6a16c42b4861a82a715dc008800f0016397c4a48043034a08e439b86050d220d542f989510cda03140f68953062e214a0a5c06f063213c40218297129e0044007800b060e397c2db817b0e6e03d40a5847d023e054c44b431980220c1c2db847f01e90c5e46780b7066a176c269430780860a5c172881f14920d3c153892e84f7010c08b85730a51096e40f804308020574486419d834a16d42d882390e2a1cdc12d861682f7010c14b89490b6a16c448186210b3e042605d8da880df01bc02182970022002c007819d03fe04247be8e5f02f6253c1048133129905ee008800f00860a5c0ff800b1cbe25240bd8903017636b42898da0842f04c4497417b89fe010c14b81ff022e16dc0d2871502ae225c1e8817a821306740ff806f05ca042410b8269103e0a9c0ae88ae84d30694134421785ca0bd4172881f054e13fc0ff80430022069477b8dad042e057415d88b703220ffc16142098086045c3c54109833a07fc03782e50086045c0d285b50b62082429485710ada207c084835b153a188413d828705ea1002143c2e500860bd478c427b9006242a134c35b153908260ce81ff008616dc00881a50b6a16c423f8975110222f4098893b06b641d454e89910c4226cc48641ff8b6e00443f5909108fd06760378043066603d48488a49069e04a44408689127503d60218333052e03d40bac94f02531de4021831881eb010c19982e505ea3bdc7808dad0a1e03860c188bc80df207c0378043001e16d4070862907c2) (ReplayFast.packedGroup 6 0x1660118058837f17340df413586e604d208ec48f023904162778104818b031421a423d87d60e2a11bc48d0fe908a62a982c4835700840d5406780ce2dd210ec3ef071506862e681a082f303f40bc421985ea144c166419d833a390a0f4c07f03d1085e00b8cd0827b1ef47b38faf027901660a1805881970d7c065420f8fc627c203cc0791ab5082e3df87cd07fa202c80a4209896202e2103c0771aad081677c87b11c0507fe2de8eda83df170c2e28f0e83db0f8c6988fa683d73c8c0f08f2c83d31ccc3e78b3883cb100c3e841459966051465a41e39b021dd46bf4145855205140e14185893606141fa815e83c3172400541a9880606a20e9c5bb1c09046e2e6811a839f100c08041298c7a04a20e5c3b9070e1c6c76141c9830629c2021c63d0a42179402141c5962a39a20d3cd8d0b7a362207cc3af0f7503967ef80e501f106962e18f2a8347170c2df8f02833b171478341999df60f4470241938aee3f220bdc07700f634820bac4af0f450296052892082d338140b0c5bb1c0505762f287670a3e106c86d803d04b206241d2415b80ee01ec68f415787e2090c0f1411982ae43841f88ac9023208a20abc08321c23e4c56482ef03c1054e2df81ea82a300d4009414d8a4217940a5c24b04cd010e006852d221a0fbc0218389052611da0a3c6fd1f9105167c18d4681df089407741378bae17f2099c4991d8504c61d683e3150104be1fe8a09090239b2096c7550bfd03ce01d80f2809f013c5068a2c8253145c7ce411f86361b1a08ec63b03961a344024117812e131431d819108f6123408b90288237025c262863b035a0ea488783ab04aa0564170868f05e1045e2b88254821f123412a400b80162b7a085c00b053d023e005808e8213002c7b9410780162d9a07ac00b034d03ce0058f688027002c00940f1801616e2076c49918822b84148878a81c300e408e4097812e02ba06dc28d086a08040a680c4819f1f6c3ae810e80cf0a3421a820100ce0312064c5cd077200e41d4811b098e058205dcb5d01750316252812d071502ee4208d411ccd02e67af8d410b4902de1548bed0e6209c43c281b903ba070a059c2ab021502be02a82671ef206b405083aa812f131426084bb09320a4412f80d0812700ac0e7409180163e1a037c3bf049d01ae24c8f7907120f8c1d6847480a70eb47d1404996fe1e8a023c39900d5010e31e83f9093212342f282ff1f91004631e881c801f08f46a5400b801616fc007400b80160b9402181a31599003e00582e500860bd4785400b80860a5c005892f066e0b92005c06f0cc2014c2f9804705ca010c14b801100160694007809706ba0d8c0248953012641d483c89571cbe02442b589031f9608cc41d80db056a044c16d82d7119e3df448c814504f214ea024c06f00860a5c337804912ad024e04b806f00a6010c14b85b70b621a0c33d80930c2a180c481824712a1024e03780530b6216dc341867b0e0a025c0238043052e002c0d2800f01260ad406a82d90c0a233c1288950812f010c14b809712ae1934021829700de025c4ab80530e0a3e040218297012e255c83a82db0605025e037866100a617cc02382e500860a5c2db80110016069400785b10dd21c4c0488903046601244a9867b20f2397c0c9856b06863f2c41d837701b60ad416082db05ae1eac7be891904e614ea024c053008e010c14b8091120608cc02440918dd2014c02381170b6a16c411081c90c4210a4068824900a6011c08b842900de16dc2d880af0cf501be021829705ca069415d8337125d01260248f8080a7010c14b8053008e0b942db8011103e0a9c497806f01260244186837d02e9024e0d282bb0b6e16c4326834f0cf6012415a40918016003c04980d480df010c14b82e5103e0a9c4978047022e003c2da806f01220f842938573062a024e1a688c481230694021829705ca207c153892f0576014c02381170b6e16c40ef8a97009213f47c0834f060501be0d28043052e0b9440f82a7125e0aec0298047022e16dc00885b108f601bc0ef84f5152d01be00885b708fe146c02381170016003c2da83dd1242116406880c50c16041a029c043052e01bc48180530b2e15d42bc8577129223144ab836b012217d431789508123010c14b806f1206014c2ba8579118a0d34497800f0ada253c2ca85b5022e0bf417281a5054e3a92029c043052e01bc4818047022e1ebc4ab809101a2014c4a4809308be03b44a880f10bea0794467409380a6011c005800f1241014e08b809101a210dc021829700de240c3d789570e26011c05980110016003c0ef812f08a6114422680c90a5225144298951128e397c4a7819904a614cc2b5805310ea024c3ab84e512a601240ab889709be3cf44a54093928e06940d18093046e23aa029c19909ce014c2c8873f08d501be037804700160884007907901aa02e42758117025e0e22037c221008e010c14b8117012e21d427880b7017215e488f80d106ae01ba05cc1170016003c06a854b0aea034205bc043052e24bc15382e4812f010c14b892f05ca045c008800b001e04c41538e5f0c9a15e403780d1012313ac182406f80860a5c4ab8221008e045c0d2806f0a52253c752859f0bee2524228895080df002c00785b50486103c22c80ce808f010c14b80110016003c0488097212202dc7be8e5f042e))) (q (q (ReplayFast.packedGroup 6 0xac15081111952005c6bd4111828a005c3d240c784c2030431e803902660ee40c58ec313d612341fa8047046e079c1d281bb056e04445e04087803a028404381e1005603040d88145003e005c66d81a91999030607e8184810f007405082bb0c7a00ac01c82990266063414a8117010e0a9c15580c7003e38e2043c08703062ba406081a30352058a060c0c1003e09e471b40c19bb609dc6fb40a1803a18f401585d1007e049404b800b035a0284060830b06fe09840f881f3076a056406887f7098208ac34f83670ff61b9c36340c1807e17440ca82210362060c0af83950182337c00f8cc8818300fc2e882ab018209320afc0030002006400b8deb1bce2a8c6f440a18ba200fc0d6863d01fa126c050815e828b37c40d48e06822f43540cd87eb1fc21b02076c5bd1ac100761e1801d017b18ec26285cd015e045c00481a1221e0eac078827304a9007600e80bd03d5029e05f80fd20b6029c24d81bb02fa08ea05fc0bf191e005c68d40bf80360054651401d817a00ac00e8133024a162414c81a7003e078c6be401d817a00ac00083c3036203f400e80ed034e00644f081451955007601581b1003a0f0c0d780bf0ba206b40bb41b18362329400f8ca28363006400b8d7882ef416c0bb83f50426034426082bc817f02fc6c1401d8362006400e8c8e8363329400a8d1c835f00fc7f780bf8032329a05ec0bd017e070c7f841678b7a342400b8e16824f16ec74b409d9d2a340c04e80171c21030e68180151acd02f605f80bd03863c4c2e08f1c80830a9c00080411942006c6658813014f03f424d905b014e3dfc0be81268083005400b80411aee34e424d905b07a20e240e686371ae227544e986851ae902f605e82a702ce00aa05ec02b00060004061803907723b0c4f5849b091a0f8c02380d708b208dc1d283fb0fa21f1c3a581830179030e05f802b018606bc2e8809d012e0a0400b8d170b7a34620d7cec70b763afa077c09701dd030e05f802b018609840d785d1007e0dfc0d683b501a2130428283fb15dd06be1e1824b19e63b1400b8df901fa03b40c182f50a26208c76741a58b7633b2061c02b0186174404b80ef013b03f404e40ef81de069400d8c970b7a32720d2ccc10b7a331a077c015002e096a061c02b018633cc00a8d508187092c01540bf805608340d280bf0186395c72e80ef1cb5030e05f80191dba095c0e78d06817f000c00080c3050e39ec201822515361e143a787cd017e079402083e313d63382061c287018606a47ae40c3854e06bc0d88783018506960f782471c62174404b81a4848f00ac0f7801f0032091c12bc1330349091e1e18cbd01fa03b40d241ef83de091c71d85d1012e38b2123c02b049638e42e8809704fd07be106824703de095a140ce270b7a38aa0f7c13303dd095e015801904ad091e0158003048e0a041dc818305ea144c7de83fb0806425476542818056006467985d1012e0a0212dcd350b7a34ba106c02b051608340d2828b04b638b4143c2a702cf000c0b3425b851607ba106c28b034a0a2c1068e2d0056392c125c003048d083601585c900320074106824b04ae06362e48039077206b41d3818d0845095e2df8d1684970384650420d805600642e480030786091c12b803f052e066c0c182f50a263ef458583fb0426083434742478556059e0c182f50a26059a015c07f048e1c7c01585cd005e092a0fec5bb1b4d05be6da85bb1b6500ae0fe802b054205ba0fec02b0e3e07ae0b781c38c6e3de424c8097045240745728477073a0b4a0b7cff71b4d00ae38f825b038601f4123802b054205ba0e1c25b0542070c14f8247005607f43c28801050e3ce479b81eb1e5d0a1e54d828685433de424c80970712407422a839f05b907ae2018aac8387091c157829f04b61c7c03e802b071a07f40498785038607ac2dd8f32850f3d642e08f5a82570a8409541c38d163fec0e1425b848e096c38f828700fa00ac0b7425b848e0a7c154807d00561ccc3e781fd1002096c1578f391e6e100c11282b484b701f412380931e6616ec12d42b583ca17a42fe42a9848e01f455a82710ce61c7a150c1b91e4a06ea14fc28b048e1c7c7f8807d05272db455a4291839e395a0b1c1631bd50a2e2e48096850f173426280ae84b73cb47978f3101df144c07741a584b60694729428183de09fe73e85bd1ce5028682d8fbf01421b2213dcd7d0806385204ec03f0ba203840d68fe90936416c7f1809d024d091e12382598ba209642e8809704eb3c0c2e08f0684e715ec304843084d316f46e9425f8b7a36aa12dc5bd0b7e396212cc09704a716ec3a4424f8b7a16fc7244247848e02a60548d928497025c0b742478496173426282470496173404b824b00fa203c0b7c63b098a17340b784ff12ba11dc00490df09261a7c12a416f8e661f3c2628abf079a0fec1f1898d07160a844ea83b502dd092e014880f049e092c03e87330f9e096459085bb04a50966128824b849e203c74a8ebd005218f403e81fd0e661e7c3e783d11bea0aac5558ebb1642092c7bc424f8052093a12bc0e119e5093e03e87330f9e093c12880970b9201f41e18f7907c6079475283cc84a73b047bc83e303c909462dd8a4c849f01f439987cf04923aec04b8f790b92092e1f181e51d7109262e08eb6848f40e40c7417f891a05fa121c0950571) (ReplayFast.packedGroup 6 0x5140d680b70bca0a4c039815b030e0fbc087824500de0e2424e801c816f06bc0bf815d006602dc020801d0382068431980c30361070678985bb1e1506fe0198179808206fc2dd8178837f04fc77641b581e23de424c863707a63e9a0d6c1ad0f1d02d600d82928057010c1bd863d008600ac05a41b19aaa356405d8d6282ef16ec76b4107883605dc08341ad9f8206b40d7c07702af055c6ae41ad82fe069c14941a989320dec7bc8389008611541fc859d0781069e00b80151a55030e78f80c31c15068639987e505ea2b442888481104105160a2829282f304fc777413d854e12c409e820f02f106761e0819b8b2a13b4294826680d306dc85b8a1100d106660e381b6832f127c80e4173810605ca087c595021d05ce2f28172832b16f467e419381763c420c8c0331f1e070414d822106b1063e071882905e5062e019818a831b01fc23a418b87fa06261c98f6d078d05ae1f8816a830b1f2c17a86a682ff06f40bec71f012200720b5c4b117e50246033817c80c300f420d810700e2042c04880610af205aa0bec43516ea031412e870282f705ec1c3838b094601ba0bdc3ef07d601bc18441798f0a1e7c1374137806a04da048c08b0121008600a802080b3005c02c4177811606fa082c5770209031614680c482eb192c38f416f892608720b5c41f058d052e22b823e81e318dc24c814b01e208f410e8171057e13e47d1413189320db208bc3ff005a12bc08b8a088003000c00084991ef204c41c4402b89261484015819302fd059e0b38f0682c71f043f2816282cf06d478441658e4a1ca47b387c90d49039607288191fbd058e5158d4108d104662d6811881b312647c94021804201d406c805a82bf16ec714415d9dca16ec77141578b76356a005c5cb001503a607489e6821f147c0874153806208220a2c07f040d04e60118143027104de07389ee82673c2407dc5bb1e2103366cb8b12810b0a2432f4057810a0354066805707b5024601e841b010a01c408580fa806f00dc048412f8ff217940ab8042825716641c5407187720384761808b0b5a01c2094c0310ee1049e24c81ed1ef1044603f8110824b08943b98785100204dc81d411b87fa07a208bc48106d9013e258850d009d045600a813e822312c4097410f810a077c2564101802a02e625780b881870bd406140f796060f02077c63707a1037e03b8174818f12bc00d80b8818714443f940498046012455f40c183fa3692055c1530389028e2dd8d4c81430a340954047808e027e776809d8b763bba04bc2f502c9011e0e5800500833be42dd8efa80733abc2dd8eb0801f02747534005801e00f400285cd098a0ea458f897d013e18ec0208a9709f2025c01c4041801e00f408d403984aa03bc34d401182d62492002c0110072003c58f84c1097617240518427007a02ac1dc823701a2098407d800d000a0e2c2d980de80730784008402f824e3a52008c0111daa00bc06381fe805f3b5415081fe80230044782802f018e0102017cf0505420102008c0470022031c0178038808f003c01e80850836022c15680a10592042c28d80fa805f00bc77682191e1500be05785bd04323c72008c047003a003c0ae863d08c604cc008802f1e123bd467f8e0b00fe1e4a017c1a3005e3bb41028e4319ee01fc053c017052500be017871f0b760664777807f19f2005c05b404784b2011a04ac25104923aea008c0c10021024e2dd8ec4808f2e9c74440418b7a3c5201ccf1b0b7a3c2200fc24f033900761298274801f003c0498039003a003c38f82ad048202841f883ef0056029c023816f0082063c00f82f520221e7c398825f02f501066eb85bb1b9d00e600782ad0072090200fcdcd0b76375200ec00f055a09041f8802b0072028404a801d1e323b6403d82f51d1a33ec37780151abd007600782ad04820fc40158297012a00e411c809307de011c34a80a1031e0aec045862d003e01047408b771dba0abc00e8b5716aa1754061404185ea0104153877e80830ecc17a818305561bac579850316d1007e00780a1055a090401c809305760fc40158edf1d22003c04a871f054e010400f40ef86d21c3205fc1971fc502f66df85bb1b81003e05f80bd001e02ba05ec0bd018f070c38f40bf801e0a84057cef30b7a3bb2050c241055a022c1dc82d10712105c16f409d8b763aa2049c2ad04820fc401583ef0116090c0df898d07060bb2043cec50b763af2023c09709323e8c1db82d2807314042828417031100ae02190a4803b01ec00e401f8e5e3c6200ec2af012500665d7874c801f003c26285cd003a18f408d80af001203c400281910d76043a007c01d0056003c00c80390022007c00b801b1929007e65e80151a59006600e81e10056007400780c1010e006402380171a0a340c6728cab154a341a00cc019037a174404e809702cd006600f8cbd0032377a00fc01f042d021e00e80c1001e00ac092818d018e011c00f8e311b0e0a4472d40479afa386470a8df304f60402007c01d03c200ac00e80870072004402380bf0542028400b801b001e06a464d40a1814206a469980151989028669480151971011e2e880ee802318f407e812909363efc00881790dae12ec39083711fc500e601c829907723b0c24680470f52123431e815901ee1fdc1bc8263022a142a043c01d0142021c06381e10182)) (q (ReplayFast.packedGroup 6 0x126402e83891ef2115400280ef0c6e1c7c023806906d60f9c1f188f700aa0f0403284ed04661bfc081861d09fe0fec1e387cf01020004094406987120f040348c6c808f12641c48f7908aa04bc47b863700aa03bc00281fb00c60f04032804700d3434436f865d050a02da032c36b06d211541e082030b2a06dc21580a480c71e34022405d800a06a2021c3d301e100d61bd849900860172015c37b07120efc1de802b11ee3de4077863b006a00140fd82dd02b2130c21580d113fe24842a9806f00c60194882865900d201b408f828e802301dc008406f8a9a154c32f406d8cda13bc0828005099901ae25c82ab0199012e15580dc80573de407581710986099a005c00b006200146cf400b800a367c0058da90056012c2dd85c100d601b47bc8dca80db0eb41f1818c80d70e2424c8dca8097371c134806b005700ac05e400b801600f4054402b82e600aa022cbc904460662019c1e713dd00be578871e800f00f400385cb101d001e2e5802f001e01c402585c70b96001c1c4838b077e0fbc1698094800f012c2d6806f006612742508007048a228a003c06f0b96024424082a50096021402285c7000e06ec138808708d21f943d08e8104da053c6f880971d21001e2cb85c700de2d841178033054a012c2d785ad072229cc14481b30c62284430e857107c20f64003838300d901be2e580948097172c041808b00960e7428f80c300de0e1c1f582110129012e2d785cb0b5a012c046838901863fcc20e86fd0c3a0ec4366408d8b5e16b4049808d011e1bf40bd4093854a00cc24e880d048a1bf436186cd0cae0492047c08d0c1e203425683eb07063e54003800d09ee023a046c5af054a02342d6809302f6027c0cf839d0256129c2cc83eb09ee07dc74580a30d8a1f8419c81b681472d147dc81ba813f16bc2d686c30a9e3f22049c5930a3e3f22046c3890716030c1df814907de051a019c40d083a00ca045c5cb005e003a041c02f0b96003c038c0710b960a940518d4a80e3021402285c70b9601c4041804b1d1e338c27f8027002a037a041cca71b36009c00a8077017101c601680751d1e0404671402f8b963a242e585c900e2020c022802f0b96171c2e48093099e0aec25780310556058c3d0826b04e206e40fc9003045e2af2041c0450b96171c042808b012606941d780270105022e75e8ceb095e009c046821e810b172c2e48080810712bc69d8a2a81033a7c038c5bb1d4100be2e5802e809f024404a40458b9600e400180aa807b000c38f401f803e000e00e800300e200f476a808102fe046406c80bb1dc6020c0228b1a807b000c00e807102fe013c041800300e200f4027c177009e021400180711f261204020884102b9021604080fa81070464041403d807a042a041c0e10105020604080c902fe05a40428ee3009e3be409e8ed4810b013c0bb8041027a0572040c003003a01c40bf8081020e020e04183f11f26022c25080e48103000c038817300e2000c027801d0106438417d80f6809f007403880d90005011e319868d091e1962019c2110185000e001803302fe3812019c00302fe0582001c09f00fe3f0400180470066029c67b40339f82000c02387930ef9000e001809e804b16ec7a6400382ba00cc7e08071000600940278085010202d406085bb021e3c32040c07100063f04012804f010a00cc0408221016202d678281111df102c601980b10b760682058cefb1dfa0ff414e880100fe082a042c01d0bc203d4058404f803a2d840de817f0c6a0dec7bc849904c223dc1fa838902960efc03780e905ba15d42bb8fa709862b942bc87c105761b7c39a80b506d602145b0804f0c3a0ec42f3402580e200cc7e08003004a02c40fd80cb19ee3c1477c80170235032e01985bb19f2005c0bc40b1816216ec05dcf0901763be2058c1931df500960bf8033003a18d47bc849911ee0f8c1fa838902960eb41e090d109da196432e82670dbe1ab414284ff031606241fd83ff016233ec0128f04816305fc30e8135016208cc6d28ca9004b01fc01240858ba63dec35a819106b2077409b8238810300d4073808101963dda027c03501ce25fc04081511ef21264130828307ea0b742bc8214800705740ce818700e2000c0278040800705fc00e8b610c6e01547bc849904c2057c114838900de000c14b80850cb2049c05a8487045e1cd438384c304ce1fac0c881dd14da06da0d0c1111e1906760bf801d00e2061c0a880e701022d8431b81371ef2126411480851f16279a0c3c1870f1e005c0df418780e200747bc849904c20fd40ce838882bf00cc03f8733024d054604080ff02a101c6038815f1dad01ae03f806a824f1f3c3e0801d0c6e049a09ec0330279057e0388fba81d70fac16f80c280bb00141c4838b0c92115488583f91cd6040a026cf93091a05bc1f881df0a6e0b2c07582f8804b005c012804d00b9055e0d38cbb002e2022095c12b070d05160a28e230b8238920a2c5bd02bd013e03f804f0381033e24180cf14c104960dd82a3037102de04080b681d3098428e815900de099205bc0b1038e03a205ac0b1038e3cd2038c1ad02fe02dc023807102b605a405a8156821f0ff409240b782ae05fc05b801b02d1030e1c58389077e091205bc145016e00ac06181af222200743e081b48187051405b802b1aaa0b0c03b86ee816f) (ReplayFast.packedGroup 6 0x10082004c38f8003000e2e9c004815d018216ec005800500223bbc006801f001d00360ae802d001a3c42008c0050b76002c004815d0b9e00bc0078157007a054a007ceef044e05aa006cd5d007a031c702400b800a00240ae85bb1b4e00b403e8165022e381409980170b9e00bc67c400580121c7c00e80390009001e003871f02fa006402540078026003c009800d001602742e781330002001c004815d0c220092006c013001a003c017877c801f005438f400d80261c7c001800902ba009c0068017174e004c004815d003200dc07c400d800637c400c800b034e04fc6ff40098e3e0044006803f001201cc766800f004200cc00d40219952002c67a401b80220034007803f0ba2006c0058dff006a02ba00dc0110181003e008800d1d9a16ec0078d5d00320302007c01b19f1003600180a900c200340078d490396338c00dc02302290046008801580062e9a008c03f06fe3b341858009075a077403980110efa00ac0e94011807e0c2c0ee837f075a3b342e88035002200840ca40118ba2004401f803501d9004e0d18e4300063a2400a8da5002605742e8803f06fe0c2c0218009075a0774039802b0042380c0088d5a802700ec00a8da50052068c72180031d1212c40188bf307c6180477683f1003a004c6ad80510036054a018c1a31c86000c7448af10b9e3c240188ed4807700540d18e4300063a241b48bc903e63fa478381b90616380c138815d019e00ec0ba8cf68077011400e40158346390c0018e89003200ec00580131ab63bb4287804702ba174402180150091012e002801c808f068c72180031d12002c77680191ab6012c0238cf68097068c72180031d12034c5788f050c22173c7844047804e0452021c0e119ed00f66ae80751b4d00e6062875b0402019c27d83f5078100ce38f830b06fe07741d6802a802701e410d8da500163bb2002c4a50009004600c830b06fe02640cb8013007e3fa45788011008600e461c80328073048c13e40118376026c008401b8036005466040318e3e187c1388031007a02ca000c001003900de03980090076056a018c0310972012a002c005014100ce0028fa4803f001401b4019800a03ca009c0050f0d00460028fe6801b0014084400b800a1f9a004c013000b002c0028009009e0014004880e800b0014231803280130014231871f003a2f24004400b9fea0012004c05101fd0016002801f0071001601c8065000a002c029801100121c7c01880fd008e016c67b8f090286005c2e7863b00aa077400c800d0442044c1188f0500ba1cac01580591f5e0eb41fd838f07fa04ec776818105c6013402b405d8b9e006407e807f00ee3bb40268d5a80b300c44d68a7f100204b2006c78d0b9e01540ee8017001200340ed8a7d0536035c02c87470e8a1e743928aab00ee3c1c0318d5a80331c7c02a81dd002e050c0048da516c606ac0c18235071e006409c405b808e12e40188cf70286012c13c80011e0d011e38f8af10c3e07d42e7827100b63c22008c71f002201741d6805f008e0e2202ec71f0b7a017402f861f04e202cc0008f1a80bf00043d2405d8e3e173c57880010329004638f8009075e004402f85cf0c7601540ee87270e861ee405684a900ba09c42dd81bb00d2076c34083550ea501a61588d5c80bb0ebc00b814300b9017e01883af00d603ea02ec72700561d1c3af879d021a0554136405b8062002425c80b314f2012a02ac0090f29014e01c80fd00020512005c00b0071004603b80111ff600aa002c005007303fc0bf80390e3e03fc7f4877700a3019c06d40478c3e04848224043836607640e881d6807b0eb40a09044803f000400f403595e2031410084fb017d00ce0bf80fe8057008c02f8aea804b16ec786400b80020252002cff10003001424c863700021a740058f79004a1c7c001838909da00aa012cf79004a002c0008637093200141c484ed0e3e0e241f1869d000600cc00785130069002e000869d0932099c1c58043001500d60c280e2805700cc740400b8e3e000c0028055093218dc47b80010d3a0e2c7d182670a8e066c019800f0a5215cc1f1805108aa0eb40b682290cbe09c41e0800b162e4124054400b831e3a4a000c00b000218dc24c800507123de4015871f006711545e483c115e241042e78441045e1962015c49907120094000859d033500960008637093205bc07883891ef211541e9847709da034426182b2801700f47488001807a0154077814d00023de4012802b0016003a015c71f208207d45e48032801700f40008025001600140988e82804b12641c483bd077e0b7447b8055000a00ac26880350af215d458b400180a60004005814d01de001402d800f004a011c02e84051dea0724769405d80f63c847a08d0b1c360aac0c1813880b73de41f1800100160014824815c804b05340078beb004a3d2a023c499000a29d41c58389023a1552000c49911ee18dc02a80ef000a04bc02e8f79071211541d6871f008e01a40008beb045a0f042ca842b01aa248483b80d703aa0774032806d00623b542dd8d051c262aa400b805a80db01747bc849907120eb438f804700020014077863708aa01a41b4822f078213b4081806501121974138863f016603ec0b34065800a0572000c12f001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28912 : (runProg 6 (evenMask 217) (s28912,get4 s28912 0) p28912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h13 h21 h50 h66 h75 h77 h85 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u13 (R u11 (R u1 Z417 1) 11) 13)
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u116 116),Z4933,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1992,(R Z6214 u118 118),Z1992,Z1992⟩,⟨Z2818,(R (R Z7231 u21 21) u85 85),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1333,Z5104,Z1333,Z1333⟩,⟨Z2136,(R Z6666 u116 116),Z2136,Z2136⟩,⟨Z3051,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3051,Z3051⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5258,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2302 13),(R (R Z6828 u21 21) u85 85),(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3253,(R (R Z7672 u21 21) u85 85),Z3253,Z3253⟩⟩,⟨⟨Z724,Z4670,Z724,Z724⟩,⟨(R u96 Z1658 96),Z5764,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),Z7050,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3870,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,Z4968,Z1148,Z1148⟩,⟨Z2019,Z6414,Z2019,Z2019⟩,⟨Z2839,Z7277,Z2839,Z2839⟩⟩,⟨⟨Z287,Z4170,Z287,Z287⟩,⟨(R u11 Z1370 11),Z5145,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u98 Z2179 98),Z6730,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3109,(R Z7600 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z501,Z4442,Z501,Z501⟩,⟨(R u96 Z1549 96),Z5275,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2338,(R Z6895 u116 116),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7697 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4743,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1800,Z6014,Z1800,Z1800⟩,⟨(R u112 Z2480 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3561⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3886,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u32 Z1203 32),Z5003,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,(R (R Z7505 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z326,Z4242,Z326,Z326⟩,⟨Z1413,Z5196,Z1413,Z1413⟩,⟨Z2226,(R Z6758 u116 116),Z2226,Z2226⟩,⟨Z3151,(R Z7623 u118 118),Z3151,Z3151⟩⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨(R u32 Z1581 32),Z5363,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),Z6952,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3341,Z7774,Z3341,Z3341⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4787,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1869 u116 116),Z6076,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7147 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3651⟩⟩,⟨⟨⟨Z184,Z4038,Z184,Z184⟩,⟨(R u96 Z1242 96),Z5062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2079,Z6574,Z2079,Z2079⟩,⟨Z2999,Z7537,Z2999,Z2999⟩⟩,⟨⟨Z377,Z4306,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5227,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2254 48),Z6805,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3206 u118 118),(R (R Z7653 u21 21) u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4578,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u32 Z1635 32),Z5543,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2405 48),(R (R Z6979 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3424⟩,⟨⟨Z992,Z4910,Z992,Z992⟩,⟨(R Z1923 u97 97),(R Z6146 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2718 113),Z7206,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z4938,Z1107,Z1107⟩,⟨Z2002,Z6230,Z2002,Z2002⟩,⟨Z2827,(R (R Z7235 u21 21) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z247,Z4118,Z247,Z247⟩,⟨Z1351,Z5116,Z1351,Z1351⟩,⟨(R Z2161 u34 34),Z6698,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3077,(R (R (R Z7572 u21 21) u85 85) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z475,Z4390,Z475,Z475⟩,⟨(R u32 Z1521 32),Z5262,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u13 Z2310 13),(R Z6836 u89 89),(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3258,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4686,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5954,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2460 48),(R Z7089 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3510⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3874,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z1173,Z4974,Z1173,Z1173⟩,⟨Z2023,Z6434,Z2023,Z2023⟩,⟨Z2866,(R Z7284 u118 118),Z2866,Z2866⟩⟩,⟨⟨(R Z294 u66 66),Z4194,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2189,(R (R Z6736 u21 21) u85 85),Z2189,Z2189⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7607 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z509 u66 66),Z4458,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1559 96),Z5286,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2345 u77 77),Z6904,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3321,(R Z7708 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z894,Z4757,Z894,Z894⟩,⟨(R Z1815 u97 97),Z6030,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2485 112),(R (R Z7114 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3613⟩⟩,⟨⟨⟨Z153,Z3986,Z153,Z153⟩,⟨(R u32 Z1212 32),Z5024,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2048 48),(R (R Z6478 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R (R Z7509 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z346,Z4258,Z346,Z346⟩,⟨(R u32 Z1420 32),Z5201,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z6762,Z2236,Z2236⟩,⟨Z3155,Z7627,Z3155,Z3155⟩⟩,⟨⟨(R Z613 u75 75),Z4522,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1601 96),Z5432,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,Z7792,Z3375,Z3375⟩⟩,⟨⟨Z968,Z4816,Z968,Z968⟩,⟨(R Z1893 u33 33),Z6090,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2613 113),(R Z7159 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3665⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4054,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1255,Z5066,Z1255,Z1255⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6590,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3018,(R Z7546 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z382,Z4322,Z382,Z382⟩,⟨(R u96 Z1458 96),Z5235,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z6811,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3211,(R (R Z7659 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z671,Z4598,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5662,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2409 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3434⟩,⟨⟨Z1005,Z4921,Z1005,Z1005⟩,⟨(R Z1950 u34 34),Z6162,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u50 Z2746 50),(R Z7210 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3856,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1133,Z4944,Z1133,Z1133⟩,⟨Z2009,Z6370,Z2009,Z2009⟩,⟨Z2831,(R (R Z7242 u89 89) u116 116),Z2831,Z2831⟩⟩,⟨⟨Z262,Z4134,Z262,Z262⟩,⟨(R Z1355 u89 89),Z5132,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2166,Z6718,Z2166,Z2166⟩,⟨Z3088,(R (R Z7577 u21 21) u85 85),Z3088,Z3088⟩⟩,⟨⟨(R Z484 u9 9),Z4410,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1531 32),Z5266,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u13 Z2314 13),(R Z6870 u116 116),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3264,(R (R (R Z7680 u21 21) u85 85) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z777,Z4706,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5974,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z7099,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3530⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3878,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨Z1193,Z4985,Z1193,Z1193⟩,⟨Z2027,(R (R (R Z6451 u21 21) u85 85) u89 89),Z2027,Z2027⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7490 u89 89),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4210,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1395,Z5181,Z1395,Z1395⟩,⟨(R u11 Z2204 11),Z6744,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3138,(R Z7613 u118 118),Z3138,Z3138⟩⟩,⟨⟨(R u11 Z518 11),Z4474,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1573 32),Z5299,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),(R Z6912 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R (R Z7722 u89 89) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u50 Z903 50),Z4770,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1840 u34 34),Z6046,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2514 113),(R Z7120 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,⟨(R u32 Z1219 32),Z5042,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2064 112),(R Z6498 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,(R Z7514 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z350,Z4274,Z350,Z350⟩,⟨(R u32 Z1430 32),Z5206,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),(R Z6795 u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3163,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R u13 Z621 13),Z4538,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1605 96),Z5524,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6969,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R (R Z7818 u116 116) u118 118),Z3392,Z3392⟩⟩,⟨⟨Z979,Z4843,Z979,Z979⟩,⟨Z1899,Z6114,Z1899,Z1899⟩,⟨(R u113 Z2617 113),(R Z7163 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4070,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1307,Z5070,Z1307,Z1307⟩,⟨Z2115,(R Z6606 u116 116),Z2115,Z2115⟩,⟨Z3035,(R Z7553 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z392,Z4338,Z392,Z392⟩,⟨(R u13 Z1476 13),Z5242,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u112 Z2275 112),Z6815,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3234,(R (R Z7663 u21 21) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u13 Z680 13),Z4618,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u96 Z1648 96),Z5697,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z7026 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3445⟩,⟨⟨Z1016,Z4925,Z1016,Z1016⟩,⟨(R u98 Z1957 98),(R (R Z6186 u21 21) u85 85),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2754,(R (R Z7215 u21 21) u85 85),Z2754,Z2754⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1144 u85 85) u118 118),Z4950,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2015,Z6390,Z2015,Z2015⟩,⟨Z2835,(R Z7246 u89 89),Z2835,Z2835⟩⟩,⟨⟨Z270,Z4154,Z270,Z270⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨(R u98 Z2170 98),(R Z6726 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3103 u116 116),(R Z7584 u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z492,Z4426,Z492,Z492⟩,⟨(R u32 Z1535 32),Z5270,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2329,Z6882,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7684 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4722,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,Z5994,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z7104,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1197 u85 85),Z4998,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z7499,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z310,Z4226,Z310,Z310⟩,⟨(R (R Z1409 u75 75) u89 89),Z5185,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u11 Z2209 11),Z6751,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3143,(R Z7619 u116 116),Z3143,Z3143⟩⟩,⟨⟨(R u11 (R Z533 u9 9) 11),Z4490,(R u11 (R Z533 u9 9) 11),(R u11 (R Z533 u9 9) 11)⟩,⟨(R u32 Z1577 32),Z5305,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2359 48),Z6916,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,(R Z7728 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4775,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1848 98),(R (R Z6056 u21 21) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z7138,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3642⟩⟩,⟨⟨⟨Z162,Z4018,Z162,Z162⟩,⟨(R u96 Z1235 96),Z5058,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),(R Z6518 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2993 u114 114),(R Z7519 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z354,Z4290,Z354,Z354⟩,⟨(R u96 Z1444 96),Z5216,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),(R Z6800 u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3182,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u13 Z632 13),Z4558,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨Z1624,Z5531,Z1624,Z1624⟩,⟨Z2401,(R (R Z6975 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3397,(R Z7844 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z986,Z4868,Z986,Z986⟩,⟨(R Z1918 u97 97),(R Z6126 u89 89),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2645,Z7167,Z2645,Z2645⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4086,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1317,Z5083,Z1317,Z1317⟩,⟨(R Z2131 u97 97),Z6622,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3044,Z7561,Z3044,Z3044⟩⟩,⟨⟨Z404,Z4354,Z404,Z404⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5253,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2285 112),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3249,(R (R (R Z7667 u21 21) u85 85) u116 116),Z3249,Z3249⟩⟩,⟨⟨(R Z719 u77 77),Z4638,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u96 Z1652 96),Z5743,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z7039,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3454⟩,⟨⟨Z1029,Z4929,Z1029,Z1029⟩,⟨(R Z1974 u118 118),Z6198,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2797,Z7225,Z2797,Z2797⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1040 u116 116),Z4934,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1993,Z6218,Z1993,Z1993⟩,⟨Z2821,(R (R (R Z7232 u21 21) u85 85) u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z5106,Z1347,Z1347⟩,⟨Z2146,(R Z6670 u116 116),Z2146,Z2146⟩,⟨Z3052,(R (R Z7569 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z470,Z4378,Z470,Z470⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5259,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u13 Z2304 13),(R (R Z6833 u89 89) u116 116),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3254,(R (R (R (R Z7673 u21 21) u85 85) u116 116) u118 118),Z3254,Z3254⟩⟩,⟨⟨(R u13 (R u11 Z735 11) 13),Z4674,(R u13 (R u11 Z735 11) 13),(R u13 (R u11 Z735 11) 13)⟩,⟨(R u98 Z1749 98),Z5883,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2457 48),Z7082,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3503⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3871,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,⟨Z1155,Z4969,Z1155,Z1155⟩,⟨Z2020,Z6418,Z2020,Z2020⟩,⟨Z2841,(R (R Z7278 u116 116) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z288,Z4182,Z288,Z288⟩,⟨Z1371,Z5146,Z1371,Z1371⟩,⟨(R u98 Z2180 98),Z6731,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3115,Z7603,Z3115,Z3115⟩⟩,⟨⟨Z504,Z4446,Z504,Z504⟩,⟨(R u96 Z1556 96),Z5277,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,Z6897,Z2342,Z2342⟩,⟨Z3317,(R (R Z7699 u89 89) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4745,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u97 97),Z6018,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,⟨(R u32 Z1206 32),Z5004,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2044 48),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2959,(R (R (R Z7506 u21 21) u85 85) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨(R u32 Z1414 32),Z5197,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,(R Z6759 u118 118),Z2227,Z2227⟩,⟨Z3152,(R Z7624 u118 118),Z3152,Z3152⟩⟩,⟨⟨(R u11 Z567 11),Z4510,(R u11 Z567 11),(R u11 Z567 11)⟩,⟨(R u32 Z1582 32),Z5368,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),(R Z6954 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3351,Z7775,Z3351,Z3351⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4799,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1871,(R Z6078 u116 116),Z1871,Z1871⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7148,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3654⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,⟨(R u96 Z1244 96),Z5063,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z6578 u116 116),Z2083,Z2083⟩,⟨Z3005,Z7539,Z3005,Z3005⟩⟩,⟨⟨Z378,Z4310,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5229,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2255 48),(R (R Z6806 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3207,(R (R (R Z7654 u21 21) u85 85) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4582,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1636 32),Z5592,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2406 48),(R (R Z6980 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3427⟩,⟨⟨Z993,Z4913,Z993,Z993⟩,⟨Z1924,(R Z6150 u118 118),Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z7207,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1114,Z4940,Z1114,Z1114⟩,⟨Z2004,Z6350,Z2004,Z2004⟩,⟨Z2828,(R (R Z7236 u21 21) u85 85),Z2828,Z2828⟩⟩,⟨⟨Z258,Z4122,Z258,Z258⟩,⟨Z1352,Z5122,Z1352,Z1352⟩,⟨(R Z2162 u34 34),Z6702,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3078,(R (R (R Z7573 u21 21) u85 85) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z478,Z4398,Z478,Z478⟩,⟨(R u32 Z1522 32),Z5263,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u13 Z2311 13),Z6848,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3260,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4690,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5955,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),Z7091,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z4978,Z1181,Z1181⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨Z2876,Z7291,Z2876,Z2876⟩⟩,⟨⟨(R Z295 u66 66),Z4198,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u11 Z1376 11),Z5167,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨(R u11 Z2193 11),(R Z6737 u89 89),(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3133,Z7608,Z3133,Z3133⟩⟩,⟨⟨(R Z510 u66 66),Z4462,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1560 96),Z5287,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2346 u77 77),(R (R Z6905 u21 21) u85 85),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3323,(R (R (R Z7718 u89 89) u116 116) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u50 Z896 50),Z4760,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1817 u97 97),Z6034,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3614⟩⟩,⟨⟨⟨Z154,Z3990,Z154,Z154⟩,⟨(R u32 Z1215 32),Z5030,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2050 48),(R (R Z6482 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,(R (R Z7510 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z347,Z4262,Z347,Z347⟩,⟨(R u32 Z1424 32),Z5202,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u75 75),Z6763,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3156,Z7628,Z3156,Z3156⟩⟩,⟨⟨(R Z614 u75 75),Z4526,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1602 96),Z5450,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),(R Z6965 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,(R Z7804 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z970,Z4817,Z970,Z970⟩,⟨(R (R Z1894 u33 33) u53 53),Z6092,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2614 113),(R Z7160 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3666⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4058,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5067,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6594,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7547 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z383,Z4326,Z383,Z383⟩,⟨Z1463,Z5236,Z1463,Z1463⟩,⟨(R u112 Z2269 112),(R Z6812 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3222,(R (R Z7660 u21 21) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R u13 Z676 13),Z4606,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1645 96),Z5681,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),(R Z6990 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3436⟩,⟨⟨Z1008,Z4922,Z1008,Z1008⟩,⟨(R u98 Z1951 98),Z6178,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2748,Z7211,Z2748,Z2748⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3859,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1138,Z4945,Z1138,Z1138⟩,⟨Z2010,(R Z6378 u116 116),Z2010,Z2010⟩,⟨Z2832,(R (R Z7243 u89 89) u118 118),Z2832,Z2832⟩⟩,⟨⟨Z263,Z4138,Z263,Z263⟩,⟨(R Z1356 u89 89),Z5133,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u98 Z2167 98),(R (R Z6719 u21 21) u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3094,(R Z7579 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z488,Z4414,Z488,Z488⟩,⟨(R u32 Z1532 32),Z5267,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u13 Z2315 13),(R Z6871 u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4710,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5978,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z7101 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1194,Z4992,Z1194,Z1194⟩,⟨Z2028,(R (R (R Z6452 u21 21) u85 85) u89 89),Z2028,Z2028⟩,⟨(R u113 Z2921 113),(R Z7495 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z300,Z4214,Z300,Z300⟩,⟨Z1404,Z5182,Z1404,Z1404⟩,⟨(R u11 Z2205 11),Z6745,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3139,Z7616,Z3139,Z3139⟩⟩,⟨⟨(R u11 Z519 11),Z4478,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1574 32),Z5302,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6913,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R (R Z7723 u89 89) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z920,Z4772,Z920,Z920⟩,⟨Z1843,Z6048,Z1843,Z1843⟩,⟨(R u113 Z2515 113),(R (R Z7122 u89 89) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩⟩,⟨⟨⟨Z159,Z4006,Z159,Z159⟩,⟨(R u32 Z1221 32),Z5043,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2065 112),(R Z6502 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,(R (R Z7516 u89 89) u116 116),Z2985,Z2985⟩⟩,⟨⟨Z351,Z4278,Z351,Z351⟩,⟨(R u32 Z1431 32),Z5208,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),Z6797,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3165,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3165,Z3165⟩⟩,⟨⟨(R u13 Z622 13),Z4542,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1606 96),Z5526,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,(R Z7820 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z980,Z4846,Z980,Z980⟩,⟨Z1905,Z6115,Z1905,Z1905⟩,⟨(R Z2626 u116 116),(R Z7164 u118 118),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨Z194,Z4074,Z194,Z194⟩,⟨Z1314,Z5071,Z1314,Z1314⟩,⟨Z2116,(R Z6610 u118 118),Z2116,Z2116⟩,⟨Z3037,(R Z7555 u116 116),Z3037,Z3037⟩⟩,⟨⟨Z398,Z4342,Z398,Z398⟩,⟨(R u13 Z1482 13),Z5247,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2279 112),Z6816,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3235,(R (R Z7664 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z697,Z4626,Z697,Z697⟩,⟨(R u96 Z1649 96),Z5720,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z7029 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3446⟩,⟨⟨Z1017,Z4926,Z1017,Z1017⟩,⟨Z1959,(R (R Z6187 u21 21) u85 85),Z1959,Z1959⟩,⟨Z2787,(R Z7216 u89 89),Z2787,Z2787⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1145 u85 85) u118 118),Z4962,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2016,Z6394,Z2016,Z2016⟩,⟨Z2836,Z7257,Z2836,Z2836⟩⟩,⟨⟨Z281,Z4158,Z281,Z281⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨(R u98 Z2171 98),Z6727,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3104 u116 116),(R Z7585 u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z495,Z4430,Z495,Z495⟩,⟨(R u96 Z1546 96),Z5271,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,Z6884,Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7685 u21 21) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4726,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1797,Z5998,Z1797,Z1797⟩,⟨(R u112 Z2476 112),Z7105,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u85 85),Z4999,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z7500,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z320,Z4230,Z320,Z320⟩,⟨(R (R Z1410 u75 75) u89 89),Z5186,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2217,(R (R Z6752 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3145,(R Z7620 u116 116),Z3145,Z3145⟩⟩,⟨⟨(R u11 (R Z534 u9 9) 11),Z4494,(R u11 (R Z534 u9 9) 11),(R u11 (R Z534 u9 9) 11)⟩,⟨(R u32 Z1578 32),Z5306,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6946,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,(R Z7730 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4776,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1851,(R Z6058 u89 89),Z1851,Z1851⟩,⟨(R u50 (R u49 Z2523 49) 50),Z7141,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3644⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,⟨(R u96 Z1236 96),Z5059,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2073 112),(R Z6522 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2994 u114 114),(R Z7520 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z359,Z4294,Z359,Z359⟩,⟨(R u96 Z1445 96),Z5217,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z6802,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3184,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u13 Z633 13),Z4566,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u32 Z1628 32),Z5537,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z6976 u21 21) u85 85) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z7849,Z3399,Z3399⟩⟩,⟨⟨Z988,Z4904,Z988,Z988⟩,⟨(R Z1919 u97 97),Z6134,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2646,Z7202,Z2646,Z2646⟩,Z3697⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4090,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1327,Z5091,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z6638,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3046,Z7563,Z3046,Z3046⟩⟩,⟨⟨Z405,Z4358,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z5254,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3250,(R (R (R Z7668 u21 21) u85 85) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R Z720 u77 77),Z4646,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1653 96),Z5744,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),(R (R Z7041 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3455⟩,⟨⟨Z1036,Z4930,Z1036,Z1036⟩,⟨Z1977,Z6202,Z1977,Z1977⟩,⟨Z2807,(R (R (R Z7227 u21 21) u85 85) u89 89),Z2807,Z2807⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3829,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z1041 u116 116),Z4935,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1996,Z6222,Z1996,Z1996⟩,⟨Z2822,(R (R (R Z7233 u21 21) u85 85) u118 118),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z233 65),Z4110,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z5107,Z1348,Z1348⟩,⟨(R Z2158 u34 34),(R Z6686 u118 118),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3054,(R (R Z7570 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z471,Z4382,Z471,Z471⟩,⟨Z1519,Z5260,Z1519,Z1519⟩,⟨(R u13 Z2305 13),(R (R Z6834 u89 89) u118 118),(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3255,(R (R (R Z7674 u21 21) u85 85) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u13 (R u11 Z736 11) 13),Z4678,(R u13 (R u11 Z736 11) 13),(R u13 (R u11 Z736 11) 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5887,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z7083 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3872,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z4971,Z1167,Z1167⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨Z2864,(R Z7280 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z289,Z4186,Z289,Z289⟩,⟨(R u11 Z1372 11),Z5147,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨(R u98 Z2182 98),Z6734,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3121,Z7605,Z3121,Z3121⟩⟩,⟨⟨(R Z506 u66 66),Z4450,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1557 96),Z5279,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2343 u77 77),Z6898,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3319,(R Z7701 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4751,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u97 97),Z6022,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2482 112),(R (R (R Z7112 u21 21) u85 85) u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3566⟩⟩,⟨⟨⟨Z146,Z3978,Z146,Z146⟩,⟨(R u32 Z1209 32),Z5007,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2045 48),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2962,(R (R (R Z7507 u21 21) u85 85) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z335,Z4250,Z335,Z335⟩,⟨(R u32 Z1418 32),Z5198,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2229,Z6760,Z2229,Z2229⟩,⟨Z3153,(R Z7625 u118 118),Z3153,Z3153⟩⟩,⟨⟨Z591,Z4514,Z591,Z591⟩,⟨(R u96 Z1599 96),Z5380,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6956,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3352,Z7781,Z3352,Z3352⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4805,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1873,(R Z6082 u118 118),Z1873,Z1873⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7154,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3660⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z6582 u118 118),Z2084,Z2084⟩,⟨Z3006,Z7543,Z3006,Z3006⟩⟩,⟨⟨Z379,Z4314,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5230,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2259 48),(R Z6807 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3208 u118 118),(R (R (R Z7655 u21 21) u85 85) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4586,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1642 32),Z5603,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2407 48),(R (R Z6981 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3430⟩,⟨⟨Z999,Z4915,Z999,Z999⟩,⟨Z1934,Z6154,Z1934,Z1934⟩,⟨(R u113 Z2724 113),Z7208,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3852,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1116 u21 21),Z4941,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2006,(R (R Z6354 u21 21) u85 85),Z2006,Z2006⟩,⟨Z2829,(R (R Z7237 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨Z260,Z4126,Z260,Z260⟩,⟨Z1353,Z5123,Z1353,Z1353⟩,⟨(R u98 Z2164 98),Z6706,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3081,(R (R Z7574 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R Z480 u9 9),Z4402,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u32 Z1523 32),Z5264,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2312,(R Z6850 u116 116),Z2312,Z2312⟩,⟨Z3261,(R (R (R Z7678 u21 21) u85 85) u118 118),Z3261,Z3261⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4694,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1765,Z5958,Z1765,Z1765⟩,⟨(R u48 Z2463 48),Z7092,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1191,Z4979,Z1191,Z1191⟩,⟨Z2025,Z6446,Z2025,Z2025⟩,⟨(R (R Z2887 u116 116) u118 118),Z7292,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R Z296 u66 66),Z4202,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u11 Z1379 11),Z5173,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u11 Z2202 11),Z6739,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3134,Z7611,Z3134,Z3134⟩⟩,⟨⟨(R Z511 u66 66),Z4466,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1561 96),Z5293,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2347 u77 77),(R Z6906 u89 89),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3324,(R (R Z7719 u89 89) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u50 Z898 50),Z4763,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1818,Z6035,Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R (R Z7117 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3615⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,⟨(R u32 Z1216 32),Z5031,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2058 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2979,(R (R Z7511 u21 21) u85 85),Z2979,Z2979⟩⟩,⟨⟨Z348,Z4266,Z348,Z348⟩,⟨(R u32 Z1425 32),Z5203,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u75 75),Z6793,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3157,Z7629,Z3157,Z3157⟩⟩,⟨⟨(R Z616 u75 75),Z4530,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1603 96),Z5459,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),(R Z6966 u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,(R Z7808 u118 118),Z3385,Z3385⟩⟩,⟨⟨Z971,Z4822,Z971,Z971⟩,⟨(R (R Z1896 u33 33) u53 53),Z6094,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z7161 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3668⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4062,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5068,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6598,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3031,Z7551,Z3031,Z3031⟩⟩,⟨⟨Z386,Z4330,Z386,Z386⟩,⟨Z1466,Z5237,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z6813 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3232,(R (R (R Z7661 u21 21) u85 85) u116 116),Z3232,Z3232⟩⟩,⟨⟨(R u13 Z677 13),Z4610,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1646 96),Z5694,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),(R (R Z7022 u116 116) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3437⟩,⟨⟨Z1014,Z4923,Z1014,Z1014⟩,⟨Z1954,Z6180,Z1954,Z1954⟩,⟨Z2749,Z7213,Z2749,Z2749⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u85 85),Z4946,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2013,(R Z6382 u118 118),Z2013,Z2013⟩,⟨Z2833,(R Z7244 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z265,Z4142,Z265,Z265⟩,⟨(R Z1357 u89 89),Z5138,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2168,(R Z6720 u89 89),Z2168,Z2168⟩,⟨(R Z3099 u116 116),(R (R Z7582 u89 89) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z489,Z4418,Z489,Z489⟩,⟨(R u32 Z1533 32),Z5268,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,(R Z6872 u116 116),Z2326,Z2326⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7682 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4714,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z5982 u21 21) u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7102 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1195 u85 85),Z4994,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2029,(R (R Z6458 u21 21) u85 85),Z2029,Z2029⟩,⟨(R u113 Z2924 113),Z7497,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z308,Z4218,Z308,Z308⟩,⟨(R (R Z1407 u75 75) u89 89),Z5183,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u11 Z2207 11),Z6746,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3140,Z7617,Z3140,Z3140⟩⟩,⟨⟨(R u11 Z522 11),Z4482,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1575 32),Z5303,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6914,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R (R Z7724 u89 89) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u66 66),Z4773,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u98 Z1845 98),Z6050,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2517 113),(R (R Z7123 u89 89) u118 118),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,⟨(R u96 Z1229 96),Z5046,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2067 112),(R Z6506 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,(R (R Z7517 u89 89) u118 118),Z2988,Z2988⟩⟩,⟨⟨Z352,Z4282,Z352,Z352⟩,⟨(R u32 Z1432 32),Z5211,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z6798,Z2242,Z2242⟩,⟨Z3175,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u13 Z626 13),Z4546,(R u13 Z626 13),(R u13 Z626 13)⟩,⟨(R u96 Z1607 96),Z5528,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R Z7837 u116 116),Z3394,Z3394⟩⟩,⟨⟨Z983,Z4854,Z983,Z983⟩,⟨Z1911,Z6118,Z1911,Z1911⟩,⟨(R u50 Z2639 50),(R Z7165 u118 118),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4078,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z5072,Z1315,Z1315⟩,⟨Z2122,Z6614,Z2122,Z2122⟩,⟨Z3042,(R Z7558 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z401,Z4346,Z401,Z401⟩,⟨(R u13 Z1485 13),Z5250,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨(R u112 Z2280 112),(R (R Z6821 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3236,(R (R Z7665 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z714,Z4630,Z714,Z714⟩,⟨(R u96 Z1650 96),Z5733,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),Z7035,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3447⟩,⟨⟨Z1018,Z4927,Z1018,Z1018⟩,⟨(R u98 Z1963 98),(R (R Z6188 u21 21) u85 85),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2795,(R Z7221 u116 116),Z2795,Z2795⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z4966,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2017,(R (R Z6402 u21 21) u85 85),Z2017,Z2017⟩,⟨Z2837,Z7262,Z2837,Z2837⟩⟩,⟨⟨Z282,Z4162,Z282,Z282⟩,⟨(R u11 Z1363 11),Z5143,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨(R u98 Z2176 98),Z6728,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3105,Z7598,Z3105,Z3105⟩⟩,⟨⟨Z497,Z4434,Z497,Z497⟩,⟨(R u96 Z1547 96),Z5272,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,Z6887,Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7686 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4734,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1798,Z6002,Z1798,Z1798⟩,⟨(R u112 Z2477 112),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1200 u85 85),Z5001,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2038 48),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z322,Z4234,Z322,Z322⟩,⟨(R Z1411 u75 75),Z5193,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2218,(R Z6753 u89 89),Z2218,Z2218⟩,⟨Z3146,(R Z7621 u116 116),Z3146,Z3146⟩⟩,⟨⟨(R u11 (R Z536 u9 9) 11),Z4498,(R u11 (R Z536 u9 9) 11),(R u11 (R Z536 u9 9) 11)⟩,⟨(R u32 Z1579 32),Z5353,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7769,Z3337,Z3337⟩⟩,⟨⟨Z936,Z4778,Z936,Z936⟩,⟨(R u98 Z1857 98),Z6066,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7143,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3647⟩⟩,⟨⟨⟨Z165,Z4030,Z165,Z165⟩,⟨(R u96 Z1238 96),Z5060,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2074 112),(R Z6526 u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2996 u114 114),(R Z7521 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z360,Z4298,Z360,Z360⟩,⟨(R u96 Z1446 96),Z5223,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),Z6803,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3190,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u13 Z634 13),Z4570,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u32 Z1629 32),Z5540,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z6977 u21 21) u85 85) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,Z7851,Z3412,Z3412⟩⟩,⟨⟨Z989,Z4907,Z989,Z989⟩,⟨(R Z1920 u97 97),Z6138,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2647,(R (R Z7203 u21 21) u85 85),Z2647,Z2647⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4094,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1328,Z5097,Z1328,Z1328⟩,⟨(R Z2134 u97 97),Z6646,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3047,Z7564,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z441 65),Z4362,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5255,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3251,(R (R Z7669 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R Z721 u77 77),Z4650,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1654 96),Z5745,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R Z7042 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3456⟩,⟨⟨(R Z1037 u116 116),Z4931,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1989,Z6206,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7229 u21 21) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,Z4936,Z1095,Z1095⟩,⟨Z2001,Z6226,Z2001,Z2001⟩,⟨Z2823,(R (R Z7234 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4114,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1350,Z5110,Z1350,Z1350⟩,⟨Z2159,Z6694,Z2159,Z2159⟩,⟨Z3075,(R (R Z7571 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z472,Z4386,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5261,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u13 Z2308 13),(R Z6835 u89 89),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3256,(R (R (R Z7675 u21 21) u85 85) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u13 (R u11 Z737 11) 13),Z4682,(R u13 (R u11 Z737 11) 13),(R u13 (R u11 Z737 11) 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5951,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2459 48),(R Z7084 u89 89),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1170 u21 21),Z4973,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2022,(R Z6426 u116 116),Z2022,Z2022⟩,⟨Z2865,(R Z7282 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z293,Z4190,Z293,Z293⟩,⟨(R u11 Z1374 11),Z5152,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨Z2185,Z6735,Z2185,Z2185⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7606 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z507 u66 66),Z4454,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1558 96),Z5280,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u77 77),Z6903,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3320,(R Z7702 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z883,Z4754,Z883,Z883⟩,⟨(R Z1814 u97 97),Z6026,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2483 112),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3591⟩⟩,⟨⟨⟨Z152,Z3982,Z152,Z152⟩,⟨(R u32 Z1210 32),Z5013,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2047 48),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2964 50),(R (R Z7508 u21 21) u85 85),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z336,Z4254,Z336,Z336⟩,⟨(R u32 Z1419 32),Z5199,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2232,Z6761,Z2232,Z2232⟩,⟨Z3154,(R Z7626 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R Z612 u75 75),Z4518,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1600 96),Z5422,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6957,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3355,(R Z7787 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z967,Z4814,Z967,Z967⟩,⟨(R (R Z1892 u33 33) u53 53),Z6086,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),(R (R Z7158 u116 116) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3663⟩⟩,⟨⟨⟨Z187,Z4050,Z187,Z187⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6586,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3009,Z7545,Z3009,Z3009⟩⟩,⟨⟨Z380,Z4318,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5231,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2260 48),Z6809,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3210 u118 118),(R (R Z7656 u21 21) u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4590,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u96 Z1643 96),Z5658,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R (R Z6986 u89 89) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3433⟩,⟨⟨Z1001,Z4916,Z1001,Z1001⟩,⟨(R Z1946 u34 34),Z6158,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u50 Z2745 50),(R Z7209 u116 116),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1121,Z4942,Z1121,Z1121⟩,⟨Z2007,(R Z6358 u89 89),Z2007,Z2007⟩,⟨Z2830,(R Z7239 u89 89),Z2830,Z2830⟩⟩,⟨⟨Z261,Z4130,Z261,Z261⟩,⟨(R Z1354 u89 89),Z5127,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2165,Z6713,Z2165,Z2165⟩,⟨Z3082,(R (R Z7576 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨(R Z483 u9 9),Z4406,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1530 32),Z5265,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u13 Z2313 13),(R (R Z6869 u116 116) u118 118),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3262,(R (R (R Z7679 u21 21) u85 85) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R Z774 u77 77),Z4702,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1770,Z5962,Z1770,Z1770⟩,⟨(R u48 Z2466 48),Z7098,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3527⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3877,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,⟨Z1192,Z4983,Z1192,Z1192⟩,⟨Z2026,(R (R (R Z6450 u21 21) u85 85) u89 89),Z2026,Z2026⟩,⟨(R Z2890 u118 118),(R (R Z7489 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4206,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u11 Z1380 11),Z5178,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2203,(R Z6742 u116 116),Z2203,Z2203⟩,⟨Z3135,(R Z7612 u116 116),Z3135,Z3135⟩⟩,⟨⟨(R u11 Z517 11),Z4470,(R u11 Z517 11),(R u11 Z517 11)⟩,⟨Z1572,Z5298,Z1572,Z1572⟩,⟨Z2348,(R Z6911 u116 116),Z2348,Z2348⟩,⟨Z3325,(R (R Z7721 u89 89) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u50 Z899 50),Z4769,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1828,Z6036,Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R Z7119 u89 89),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨Z156,Z3998,Z156,Z156⟩,⟨(R u32 Z1218 32),Z5035,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2061 112),(R (R Z6489 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2982,(R Z7513 u89 89),Z2982,Z2982⟩⟩,⟨⟨Z349,Z4270,Z349,Z349⟩,⟨(R u32 Z1426 32),Z5205,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),(R (R Z6794 u21 21) u85 85),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3158,Z7630,Z3158,Z3158⟩⟩,⟨⟨Z617,Z4534,Z617,Z617⟩,⟨(R u96 Z1604 96),Z5495,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6968,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3388,Z7813,Z3388,Z3388⟩⟩,⟨⟨Z972,Z4839,Z972,Z972⟩,⟨(R (R Z1897 u33 33) u53 53),Z6102,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),(R Z7162 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3670⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4066,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5069,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z6602,Z2110,Z2110⟩,⟨Z3032,(R (R Z7552 u116 116) u118 118),Z3032,Z3032⟩⟩,⟨⟨Z391,Z4334,Z391,Z391⟩,⟨(R u13 Z1472 13),Z5241,(R u13 Z1472 13),(R u13 Z1472 13)⟩,⟨(R u112 Z2274 112),Z6814,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3233,(R (R (R Z7662 u21 21) u85 85) u118 118),Z3233,Z3233⟩⟩,⟨⟨(R u13 Z679 13),Z4614,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u96 Z1647 96),Z5695,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z7025 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3443⟩,⟨⟨Z1015,Z4924,Z1015,Z1015⟩,⟨(R u98 Z1955 98),Z6182,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2750,Z7214,Z2750,Z2750⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4947,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2014,Z6386,Z2014,Z2014⟩,⟨Z2834,(R Z7245 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z267,Z4146,Z267,Z267⟩,⟨(R Z1358 u89 89),Z5140,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2169,(R Z6725 u116 116),Z2169,Z2169⟩,⟨Z3101,(R (R Z7583 u89 89) u118 118),Z3101,Z3101⟩⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨(R u32 Z1534 32),Z5269,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,(R Z6873 u116 116),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7683 u21 21) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4718,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z5986 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7103,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1196 u85 85),Z4996,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2030,(R (R Z6462 u21 21) u85 85),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z7498,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z309,Z4222,Z309,Z309⟩,⟨(R Z1408 u89 89),Z5184,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u11 Z2208 11),Z6750,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3141,(R (R Z7618 u116 116) u118 118),Z3141,Z3141⟩⟩,⟨⟨(R u11 Z531 11),Z4486,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1576 32),Z5304,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6915,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R (R Z7725 u89 89) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4774,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u98 Z1846 98),(R (R Z6054 u21 21) u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2519 113),(R Z7124 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3620⟩⟩,⟨⟨⟨Z161,Z4014,Z161,Z161⟩,⟨(R u96 Z1232 96),Z5057,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R (R Z6510 u89 89) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,(R Z7518 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z353,Z4286,Z353,Z353⟩,⟨(R u96 Z1440 96),Z5212,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z6799,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u13 Z628 13),Z4550,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1608 96),Z5529,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R Z7838 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z985,Z4860,Z985,Z985⟩,⟨Z1912,(R (R Z6122 u21 21) u85 85),Z1912,Z1912⟩,⟨(R u50 Z2641 50),(R Z7166 u118 118),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3680⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4082,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1316,Z5077,Z1316,Z1316⟩,⟨(R Z2130 u97 97),Z6618,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3043,(R Z7560 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z403,Z4350,Z403,Z403⟩,⟨(R Z1488 u21 21),Z5252,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2281 112),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3248,(R (R Z7666 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z715,Z4634,Z715,Z715⟩,⟨(R u96 Z1651 96),Z5738,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),Z7036,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3452⟩,⟨⟨Z1027,Z4928,Z1027,Z1027⟩,⟨(R u98 Z1968 98),(R Z6190 u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2796,Z7224,Z2796,Z2796⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1147 u118 118),Z4967,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2018,(R (R Z6404 u21 21) u85 85),Z2018,Z2018⟩,⟨Z2838,Z7268,Z2838,Z2838⟩⟩,⟨⟨Z283,Z4166,Z283,Z283⟩,⟨(R u11 Z1368 11),Z5144,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u98 Z2177 98),Z6729,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3108,(R Z7599 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z498,Z4438,Z498,Z498⟩,⟨(R u96 Z1548 96),Z5274,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2335,(R (R Z6889 u21 21) u85 85),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7687 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4739,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1799,(R Z6006 u116 116),Z1799,Z1799⟩,⟨(R u112 Z2478 112),(R (R Z7109 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z5002,Z1201,Z1201⟩,⟨(R u48 Z2039 48),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R (R Z7503 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z323,Z4238,Z323,Z323⟩,⟨(R (R Z1412 u75 75) u89 89),Z5195,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2223,Z6757,Z2223,Z2223⟩,⟨Z3147,(R Z7622 u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u11 (R Z538 u9 9) 11),Z4502,(R u11 (R Z538 u9 9) 11),(R u11 (R Z538 u9 9) 11)⟩,⟨(R u32 Z1580 32),Z5357,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),(R Z6948 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3339,(R Z7771 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z941,Z4779,Z941,Z941⟩,⟨(R u98 Z1859 98),Z6074,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7146 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3649⟩⟩,⟨⟨⟨Z177,Z4034,Z177,Z177⟩,⟨(R u96 Z1241 96),Z5061,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2076 112),Z6570,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2997 u114 114),Z7536,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z374,Z4302,Z374,Z374⟩,⟨(R u96 Z1450 96),Z5225,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),Z6804,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3191,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3191,Z3191⟩⟩,⟨⟨(R u13 Z638 13),Z4574,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u32 Z1631 32),Z5541,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2404 48),(R (R Z6978 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3417⟩,⟨⟨Z991,Z4909,Z991,Z991⟩,⟨(R Z1922 u97 97),Z6142,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2648,(R Z7204 u89 89),Z2648,Z2648⟩,Z3701⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4098,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨Z1330,Z5100,Z1330,Z1330⟩,⟨(R Z2135 u97 97),(R Z6658 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3049,Z7565,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4370,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5257,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2295,(R (R Z6827 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3252,(R (R Z7671 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨Z723,Z4654,Z723,Z723⟩,⟨(R u96 Z1655 96),Z5746,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),(R Z7047 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3500⟩,⟨⟨(R Z1038 u116 116),Z4932,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1990,(R Z6210 u116 116),Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7230 u21 21) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28912 ok28912)
